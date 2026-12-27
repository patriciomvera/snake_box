import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s29397 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087244312) (lf 57349) (lf 57349)) (node (lf 6715398561535624495238) (lf 954858784151683100) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843418129) (lf 8707610875103090622472) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986798647) (lf 990882084149657636) (lf 7986798647) (lf 7986798647))) (node (node (lf 79791760605864921497911300) (lf 109964249628744) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218744414351) (lf 7379517376979811090472) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 93467883945996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 7453367404769078444074) (lf 3162371) (lf 3162371))) (node (node (lf 44533509398537) (lf 783705505100316688) (lf 44533509398537) (lf 44533509398537)) (node (lf 136351858475176) (lf 1116988373421981742) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047258149) (lf 7453232284685629177876) (lf 7047258149) (lf 7047258149)) (node (lf 3506487) (lf 134148204068912) (lf 3506487) (lf 3506487))) (node (node (lf 1269787) (lf 92367298560024) (lf 1269787) (lf 1269787)) (node (lf 110514207752328) (lf 119855089664076) (lf 110514207752328) (lf 110514207752328)) (node (lf 131957302051044) (lf 9932963860) (lf 131957302051044) (lf 131957302051044)) (node (lf 3424633) (lf 990899676335702084) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1204363) (lf 119859854393372) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 109955995090972) (lf 31339370061861) (lf 31339370061861)) (node (lf 120410819158163) (lf 828737103596027912) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872496543863466164280) (lf 801731996492890150) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1138699) (lf 113262784905294) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 9150485872852442087464) (lf 1466419) (lf 1466419)) (node (lf 6241869901) (lf 7231952416195958210572) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 1098971775352242218) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 1080943082922786832) (lf 1812111379) (lf 1812111379)) (node (lf 1630403) (lf 7896161326730020814902) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 882786895388868628) (lf 7047274535) (lf 7047274535)) (node (lf 3211591) (lf 9002956961756329164850) (lf 3211591) (lf 3211591))) (node (node (lf 10478164980977407000588) (lf 109955995090968) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535388921925) (lf 1117024657305698416) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722695761) (lf 765702099828031524) (lf 62129722695761) (lf 62129722695761)) (node (lf 3539327) (lf 13288210502) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630814725) (lf 963877533915988008) (lf 4630814725) (lf 4630814725)) (node (lf 92919873962120) (lf 119852807847964) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327672045637) (lf 120955406614536) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 7453367402570055188518) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944059559947) (lf 79169937670160) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852204053) (lf 963862687556223016) (lf 7852204053) (lf 7852204053)) (node (lf 1827031) (lf 111060070252556) (lf 1827031) (lf 1827031)) (node (lf 3440925) (lf 909834881834975280) (lf 3440925) (lf 3440925))) (node (node (lf 1946361877) (lf 927820696397660176) (lf 1946361877) (lf 1946361877)) (node (lf 1630279) (lf 116556554731578) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 97866467393556) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424599) (lf 108863999754296) (lf 3424599) (lf 3424599))) (node (node (lf 1826959) (lf 136347495530520) (lf 1826959) (lf 1826959)) (node (lf 59929625468997) (lf 6789032397843495747592) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577896691) (lf 90166933192740) (lf 16577896691) (lf 16577896691)) (node (lf 927848735286345744) (lf 129755928952906) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 9597689991) (lf 954870335600754742) (lf 9597689991) (lf 9597689991)) (node (lf 1400973) (lf 1080983764853276700) (lf 1400973) (lf 1400973)) (node (lf 1098999269653364884) (lf 6125057699778824273932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105583) (lf 115459861659686) (lf 2105583) (lf 2105583))) (node (node (lf 11745222795) (lf 1080943082922541072) (lf 11745222795) (lf 11745222795)) (node (lf 1107986675685179542) (lf 900815588086579246) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1876163) (lf 9003074034455920082956) (lf 1876163) (lf 1876163)) (node (lf 3424553) (lf 1062960569982206000) (lf 3424553) (lf 3424553))) (node (node (lf 5838659603) (lf 5100503064) (lf 5838659603) (lf 5838659603)) (node (lf 8486466157489704943750) (lf 8855401035659521736776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 7453376399873705295892) (lf 16040943787) (lf 16040943787)) (node (lf 3309929) (lf 120958627840056) (lf 3309929) (lf 3309929))) (node (node (lf 1400995) (lf 819747494782369820) (lf 1400995) (lf 1400995)) (node (lf 1071978770998018190) (lf 738665108900970504) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121131093) (lf 882795692287361060) (lf 8121131093) (lf 8121131093)) (node (lf 10939219992) (lf 1062964968028962898) (lf 10939219992) (lf 10939219992))))) (node (node (node (node (lf 155655) (lf 100066497314844) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 1116988373152940060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583965201) (lf 882780298319101960) (lf 7583965201) (lf 7583965201)) (node (lf 16712130775) (lf 9002956954059747770404) (lf 16712130775) (lf 16712130775))) (node (node (lf 92918464454791) (lf 1080973872671359048) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218677297294) (lf 819747499480105000) (lf 96218677297294) (lf 96218677297294)) (node (lf 138003542139083) (lf 882782497342357516) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227907) (lf 909820588586516522) (lf 3227907) (lf 3227907))) (node (node (lf 82209907429036952849072140) (lf 9150368766067990708240) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 516155) (lf 1080963973643714614) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 8707610881700160389140) (lf 7852564549) (lf 7852564549)) (node (lf 3440955) (lf 8707691962986127622194) (lf 3440955) (lf 3440955))) (node (node (lf 6107144219) (lf 95662612267032) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 8855392031758801862734) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 9003001981259928535060) (lf 7449731119) (lf 7449731119)) (node (lf 3219847) (lf 120959433146436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 136352529055772) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 136347495383068) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605092909203) (lf 7305793433487435923464) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303956283577) (lf 11140464678) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5033517067) (lf 116561319788628) (lf 5033517067) (lf 5033517067)) (node (lf 133053122240674) (lf 981877083783921704) (lf 133053122240674) (lf 133053122240674)) (node (lf 6241820749) (lf 8117396131735627300876) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 97861903990832) (lf 3375377) (lf 3375377))) (node (node (lf 10134659219) (lf 7600959357463881646096) (lf 10134659219) (lf 10134659219)) (node (lf 97926681115943860034904130) (lf 1080963974449463350) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781959) (lf 945837291111579668) (lf 16577781959) (lf 16577781959)) (node (lf 3162443) (lf 990889781536456754) (lf 3162443) (lf 3162443))) (node (node (lf 270351) (lf 119852807700504) (lf 270351) (lf 270351)) (node (lf 51132458688581) (lf 516144) (lf 51132458688581) (lf 51132458688581)) (node (lf 111225898279995991999184976) (lf 765702101975515172) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 107212047581200) (lf 120959567364166) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 13221568645) (lf 92369916493864) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 963883575726948380) (lf 1400875) (lf 1400875)) (node (lf 121510330785989) (lf 990866691792273416) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672658419804) (lf 882796793409601574) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9887797112474035109892) (lf 1080943082922508304) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93694038668630720082395158) (lf 819750793585803310) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 193522637176864) (lf 9395896332) (lf 193522637176864) (lf 193522637176864)) (node (lf 3408159) (lf 107759119401008) (lf 3408159) (lf 3408159))) (node (node (lf 1946329093) (lf 8855401004873196158992) (lf 1946329093) (lf 1946329093)) (node (lf 56630687948871) (lf 136347764326458) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205353373736) (lf 828743700665794580) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408225) (lf 111063023042616) (lf 3408225) (lf 3408225))) (node (node (lf 2214830097) (lf 113258019799064) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 8117197971152999383048) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 7305712384087305895972) (lf 16577880275) (lf 16577880275)) (node (lf 981891930814890000) (lf 14764703824) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 11208351879) (lf 109964249595962) (lf 11208351879) (lf 11208351879)) (node (lf 1941669) (lf 131949717749788) (lf 1941669) (lf 1941669)) (node (lf 1761367) (lf 7453223273088327909388) (lf 1761367) (lf 1761367)) (node (lf 2023663) (lf 134151559610406) (lf 2023663) (lf 2023663))) (node (node (lf 13892968591) (lf 756683906128085008) (lf 13892968591) (lf 13892968591)) (node (lf 3825655833) (lf 927837185985052718) (lf 3825655833) (lf 3825655833)) (node (lf 1892547) (lf 7231862348601457147924) (lf 1892547) (lf 1892547)) (node (lf 3326251) (lf 6979977264) (lf 3326251) (lf 3326251))) (node (node (lf 14429642899) (lf 119852807454744) (lf 14429642899) (lf 14429642899)) (node (lf 40136939708425) (lf 1117002667073142856) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 9002902902068126203924) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244397) (lf 8707854095871248138296) (lf 3244397) (lf 3244397))) (node (node (lf 11342749829) (lf 927833887449874460) (lf 11342749829) (lf 11342749829)) (node (lf 62127843434573) (lf 7453223270889304653832) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905641205973) (lf 8707745998485074772004) (lf 136905641205973) (lf 136905641205973)) (node (lf 116553869975576) (lf 15838576744) (lf 116553869975576) (lf 116553869975576))))) (node (node (node (node (lf 1138821) (lf 109964249595932) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 100060658843676) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033483997203) (lf 74773770403848) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577781975) (lf 134151425392676) (lf 16577781975) (lf 16577781975))) (node (node (lf 110510650499205) (lf 113262784528460) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189333009) (lf 1080956277062320168) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003407790235) (lf 990868890009862156) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326211) (lf 990885382684540970) (lf 3326211) (lf 3326211))) (node (node (lf 88520417976457) (lf 7822239221555506102288) (lf 88520417976457) (lf 88520417976457)) (node (lf 2105529) (lf 9150485880549023481910) (lf 2105529) (lf 2105529)) (node (lf 15906676933) (lf 7231889370199221420052) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 9002893911361545863218) (lf 3350935) (lf 3350935))) (node (node (lf 14698111115) (lf 95665833492504) (lf 14698111115) (lf 14698111115)) (node (lf 129207314800843) (lf 8855401042256591503444) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 747687701318516772) (lf 16175194287) (lf 16175194287)) (node (lf 3441021) (lf 990899677141106756) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1409359877) (lf 819747502097350696) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 954873077803057180) (lf 57727649128457) (lf 57727649128457)) (node (lf 8929206032956583854226) (lf 891787498379329544) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905708437688) (lf 7231925408891845099558) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 13624254603) (lf 136350381604984) (lf 13624254603) (lf 13624254603)) (node (lf 3825623077) (lf 8855364989270316662824) (lf 3825623077) (lf 3825623077)) (node (lf 6241755165) (lf 7453367388276404027404) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 1098976173398310960) (lf 3375385) (lf 3375385))) (node (node (lf 12013723795) (lf 927820693310636048) (lf 12013723795) (lf 12013723795)) (node (lf 97926681115943859833552900) (lf 1117002666804314170) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129454243881) (lf 1062930883168043028) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457359) (lf 7305793459875714990136) (lf 3457359) (lf 3457359))) (node (node (lf 10551816850932691550222) (lf 109956263641112) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 51132458688525) (lf 14966931530) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175186156) (lf 801730896981262372) (lf 16175186156) (lf 16175186156)) (node (lf 878294295977984016) (lf 1062958370959196230) (lf 878294295977984016) (lf 878294295977984016)))) (node (node (node (lf 13221666949) (lf 900827139535339566) (lf 13221666949) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 963886874261880860) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 117112149942421) (lf 6051198665889813790732) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020102025498824900700) (lf 891803991053746214) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1140973575) (lf 783705503086903312) (lf 1140973575) (lf 1140973575)) (node (lf 101717107957927) (lf 819750798014988334) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 115458116829196) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 13288128560) (lf 3195173) (lf 3195173))) (node (node (lf 14228299922) (lf 9150666003643397701648) (lf 14228299922) (lf 14228299922)) (node (lf 127007486189767) (lf 1080973869248512072) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449960491) (lf 7305793440084505690132) (lf 7449960491) (lf 7449960491)) (node (lf 3514795) (lf 945857082321141816) (lf 3514795) (lf 3514795))) (node (node (lf 270353) (lf 116556554731544) (lf 270353) (lf 270353)) (node (lf 12322920481182758551566) (lf 6567707497755597504520) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16309182643) (lf 801730900605157412) (lf 16309182643) (lf 16309182643)) (node (lf 1116999919636250640) (lf 1062970465587003472) (lf 1116999919636250640) (lf 1116999919636250640)))) (node (node (node (lf 13356032135) (lf 117660831105082) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 7379481348182792060968) (lf 1433647) (lf 1433647)) (node (lf 1540295949585793046) (lf 8707601870102859120652) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 8658067569) (lf 801734195516145706) (lf 8658067569) (lf 8658067569))) (node (node (lf 26939175854093) (lf 7822176171160722800656) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825541145) (lf 95665833738286) (lf 3825541145) (lf 3825541145)) (node (lf 1925283) (lf 7748371182666264117268) (lf 1925283) (lf 1925283)) (node (lf 3178801) (lf 1098993765584617520) (lf 3178801) (lf 3178801))) (node (node (lf 963870385950048390) (lf 783718697226534936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729796874309) (lf 113258019799116) (lf 57729796874309) (lf 57729796874309)) (node (lf 110016824881924623630630988) (lf 9932767252) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3441009) (lf 108864805060676) (lf 3441009) (lf 3441009))) (node (node (lf 30239724216359) (lf 1080956277062172700) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523123217) (lf 738665112659066888) (lf 44535523123217) (lf 44535523123217)) (node (lf 1117027414004498644) (lf 8707755005684329529380) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 117658683621400) (lf 1098999263142936668) (lf 117658683621400) (lf 117658683621400))))) (node (node (node (node (lf 1138823) (lf 113262784528412) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 981884780365135900) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410953392339) (lf 801715507442368520) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 1098968476817358884) (lf 2039929) (lf 2039929))) (node (node (lf 900799099506311300) (lf 10939760716) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1369121227842846736) (lf 7600959370658021179432) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9224371956933029609626) (lf 6789203536828359393292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 11409358890) (lf 3211529) (lf 3211529))) (node (node (lf 87970662170760) (lf 900799095143612432) (lf 87970662170760) (lf 87970662170760)) (node (lf 581699) (lf 1080963973643862070) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 8707628896098669903892) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 990889780731052082) (lf 3227973) (lf 3227973))) (node (node (lf 10477894764999764770828) (lf 954863182198259736) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 981897982089117834) (lf 9150666042126304673878) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 747687703466000420) (lf 16040911023) (lf 16040911023)) (node (lf 3383707) (lf 9003074065242245660740) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 92369916100648) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 109959484866588) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132995624981) (lf 9127460872) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615731) (lf 101166210285606) (lf 8389615731) (lf 8389615731))) (node (node (lf 13624369291) (lf 783705503086870544) (lf 13624369291) (lf 13624369291)) (node (lf 7852154917) (lf 8855392010868080934952) (lf 7852154917) (lf 7852154917)) (node (lf 1810650) (lf 882782499758440460) (lf 1810650) (lf 1810650)) (node (lf 3522841) (lf 12348489776) (lf 3522841) (lf 3522841))) (node (node (lf 14161436819) (lf 79173159321616) (lf 14161436819) (lf 14161436819)) (node (lf 954873085387358340) (lf 136347495530554) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66528037642313) (lf 7305712375291212873748) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293521) (lf 8117450199120411656248) (lf 3293521) (lf 3293521))) (node (node (lf 1826977) (lf 109959484866584) (lf 1826977) (lf 1826977)) (node (lf 44535388872717) (lf 1826920) (lf 44535388872717) (lf 44535388872717)) (node (lf 8255348851) (lf 909817289648767012) (lf 8255348851) (lf 8255348851)) (node (lf 107212047859728) (lf 111057654382666) (lf 107212047859728) (lf 107212047859728)))) (node (node (node (lf 1543577607) (lf 95668451377198) (lf 1543577607) (lf 1543577607)) (node (lf 1053937981793255562) (lf 116556554731548) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134705007206549) (lf 666609716033650700) (lf 134705007206549) (lf 134705007206549)) (node (lf 974959) (lf 11140726822) (lf 974959) (lf 974959))) (node (node (lf 9731956875) (lf 79169937702928) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 963865983540740142) (lf 135802102669479) (lf 135802102669479)) (node (lf 106994141370981130044981282) (lf 134149814779916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 111056043720752) (lf 3162407) (lf 3162407))) (node (node (lf 1237015) (lf 95660598853656) (lf 1237015) (lf 1237015)) (node (lf 8486466157489772093634) (lf 9150512912042392404040) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 8117450179329202356244) (lf 16846266603) (lf 16846266603)) (node (lf 3342691) (lf 1062950674377605176) (lf 3342691) (lf 3342691))) (node (node (lf 319523) (lf 1117024657037197336) (lf 319523) (lf 319523)) (node (lf 131405532684431) (lf 666607518621007880) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131123) (lf 101166076067876) (lf 8121131123) (lf 8121131123)) (node (lf 13086457880) (lf 1099008059235991632) (lf 13086457880) (lf 13086457880)))) (node (node (node (lf 40133852274697) (lf 136352529055802) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049810471) (lf 8855220874082240544808) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553951430) (lf 91268860657676) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056881) (lf 1062942977795948586) (lf 1056881) (lf 1056881))) (node (node (lf 26939175837705) (lf 9150341744470226436112) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639145) (lf 9150548926545760272430) (lf 12416639145) (lf 12416639145)) (node (lf 8929278100447367282850) (lf 9002749779680795328532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424565) (lf 16375513136) (lf 3424565) (lf 3424565))) (node (node (lf 10330428900450345598996) (lf 92364077334552) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12101532530700077023240) (lf 116556554731596) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13429788191944845590604) (lf 1098959680724140052) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3277173) (lf 8117477227315245695044) (lf 3277173) (lf 3277173))) (node (node (lf 96218610196615) (lf 95661404307484) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436448841) (lf 6789149491433807593480) (lf 5436448841) (lf 5436448841)) (node (lf 8121147507) (lf 909817291662245924) (lf 8121147507) (lf 8121147507)) (lf 131948912074776))))) (node (node (node (node (node (lf 90117) (lf 92369915805724) (lf 90117) (lf 90117)) (node (lf 8486322024707362447522) (lf 963865983540641820) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7583965257) (lf 93467615510536) (lf 7583965257) (lf 7583965257)) (node (lf 7986667575) (lf 90166933454884) (lf 7986667575) (lf 7986667575))) (node (node (lf 79791760605869319544422404) (lf 927851487487967304) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403384971431) (lf 819747496258879528) (lf 131403384971431) (lf 131403384971431)) (node (lf 1794139) (lf 765688909446594572) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 107763548586026) (lf 3187075) (lf 3187075))) (node (node (lf 44533509529617) (lf 7600842263873569800208) (lf 44533509529617) (lf 44533509529617)) (node (lf 11585104751532957909034) (lf 900819985864540214) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7852630117) (lf 7748380189865518874644) (lf 7852630117) (lf 7852630117)) (node (lf 3522871) (lf 1099008059235991600) (lf 3522871) (lf 3522871))) (node (node (lf 1946378259) (lf 819750793317302296) (lf 1946378259) (lf 1946378259)) (node (lf 110514207752328) (lf 1117024657037197388) (lf 110514207752328) (lf 110514207752328)) (node (lf 1957999) (lf 129752305074196) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 107759119499332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 131952334995484) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 5100748828) (lf 26940786647049) (lf 26940786647049)) (node (lf 133604958691475) (lf 101164197019656) (lf 133604958691475) (lf 133604958691475)) (node (lf 13872528070710259417144) (lf 828753594659766310) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 2885787659) (lf 963886881576763476) (lf 2885787659) (lf 2885787659)) (node (lf 3959873587) (lf 900812292772921384) (lf 3959873587) (lf 3959873587)) (node (lf 8389369947) (lf 7453313345080875483148) (lf 8389369947) (lf 8389369947)) (node (lf 3244301) (lf 9003074050948594499626) (lf 3244301) (lf 3244301))) (node (node (lf 3422724115) (lf 1116971880478621712) (lf 3422724115) (lf 3422724115)) (node (lf 1663171) (lf 8855392018564662329398) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 891794094777827348) (lf 6912794663) (lf 6912794663)) (node (lf 3227975) (lf 11946229810) (lf 3227975) (lf 3227975))) (node (node (lf 10478164982626875768844) (lf 5100748824) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 51132727140427) (lf 14966423564) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129722695729) (lf 6567806592340562624548) (lf 62129722695729) (lf 62129722695729)) (node (lf 10939293724) (lf 990900775847329862) (lf 10939293724) (lf 10939293724)))) (node (node (node (lf 9463472261) (lf 1080956280485314600) (lf 9463472261) (lf 9463472261)) (node (lf 828755251310133384) (lf 131948912148508) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132995510293) (lf 9127657480) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 882796791798988838) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944059559941) (lf 927820693310210064) (lf 15944059559941) (lf 15944059559941)) (node (lf 7852040213) (lf 9150666016837537234984) (lf 7852040213) (lf 7852040213)) (node (lf 1827023) (lf 8117477196528920117260) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 107757508788272) (lf 3490077) (lf 3490077))) (node (node (lf 46731190542357) (lf 8855391997673941401616) (lf 46731190542357) (lf 46731190542357)) (node (lf 47834058006599) (lf 1080983764853276730) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 801722104512135188) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3539287) (lf 891813888269008952) (lf 3539287) (lf 3539287))) (node (node (lf 999887088542466190) (lf 8322121752) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 51132458639373) (lf 7231754255613330292744) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846332147) (lf 1062939679261065252) (lf 16846332147) (lf 16846332147)) (node (lf 954870333050617872) (lf 8707854105766852788298) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 10134560903) (lf 963877534855512118) (lf 10134560903) (lf 10134560903)) (node (lf 1941675) (lf 1117012562409111580) (lf 1941675) (lf 1941675)) (node (lf 1098995421161226388) (lf 738667307924226060) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105567) (lf 9002956955159259398182) (lf 2105567) (lf 2105567))) (node (node (lf 13892706443) (lf 1116971880478375952) (lf 13892706443) (lf 13892706443)) (node (lf 1107986125593821334) (lf 8855337970971087274030) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1876131) (lf 6272631656766815633428) (lf 1876131) (lf 1876131)) (node (lf 3162411) (lf 1098989367538040880) (lf 3162411) (lf 3162411))) (node (node (lf 3691175943) (lf 113254932381720) (lf 3691175943) (lf 3691175943)) (node (lf 1646665) (lf 8855419050058031251528) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 891794095449096212) (lf 16846250187) (lf 16846250187)) (node (lf 3342697) (lf 12348883000) (lf 3342697) (lf 3342697))) (node (node (lf 1466531) (lf 92362869375004) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 6567779555349635563528) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566549) (lf 107763145932836) (lf 8389566549) (lf 8389566549)) (node (lf 13086703640) (lf 14764802140) (lf 13086703640) (lf 13086703640))))) (node (node (node (node (lf 155659) (lf 107214597963804) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 95665833492508) (lf 1384489) (lf 1384489)) (node (lf 101553901283135817486237712) (lf 74772159791112) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130743) (lf 120957285662756) (lf 16712130743) (lf 16712130743))) (node (node (lf 110510650499207) (lf 1080973874818842696) (lf 110510650499207) (lf 110510650499207)) (node (lf 130853629149350) (lf 900812289283145768) (lf 130853629149350) (lf 130853629149350)) (node (lf 138003542139035) (lf 909804095509233676) (lf 138003542139035) (lf 138003542139035)) (node (lf 3252619) (lf 909820590197129258) (lf 3252619) (lf 3252619))) (node (node (lf 82209907429036952849072136) (lf 783705508321542160) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 516151) (lf 1116992771199549494) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 9002758786880050085908) (lf 7852564517) (lf 7852564517)) (node (lf 3473723) (lf 107764085456946) (lf 3473723) (lf 3473723))) (node (node (lf 6107389979) (lf 954858784151683096) (lf 6107389979) (lf 6107389979)) (node (lf 50033081294923) (lf 9150666037728258162766) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 1062930883168501780) (lf 16175194347) (lf 16175194347)) (node (lf 3375485) (lf 13154189380) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7158066364012550996100) (lf 10939760668) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 8321974300) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361344659) (lf 882780299124572168) (lf 133605361344659) (lf 133605361344659)) (node (lf 140754200477940) (lf 990883183661023270) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 9597722763) (lf 1117010368419266646) (lf 9597722763) (lf 9597722763)) (node (lf 1089971177395601554) (lf 1080956277062467624) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8389369941) (lf 828739304229896204) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 11945787440) (lf 3408145) (lf 3408145))) (node (node (lf 10403094675) (lf 8855337954478412857360) (lf 10403094675) (lf 10403094675)) (node (lf 97926090784102505085681668) (lf 1116992771468492854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781927) (lf 9932505108) (lf 16577781927) (lf 16577781927)) (node (lf 3195211) (lf 1062947375842918450) (lf 3195211) (lf 3195211))) (node (node (lf 221207) (lf 131948912001048) (lf 221207) (lf 221207)) (node (lf 59928551710789) (lf 6979838000) (lf 59928551710789) (lf 59928551710789)) (node (lf 111225898279995991998988336) (lf 93469494558756) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 89619861569552) (lf 13288407110) (lf 89619861569552) (lf 89619861569552)))) (node (node (node (lf 10000375941) (lf 107213659013160) (lf 10000375941) (lf 10000375941)) (node (lf 32438747488267) (lf 1080977167783411740) (lf 32438747488267) (lf 32438747488267)) (node (lf 134705007206611) (lf 1062924286098735112) (lf 134705007206611) (lf 134705007206611)) (node (lf 14020102025499227619436) (lf 8707745999584586399782) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 9731940491) (lf 1116971880478343184) (lf 9731940491) (lf 9731940491)) (node (lf 93696104730989123407855654) (lf 819750794793762862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585337443753263136) (lf 990868890010124300) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3440927) (lf 1062957271447273520) (lf 3440927) (lf 3440927))) (node (node (lf 5704491029) (lf 9150548910053085855760) (lf 5704491029) (lf 5704491029)) (node (lf 98531217785703672605851654) (lf 927851479636213832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 101165002326036) (lf 1925227) (lf 1925227)) (node (lf 3440993) (lf 8117477220718175928376) (lf 3440993) (lf 3440993))) (node (node (lf 270365) (lf 963886874261880856) (lf 270365) (lf 270365)) (node (lf 44535523139655) (lf 630578721601978376) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 7453286336677250744356) (lf 16577880243) (lf 16577880243)) (node (lf 1080953530431176720) (lf 852048) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 13355835527) (lf 13086851130) (lf 13355835527) (lf 13355835527)) (node (lf 15906152589) (lf 136347764326428) (lf 15906152589) (lf 15906152589)) (node (lf 65426781003847) (lf 738667310071709708) (lf 65426781003847) (lf 65426781003847)) (node (lf 1958111) (lf 1062940778773151782) (lf 1958111) (lf 1958111))) (node (node (lf 7600842263877932630150) (lf 7379454313390888255504) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639543) (lf 954858784151928878) (lf 8120639543) (lf 8120639543)) (node (lf 1892515) (lf 7305649324896429572116) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 129749620490288) (lf 3359023) (lf 3359023))) (node (node (lf 12282159239) (lf 131948911755288) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874311) (lf 954876376337989708) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 8117477200926966628372) (lf 1941613) (lf 1941613)) (node (lf 3260781) (lf 1062950674377801784) (lf 3260781) (lf 3260781))) (node (node (lf 15369314469) (lf 954855485616750620) (lf 15369314469) (lf 15369314469)) (node (lf 44535523155985) (lf 738665111048454152) (lf 44535523155985) (lf 44535523155985)) (node (lf 1117027414004498644) (lf 9002893903664964468772) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 116559171977240) (lf 16375513192) (lf 116559171977240) (lf 116559171977240))))) (node (node (node (node (lf 1204357) (lf 10939367452) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 927841584031383580) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222141603906) (lf 1062924286098276360) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 990882084955062308) (lf 16577781943) (lf 16577781943))) (node (node (lf 110512261111941) (lf 116561319460940) (lf 110512261111941) (lf 110512261111941)) (node (lf 62125695688745) (lf 1116985074618155048) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956933029675210) (lf 76972793659404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 93465468338218) (lf 3350935) (lf 3350935))) (node (node (lf 720655664502898824) (lf 8855256889685120040976) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 17181376672) (lf 900819989354315830) (lf 17181376672) (lf 17181376672)) (node (lf 15906676901) (lf 7453250299084138692628) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 8707755013380910923826) (lf 3547567) (lf 3547567))) (node (node (lf 119857170497674) (lf 100059450884120) (lf 119857170497674) (lf 119857170497674)) (node (lf 129206509461643) (lf 9150666041026793046100) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943823) (lf 6567788577942053109796) (lf 16040943823) (lf 16040943823)) (node (lf 3506557) (lf 8707854102468317904964) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2483101701) (lf 92369915953192) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 963880277192015900) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206034056095482002) (lf 108860778528776) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754200477880) (lf 7305712385186817523750) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11476787339) (lf 136352529088632) (lf 11476787339) (lf 11476787339)) (node (lf 3825623061) (lf 9150512894450206359592) (lf 3825623061) (lf 3825623061)) (node (lf 8389369885) (lf 882782498147827724) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 882806686598234160) (lf 3408153) (lf 3408153))) (node (node (lf 14161207443) (lf 954842291477512208) (lf 14161207443) (lf 14161207443)) (node (lf 125908377215173) (lf 109959484866618) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500754985) (lf 1098959680723877908) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490127) (lf 7453367412465659838520) (lf 3490127) (lf 3490127))) (node (node (lf 1319067) (lf 927851479636181016) (lf 1319067) (lf 1319067)) (node (lf 59928551710733) (lf 1826896) (lf 59928551710733) (lf 59928551710733)) (node (lf 140753663541484) (lf 828752495148138532) (lf 140753663541484) (lf 140753663541484)) (node (lf 819744752043212816) (lf 1098987168515031110) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 13221798021) (lf 963865988708352046) (lf 13221798021) (lf 13221798021)) (node (lf 10994736881380117200906) (lf 981901273039798300) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134704470319253) (lf 666609713886167052) (lf 134704470319253) (lf 134704470319253)) (node (lf 1056887) (lf 8707755006783841157158) (lf 1056887) (lf 1056887))) (node (node (lf 3154255887) (lf 819734300642738192) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 900815587818029102) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 120955675049996) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 108858631045168) (lf 3227941) (lf 3227941))) (node (node (lf 116558232961156) (lf 1080943083728535568) (lf 116558232961156) (lf 116558232961156)) (node (lf 113812943986823) (lf 1117002666804346952) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255266891) (lf 7453367392674450538516) (lf 8255266891) (lf 8255266891)) (node (lf 3539297) (lf 12348686392) (lf 3539297) (lf 3539297))) (node (node (lf 1319057) (lf 1080981565829988376) (lf 1319057) (lf 1319057)) (node (lf 12322920481182758518798) (lf 7231790284410349322248) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9224480056519836713138) (lf 8707664933691781955620) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 89619862355984) (lf 1098999263142838352) (lf 89619862355984) (lf 89619862355984)))) (node (node (node (lf 1122313) (lf 119859854393402) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 783718699239850024) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116164807) (lf 6789149493632830849036) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056893) (lf 882798990016774186) (lf 1056893) (lf 1056893))) (node (node (lf 26939175854089) (lf 7895963147455695224848) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639529) (lf 9150512897748741242926) (lf 8120639529) (lf 8120639529)) (node (lf 1990851) (lf 90169885884436) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 14764703792) (lf 3211569) (lf 3211569))) (node (node (lf 31337759285257) (lf 819747494782369816) (lf 31337759285257) (lf 31337759285257)) (node (lf 44535120437257) (lf 981901273039798348) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788193594314408036) (lf 990873288056635412) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457393) (lf 891820485338775620) (lf 3457393) (lf 3457393))) (node (node (lf 88859811084653856798556166) (lf 1116985074618007580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7583965263) (lf 8707601867903835865096) (lf 7583965263) (lf 7583965263)) (node (lf 134706416615636) (lf 9002902910864219226148) (lf 134706416615636) (lf 134706416615636)) (node (lf 117660831105048) (lf 1099008059235991656) (lf 117660831105048) (lf 117660831105048))))) (node (node (node (node (lf 1204359) (lf 116561319460892) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 1080963973643681820) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605092925651) (lf 8707664918298619166728) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306077753) (lf 9003074047650059616292) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 900812293645844612) (lf 8322121795) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1369155862660497448) (lf 7822320299542938452008) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9224371956382669815962) (lf 97865930522636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 129753781469226) (lf 3227913) (lf 3227913))) (node (node (lf 87970662154376) (lf 79169937948688) (lf 87970662154376) (lf 87970662154376)) (node (lf 614467) (lf 1116992771199696950) (lf 614467) (lf 614467)) (node (lf 1099008066820014244) (lf 9002776801278559600660) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293509) (lf 97863514849330) (lf 3293509) (lf 3293509))) (node (node (lf 85837127537679366701088780) (lf 1080963973643681816) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1053955576127045770) (lf 9150666044325327929434) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040714415) (lf 91270471270436) (lf 16040714415) (lf 16040714415)) (node (lf 3408255) (lf 909835981749305414) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630618117) (lf 927833893154439208) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335497) (lf 113254932774940) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135158341) (lf 990866690986868744) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 828753597881057318) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624500363) (lf 819734300642705424) (lf 13624500363) (lf 13624500363)) (node (lf 7852154901) (lf 9150539916047970631720) (lf 7852154901) (lf 7852154901)) (node (lf 14832845012) (lf 8707745985290935238668) (lf 14832845012) (lf 14832845012)) (node (lf 3244315) (lf 101162049536048) (lf 3244315) (lf 3244315))) (node (node (lf 7748434236364146507923) (lf 7822347307946563190800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1026930679425286276) (lf 8322121786) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642281) (lf 7453286327881157722132) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162451) (lf 882806689014251576) (lf 3162451) (lf 3162451))) (node (node (lf 1269911) (lf 113254932774936) (lf 1269911) (lf 1269911)) (node (lf 59929625501773) (lf 15839518828) (lf 59929625501773) (lf 59929625501773)) (node (lf 7852679251) (lf 90165322580004) (lf 7852679251) (lf 7852679251)) (node (lf 900827137522073616) (lf 1062960569982255178) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 2617319431) (lf 107214597996598) (lf 2617319431) (lf 2617319431)) (node (lf 1400997) (lf 981902372551442460) (lf 1400997) (lf 1400997)) (node (lf 134704470204565) (lf 81373255860236) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093889000144529899582) (lf 990883183661285414) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 9731956871) (lf 927820693310242832) (lf 9731956871) (lf 9731956871)) (node (lf 828762948696850582) (lf 1080959575597203502) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1892581) (lf 8707854071681992327180) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 13556596784) (lf 3211559) (lf 3211559))) (node (node (lf 3691192343) (lf 100059182235672) (lf 3691192343) (lf 3691192343)) (node (lf 7896134315035445444742) (lf 927851482723237960) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 882786897804951572) (lf 15906726091) (lf 15906726091)) (node (lf 3178857) (lf 1098979471933440056) (lf 3178857) (lf 3178857))) (node (node (lf 352291) (lf 131949717749784) (lf 352291) (lf 352291)) (node (lf 1071978770998051014) (lf 8707529810309797806088) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867093) (lf 828752498369429540) (lf 68727597867093) (lf 68727597867093)) (node (lf 92369915805720) (lf 14093713490) (lf 92369915805720) (lf 92369915805720)))) (node (node (node (lf 40134926016521) (lf 10939760698) (lf 40134926016521) (lf 40134926016521)) (node (lf 91277957943850287122169870) (lf 9150368779262130241576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 999917328870719638) (lf 747674510937079820) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249018097) (lf 9002812842170206535722) (lf 17249018097) (lf 17249018097))) (node (node (lf 44531361882121) (lf 756683910557270032) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622839) (lf 963865986091106350) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 747678905225494548) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 120953259130928) (lf 3359031) (lf 3359031))) (node (node (lf 10330428896601853558792) (lf 954855485616750616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 110514274869385) (lf 1080981565829988428) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314358860) (lf 115458653700116) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3252619) (lf 909834883848290372) (lf 3252619) (lf 3252619))) (node (node (lf 127005338443943) (lf 900815587817930780) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843418185) (lf 747672310303211528) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 8707773020082839044132) (lf 8121147479) (lf 8121147479)) (lf 136352529055768))))) (node (node (node (node (node (lf 286725) (lf 107213658325020) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 981880382318559260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416017) (lf 801715503818473480) (lf 5436416017) (lf 5436416017)) (node (lf 16712130803) (lf 1062939679261327396) (lf 16712130803) (lf 16712130803))) (node (node (lf 79791760605869320014209030) (lf 954873085252239432) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 131403384971407) (lf 8855256902879259574312) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398278219) (lf 801717702841729036) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195139) (lf 882798992432857130) (lf 3195139) (lf 3195139))) (node (node (lf 82209907356971112272592904) (lf 7822203192758487072784) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11585104751532957909018) (lf 100060658876470) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315693637) (lf 91269397528596) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 828760193340211250) (lf 3359035) (lf 3359035))) (node (node (lf 1946378251) (lf 95661404307480) (lf 1946378251) (lf 1946378251)) (node (lf 13490503816) (lf 131949717749836) (lf 13490503816) (lf 13490503816)) (node (lf 7584211023) (lf 134150351650836) (lf 7584211023) (lf 7584211023)) (node (lf 3506553) (lf 1062957271447371844) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597579) (lf 131954482479132) (lf 1597579) (lf 1597579)) (node (lf 57727649128485) (lf 116553870163996) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605361377491) (lf 828737105206640648) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710125199416) (lf 882796790993518630) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5033271307) (lf 1080980469741125716) (lf 5033271307) (lf 5033271307)) (node (lf 133602945163411) (lf 927833887450169384) (lf 133602945163411) (lf 133602945163411)) (node (lf 6241869853) (lf 828739302619283468) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 828760191729549360) (lf 3293453) (lf 3293453))) (node (node (lf 5570207763) (lf 79173159174160) (lf 5570207763) (lf 5570207763)) (node (lf 1728707) (lf 8855401025763917086774) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 909808493555744788) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 129754318340146) (lf 3293511) (lf 3293511))) (node (node (lf 270363) (lf 113254932627480) (lf 270363) (lf 270363)) (node (lf 59928820162635) (lf 14966489108) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722499121) (lf 7231889378995314442276) (lf 62129722499121) (lf 62129722499121)) (node (lf 10939293754) (lf 1062958370958999622) (lf 10939293754) (lf 10939293754)))) (node (node (node (lf 10000343173) (lf 1116985077504344104) (lf 10000343173) (lf 10000343173)) (node (lf 101166412513416) (lf 136347495530524) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045589) (lf 129751499767816) (lf 64327672045589) (lf 64327672045589)) (node (lf 138004951548122) (lf 7748515307749944885286) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 42333143965709) (lf 954842291477086224) (lf 42333143965709) (lf 42333143965709)) (node (lf 1387172460663029796) (lf 1080956277868068904) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 193522637176912) (lf 909804097522712588) (lf 193522637176912) (lf 193522637176912)) (node (lf 3522845) (lf 13153894448) (lf 3522845) (lf 3522845))) (node (node (lf 1677893637) (lf 9150539902853831098384) (lf 1677893637) (lf 1677893637)) (node (lf 56630151028807) (lf 1117024657037197370) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807751456828358694338600) (lf 8707664924895688933396) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3318163) (lf 9002902921859335503928) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 1080977167783411736) (lf 1318945) (lf 1318945)) (node (lf 59928551661581) (lf 7453115184498247565320) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 1098968476816900132) (lf 16443662547) (lf 16443662547)) (node (lf 963859940119330832) (lf 1062960569982451786) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 11208302727) (lf 1116999922186387510) (lf 11208302727) (lf 11208302727)) (node (lf 15906201741) (lf 119855089664028) (lf 15906201741) (lf 15906201741)) (node (lf 9003002017000365523092) (lf 6789140486433576091660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056439) (lf 11140923430) (lf 2056439) (lf 2056439))) (node (node (lf 11745222791) (lf 79173158928400) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 9150485876150976970798) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 738671705970737172) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 655408) (lf 3195179) (lf 3195179))) (node (node (lf 5838921751) (lf 116553869918232) (lf 5838921751) (lf 5838921751)) (node (lf 44535120453701) (lf 9150666034429723279432) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846250155) (lf 891794097059708948) (lf 16846250155) (lf 16846250155)) (node (lf 3178861) (lf 129754720993336) (lf 3178861) (lf 3178861))) (node (node (lf 1351717) (lf 900812289282998300) (lf 1351717) (lf 1351717)) (node (lf 44535523156041) (lf 6789140484234552836104) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434676557187077582389332) (lf 8117450188125295378468) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 109964249595928) (lf 129757136912476) (lf 109964249595928) (lf 109964249595928))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939219996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 100059450884124) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 9127198728) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 11006705700) (lf 16577880279) (lf 16577880279))) (node (node (lf 110512261111943) (lf 109964250021960) (lf 110512261111943) (lf 110512261111943)) (node (lf 130853629149326) (lf 92364077482024) (lf 130853629149326) (lf 130853629149326)) (node (lf 120410684874907) (lf 76971183046668) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 8707773023381373927466) (lf 3293443) (lf 3293443))) (node (node (lf 82209907429036952849055752) (lf 7379517363785671557136) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 516143) (lf 900819986133090358) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 765693303735009300) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 882803390479368242) (lf 3506491) (lf 3506491))) (node (node (lf 85232590957988797898440714) (lf 1080959575597105176) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 99740291179273090748661770) (lf 1080977168588996686) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194343) (lf 1098959680724336660) (lf 16175194343) (lf 16175194343)) (node (lf 3391869) (lf 129755526299716) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1089541) (lf 13087244316) (lf 1089541) (lf 1089541)) (node (lf 31339370061833) (lf 109956263641116) (lf 31339370061833) (lf 31339370061833)) (node (lf 8929206034056162730178) (lf 107761266884616) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153058410315284664) (lf 91266444820518) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403029131) (lf 117660831416406) (lf 10403029131) (lf 10403029131)) (node (lf 133052920774802) (lf 1116985074618302504) (lf 133052920774802) (lf 133052920774802)) (node (lf 6241820701) (lf 8707691942095406694412) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 97863514603568) (lf 3440913) (lf 3440913))) (node (node (lf 12013707411) (lf 9150485859658302554128) (lf 12013707411) (lf 12013707411)) (node (lf 97926681079912863791333380) (lf 109956263641146) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 990873288056373268) (lf 15503777959) (lf 15503777959)) (node (lf 3293515) (lf 1098976173398753330) (lf 3293515) (lf 3293515))) (node (node (lf 221199) (lf 136347495383064) (lf 221199) (lf 221199)) (node (lf 42336231399437) (lf 12348547128) (lf 42336231399437) (lf 42336231399437)) (node (lf 111225898279995991730552880) (lf 765702103586127908) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 107212047613968) (lf 129755660517446) (lf 107212047613968) (lf 107212047613968)))) (node (node (node (lf 13221601413) (lf 819750800632234030) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 1117005965339246620) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510330785941) (lf 1098953083654569992) (lf 121510330785941) (lf 121510330785941)) (node (lf 14020102025499227619420) (lf 9002893904764476096550) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9731940485) (lf 79173158895632) (lf 9731940485) (lf 9731940485)) (node (lf 93696104730989123407855638) (lf 7822239238048180518958) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 193522637078560) (lf 76972793921548) (lf 193522637078560) (lf 193522637078560)) (node (lf 3490079) (lf 1098986069003108400) (lf 3490079) (lf 3490079))) (node (node (lf 10000416900) (lf 963849493416689680) (lf 10000416900) (lf 10000416900)) (node (lf 98531217821732469624815622) (lf 954873077803089992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742795) (lf 8117396136133673811988) (lf 7315742795) (lf 7315742795)) (node (lf 3473761) (lf 909828286778523704) (lf 3473761) (lf 3473761))) (node (node (lf 2214797329) (lf 1080980466318344216) (lf 2214797329) (lf 2214797329)) (node (lf 61028197556295) (lf 6051198663690790535176) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 801730898994544676) (lf 16846315731) (lf 16846315731)) (node (lf 1080971122617221136) (lf 15838576720) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 11208417415) (lf 113260637044794) (lf 11208417415) (lf 11208417415)) (node (lf 1941645) (lf 6715398561528040243240) (lf 1941645) (lf 1941645)) (node (lf 47834326425623) (lf 90169349013516) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058960071049438) (lf 1098969576328986662) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1187857) (lf 756683907336044560) (lf 1187857) (lf 1187857)) (node (lf 31339772715033) (lf 1080959575597350958) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990891) (lf 7453223277486374420500) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 14093533232) (lf 3457327) (lf 3457327))) (node (node (lf 14429642887) (lf 136347495137304) (lf 14429642887) (lf 14429642887)) (node (lf 44535120453641) (lf 1080977167783411788) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930667) (lf 8707773011286746021908) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342701) (lf 1098979471933636664) (lf 3342701) (lf 3342701))) (node (node (lf 1026913085091496068) (lf 963862685005709340) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436465225) (lf 90169080578056) (lf 5436465225) (lf 5436465225)) (node (lf 136355885498596) (lf 891802891542118436) (lf 136355885498596) (lf 136355885498596)) (node (lf 116553870237720) (lf 134156257230956) (lf 116553870237720) (lf 116553870237720))))) (node (node (node (node (lf 1335429) (lf 13086851100) (lf 1335429) (lf 1335429)) (node (lf 31339370061863) (lf 954863182198259740) (lf 31339370061863) (lf 31339370061863)) (node (lf 102158438002440724053245970) (lf 1098953083654111240) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 8707854084876131860516) (lf 16577650871) (lf 16577650871))) (node (node (lf 110512261177481) (lf 131952334995532) (lf 110512261177481) (lf 110512261177481)) (node (lf 62125695688721) (lf 92367298707496) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191345281055680184474) (lf 1062926485121531916) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3449251) (lf 1062942977796210730) (lf 3449251) (lf 3449251))) (node (node (lf 720655664502898824) (lf 9150404794865009737744) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1597507) (lf 954863182198439990) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 93468420816916) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 9002902918560800620594) (lf 3178821) (lf 3178821))) (node (node (lf 15944730714125) (lf 900819985864507416) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314768011) (lf 1080980467123880020) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943791) (lf 6789149506826970382372) (lf 16040943791) (lf 16040943791)) (node (lf 3539325) (lf 1062957271447568452) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4630585349) (lf 107213658472488) (lf 4630585349) (lf 4630585349)) (node (lf 89464347826477860678565896) (lf 1080973869248479260) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1744981) (lf 891787499989942280) (lf 1744981) (lf 1744981)) (node (lf 140754200461496) (lf 7231952430489609371686) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 13624270987) (lf 79166716444688) (lf 13624270987) (lf 13624270987)) (node (lf 7852204083) (lf 927833890537193512) (lf 7852204083) (lf 7852204083)) (node (lf 68725718556701) (lf 107761535320076) (lf 68725718556701) (lf 68725718556701)) (node (lf 3424537) (lf 891813885987192880) (lf 3424537) (lf 3424537))) (node (node (lf 12013756563) (lf 1080943082922934288) (lf 12013756563) (lf 12013756563)) (node (lf 117111478853765) (lf 116553870311482) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500738633) (lf 6789203541226405904404) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211601) (lf 882806687403638840) (lf 3211601) (lf 3211601))) (node (node (lf 1319063) (lf 1080973869248479256) (lf 1319063) (lf 1319063)) (node (lf 51132727140421) (lf 14967079004) (lf 51132727140421) (lf 51132727140421)) (node (lf 17181843694) (lf 882795691481890852) (lf 17181843694) (lf 17181843694)) (node (lf 878301992559493136) (lf 13556645962) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 7231862348606289805445) (lf 1080959579020197934) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 1080980466318344220) (lf 11745452171) (lf 11745452171)) (node (lf 134705007206597) (lf 6567707499954620760076) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007735) (lf 909818389563260966) (lf 1007735) (lf 1007735))) (node (node (lf 5301739535) (lf 79168729743376) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 95662612365358) (lf 135802102669491) (lf 135802102669491)) (node (lf 942183) (lf 9396092940) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 1062958370958917680) (lf 3309861) (lf 3309861))) (node (node (lf 116558232961156) (lf 1116971880747565072) (lf 116558232961156) (lf 116558232961156)) (node (lf 127008023060679) (lf 109959484899400) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 882786896194338836) (lf 7181262891) (lf 7181262891)) (node (lf 3162467) (lf 990893079265935416) (lf 3162467) (lf 3162467))) (node (node (lf 1335331) (lf 1080983764853276696) (lf 1335331) (lf 1335331)) (node (lf 131405532717255) (lf 7305577260705321746440) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 7231952429390097743908) (lf 2007157) (lf 2007157)) (node (lf 107212048400400) (lf 129749620686928) (lf 107212048400400) (lf 107212048400400)))) (node (node (node (lf 13745036271623) (lf 131948912074810) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941189349391) (lf 7822203205952626606120) (lf 26941189349391) (lf 26941189349391)) (node (lf 118211661586583) (lf 7231871351402665394188) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658034801) (lf 11408900138) (lf 8658034801) (lf 8658034801))) (node (node (lf 44531361898505) (lf 8043537100045640073232) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639513) (lf 9150539919346505515054) (lf 8120639513) (lf 8120639513)) (node (lf 1990819) (lf 738671709728833556) (lf 1990819) (lf 1990819)) (node (lf 3244337) (lf 852016) (lf 3244337) (lf 3244337))) (node (node (lf 84626873552489231146975240) (lf 92362869375000) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 57729259970569) (lf 1080980466318344268) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429734148749317144652) (lf 81370840432660) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3482023) (lf 909834882237677636) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120682653817520134) (lf 92367298560028) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465169) (lf 9002749773083725561864) (lf 5436465169) (lf 5436465169)) (node (lf 136355885383892) (lf 909817290051633188) (lf 136355885383892) (lf 136355885383892)) (lf 131948911812632)))) (node (node (node (node (lf 1335431) (lf 117658683621404) (lf 1335431) (lf 1335431)) (node (lf 57728185999399) (lf 1116992771199516700) (lf 57728185999399) (lf 57728185999399)) (node (lf 118211795902611) (lf 9002812823478508863496) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259515496) (lf 93469628776486) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 900812294115631238) (lf 13087244364) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11216124826914795094032) (lf 7896107275837910876200) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810525) (lf 801717706465624076) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 134151828045866) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 954842291477364752) (lf 1204243) (lf 1204243)) (node (lf 680003) (lf 100063880249398) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 801722100888240148) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 1062947375842721842) (lf 3342661) (lf 3342661))) (node (node (lf 10478164982626875818004) (lf 1116992771199516696) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1053962173196812426) (lf 1080983765658763354) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8855513644349823500462) (lf 747687705076613156) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3441023) (lf 111063962566726) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483200005) (lf 927848736896958504) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 116553870311452) (lf 101716168319113) (lf 101716168319113)) (node (lf 46734814781461) (lf 74773770665992) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 8707691956389057855526) (lf 8389615675) (lf 8389615675))) (node (node (lf 7453250302387237781643) (lf 79168729710608) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825508373) (lf 954855488301465640) (lf 3825508373) (lf 3825508373)) (node (lf 1810644) (lf 108861046964236) (lf 1810644) (lf 1810644)) (node (lf 3375389) (lf 1062950674377408560) (lf 3375389) (lf 3375389))) (node (node (lf 1220629) (lf 8855364976076177129488) (lf 1220629) (lf 1220629)) (node (lf 8412670170696942895236) (lf 1080977167783411770) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129453998121) (lf 801722102901522452) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342675) (lf 8707746009480191049784) (lf 3342675) (lf 3342675))) (node (node (lf 1269903) (lf 116553870311448) (lf 1269903) (lf 1269903)) (node (lf 51132727140365) (lf 5460866824533992112136) (lf 51132727140365) (lf 51132727140365)) (node (lf 7852679219) (lf 11006246948) (lf 7852679219) (lf 7852679219)) (node (lf 107212048007184) (lf 120959835799626) (lf 107212048007184) (lf 107212048007184)))) (node (node (node (lf 4764803079) (lf 900827140072210486) (lf 4764803079) (lf 4764803079)) (node (lf 11476967565) (lf 1080981565829988380) (lf 11476967565) (lf 11476967565)) (node (lf 1098999269653364932) (lf 666609717644263436) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105595) (lf 91266445082662) (lf 2105595) (lf 2105595))) (node (node (lf 11745239183) (lf 954842291477118992) (lf 11745239183) (lf 11745239183)) (node (lf 1107986675685277862) (lf 1116988373153038382) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1925349) (lf 1062926485121990668) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 990902974870536240) (lf 3227943) (lf 3227943))) (node (node (lf 5838675991) (lf 3892543512) (lf 5838675991) (lf 5838675991)) (node (lf 8486430125394151096454) (lf 9150539933640156676168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 8707745989688981749780) (lf 15906726059) (lf 15906726059)) (node (lf 3211625) (lf 115461069619256) (lf 3211625) (lf 3211625))) (node (node (lf 1351843) (lf 136347764326424) (lf 1351843) (lf 1351843)) (node (lf 999912930287337614) (lf 9002677715489687502856) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389599349) (lf 8707691955289546227748) (lf 8389599349) (lf 8389599349)) (node (lf 95668450738200) (lf 134154512400466) (lf 95668450738200) (lf 95668450738200)))) (node (node (node (lf 40134926082057) (lf 13087244346) (lf 40134926082057) (lf 40134926082057)) (node (lf 91277957943850287122137102) (lf 783718702461075496) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1108007568553951382) (lf 8707610877302113878028) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105593) (lf 101166478721066) (lf 2105593) (lf 2105593))) (node (node (lf 44532435656717) (lf 783705503892357136) (lf 44532435656717) (lf 44532435656717)) (node (lf 136901614297257) (lf 9150666020136072118318) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315726437) (lf 6567788569145960087572) (lf 7315726437) (lf 7315726437)) (node (lf 3408183) (lf 1062970465587003440) (lf 3408183) (lf 3408183))) (node (node (lf 10330428900450345598984) (lf 1080956277062172696) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 13490503876) (lf 117656066375756) (lf 13490503876) (lf 13490503876)) (node (lf 16175177963) (lf 9002956945263654748180) (lf 16175177963) (lf 16175177963)) (node (lf 3375481) (lf 8707773037675025088580) (lf 3375481) (lf 3375481))) (node (node (lf 100616656707719) (lf 95662612267036) (lf 100616656707719) (lf 100616656707719)) (node (lf 7583965261) (lf 91268592222216) (lf 7583965261) (lf 7583965261)) (node (lf 8121147447) (lf 9002920925262728740900) (lf 8121147447) (lf 8121147447)) (lf 8321785880))))) (node (node (node (node (node (lf 90119) (lf 95668450738204) (lf 90119) (lf 90119)) (node (lf 8486322021408760414342) (lf 1080959575597105180) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843385361) (lf 828737101985349640) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130791) (lf 1098968476817162276) (lf 16712130791) (lf 16712130791))) (node (node (lf 79791760605869320014209028) (lf 1080973869248479267) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 131403384938639) (lf 9150404808059149271080) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733439179) (lf 828739301008605196) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 7453376411968333201450) (lf 3219847) (lf 3219847))) (node (node (lf 82209907429028706310520840) (lf 8855220860888101011472) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 11585104751532957843482) (lf 954863182198292534) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693605) (lf 747678908983590932) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 101167015591986) (lf 3391803) (lf 3391803))) (node (node (lf 3959660571) (lf 900815587817930776) (lf 3959660571) (lf 3959660571)) (node (lf 13490487432) (lf 136347764326476) (lf 13490487432) (lf 13490487432)) (node (lf 7584210991) (lf 8707854076080038838292) (lf 7584210991) (lf 7584210991)) (node (lf 3187075) (lf 115461874925636) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 136350381572124) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 131948912001052) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410953375891) (lf 9002839845076273135624) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554745) (lf 91264834207782) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5033385995) (lf 1117009268907638868) (lf 5033385995) (lf 5033385995)) (node (lf 100067571941522) (lf 954855485617045544) (lf 100067571941522) (lf 100067571941522)) (node (lf 68725718605853) (lf 101164465455116) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326221) (lf 882803388063301680) (lf 3326221) (lf 3326221))) (node (node (lf 5570256915) (lf 900799095412162576) (lf 5570256915) (lf 5570256915)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 81369229557780) (lf 16040911015) (lf 16040911015)) (node (lf 3490121) (lf 134152364916786) (lf 3490121) (lf 3490121))) (node (node (lf 270359) (lf 116553870163992) (lf 270359) (lf 270359)) (node (lf 44535388921869) (lf 90164181729316) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454063665) (lf 7453250307880231714852) (lf 62129454063665) (lf 62129454063665)) (node (lf 89619861536784) (lf 1098987168514834502) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 11074084997) (lf 1116999921246863400) (lf 11074084997) (lf 11074084997)) (node (lf 101166412497032) (lf 8322121756) (lf 101166412497032) (lf 101166412497032)) (node (lf 64327135043605) (lf 134149546344456) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366109) (lf 107763280150566) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9887797105876965343236) (lf 963849490866044944) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1499191) (lf 1116985074887098408) (lf 1499191) (lf 1499191)) (node (lf 193520221159456) (lf 8707773006888699510796) (lf 193520221159456) (lf 193520221159456)) (node (lf 3359007) (lf 990899676335603760) (lf 3359007) (lf 3359007))) (node (node (lf 5704458261) (lf 954842294161932304) (lf 5704458261) (lf 5704458261)) (node (lf 43435608825863) (lf 131949717749818) (lf 43435608825863) (lf 43435608825863)) (node (lf 108807751488355205487591464) (lf 9002812830075578630164) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375457) (lf 909828285167910968) (lf 3375457) (lf 3375457))) (node (node (lf 2214830105) (lf 1117005965339246616) (lf 2214830105) (lf 2214830105)) (node (lf 59929625468941) (lf 76974940848136) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662515) (lf 7231925407792333471780) (lf 16443662515) (lf 16443662515)) (node (lf 963877532305375248) (lf 14093533264) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 13355786375) (lf 107214598537270) (lf 13355786375) (lf 13355786375)) (node (lf 1351821) (lf 1117024657037197340) (lf 1351821) (lf 1351821)) (node (lf 1098999269653250196) (lf 7231862344203410636812) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056431) (lf 129753513033766) (lf 2056431) (lf 2056431))) (node (node (lf 13892706439) (lf 6715371526736136437776) (lf 13892706439) (lf 13892706439)) (node (lf 3825655849) (lf 900815591307804718) (lf 3825655849) (lf 3825655849)) (node (lf 1990887) (lf 6567779561946705330196) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 120952453726256) (lf 3309867) (lf 3309867))) (node (node (lf 12282159251) (lf 117653515763736) (lf 12282159251) (lf 12282159251)) (node (lf 57729259987013) (lf 1080973870054113352) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 8707754996888236507156) (lf 15772246187) (lf 15772246187)) (node (lf 3195245) (lf 134152767569976) (lf 3195245) (lf 3195245))) (node (node (lf 10773348921001831055364) (lf 92364077334556) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436465229) (lf 7231862342004387381256) (lf 5436465229) (lf 5436465229)) (node (lf 136905641320661) (lf 882795693897973796) (lf 136905641320661) (lf 136905641320661)) (node (lf 113262784528408) (lf 134155183489116) (lf 113262784528408) (lf 113262784528408))))) (node (node (node (node (lf 1106053) (lf 13086703644) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 900819985864507420) (lf 31338833174565) (lf 31338833174565)) (node (lf 63228026200147) (lf 990866690986606600) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880247) (lf 129753378816036) (lf 16577880247) (lf 16577880247))) (node (node (lf 92918464454789) (lf 113260637044812) (lf 92918464454789) (lf 92918464454789)) (node (lf 130853629116558) (lf 954855485616898088) (lf 130853629116558) (lf 130853629116558)) (node (lf 138003407855771) (lf 9395634188) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 11409162282) (lf 3318163) (lf 3318163))) (node (node (lf 79724190736521) (lf 819734302119346192) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515681) (lf 8855337975369133785142) (lf 1515681) (lf 1515681)) (node (lf 16443613413) (lf 6567806583544469602324) (lf 16443613413) (lf 16443613413)) (node (lf 3522875) (lf 8707746006181656166450) (lf 3522875) (lf 3522875))) (node (node (lf 14698111123) (lf 1116988373152940056) (lf 14698111123) (lf 14698111123)) (node (lf 99740291233316286277107722) (lf 1117005965608026190) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194319) (lf 9003074038853966594068) (lf 16175194319) (lf 16175194319)) (node (lf 3416479) (lf 134153572876356) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 783718705078321192) (lf 872488965) (lf 872488965)) (node (lf 57728186064937) (lf 927851479636181020) (lf 57728186064937) (lf 57728186064937)) (node (lf 8929188018558074372242) (lf 882780300735184904) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153058410315284664) (lf 1062940778772693030) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11476770955) (lf 131952335093872) (lf 11476770955) (lf 11476770955)) (node (lf 1089971177395601554) (lf 92367298854952) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8389369933) (lf 9002839847275296391180) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 1062947375842476080) (lf 3457297) (lf 3457297))) (node (node (lf 14161191059) (lf 900799098633388048) (lf 14161191059) (lf 14161191059)) (node (lf 97926681115941660810297348) (lf 1080973869248479290) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720617126) (lf 81370840170516) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359055) (lf 9003074055346641010738) (lf 3359055) (lf 3359055))) (node (node (lf 188431) (lf 8321974296) (lf 188431) (lf 188431)) (node (lf 59929625469003) (lf 14966784056) (lf 59929625469003) (lf 59929625469003)) (node (lf 140753663541484) (lf 9002776810074652622884) (lf 140753663541484) (lf 140753663541484)) (node (lf 756694357259911184) (lf 134153707094086) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 11074183301) (lf 95668450836526) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702000933650442) (lf 113258019799068) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 134704470319301) (lf 9003074032256896827400) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020102025499227553884) (lf 7453376409769309945894) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 79174300680324) (lf 756683904920027152) (lf 79174300680324) (lf 79174300680324)) (node (lf 93696104730989123407757334) (lf 9150404811357684154414) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 1062926485121794060) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 909835981346619440) (lf 3178789) (lf 3178789))) (node (node (lf 116558232961156) (lf 981863891926204432) (lf 116558232961156) (lf 116558232961156)) (node (lf 118211393167559) (lf 963880277192048712) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 8707691946493453205524) (lf 7315742763) (lf 7315742763)) (node (lf 3490145) (lf 8707773031077955321912) (lf 3490145) (lf 3490145))) (node (node (lf 270361) (lf 1117009263874179096) (lf 270361) (lf 270361)) (node (lf 43435743043599) (lf 666607514862911496) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315699) (lf 97867541135396) (lf 16846315699) (lf 16846315699)) (node (lf 1116982327450206224) (lf 16375513168) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 13355901063) (lf 116561319460922) (lf 13355901063) (lf 13355901063)) (node (lf 129753781928076) (lf 783718698031890472) (lf 129753781928076) (lf 129753781928076)) (node (lf 1540278906820018198) (lf 738667311682322444) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8658067577) (lf 9003074048749571244070) (lf 8658067577) (lf 8658067577))) (node (node (lf 9346855575561) (lf 7600815242275805528080) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136281) (lf 1116988373153185838) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925315) (lf 738671708118220820) (lf 1925315) (lf 1925315)) (node (lf 3506479) (lf 990907372917112880) (lf 3506479) (lf 3506479))) (node (node (lf 14429905047) (lf 8321728536) (lf 14429905047) (lf 14429905047)) (node (lf 57729259986953) (lf 1117005965339246668) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 9002920916466635718676) (lf 68727060930637) (lf 68727060930637)) (node (lf 3285391) (lf 891820483728162884) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 981877083783626780) (lf 1368103) (lf 1368103)) (node (lf 62127843434569) (lf 8117306057544056471560) (lf 62127843434569) (lf 62127843434569)) (node (lf 136355885498580) (lf 108862657576996) (lf 136355885498580) (lf 136355885498580)) (node (lf 116561319460888) (lf 1062970465587101788) (lf 116561319460888) (lf 116561319460888))))) (node (node (node (node (lf 1597573) (lf 113260637044764) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 963870381587218460) (lf 26940786663433) (lf 26940786663433)) (node (lf 102158438020455122562727954) (lf 6789203534629336137736) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 1062939679261524004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 756683911430455428) (lf 131954482479180) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695639569) (lf 900812289551695912) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956933029675162) (lf 1098955282677366796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 945849387216158762) (lf 3383707) (lf 3383707))) (node (node (lf 87970662170764) (lf 819734305340571664) (lf 87970662170764) (lf 87970662170764)) (node (lf 565315) (lf 963870381587398710) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 765693307493105684) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 11946033202) (lf 3195205) (lf 3195205))) (node (node (lf 18143888187405) (lf 100060658843672) (lf 18143888187405) (lf 18143888187405)) (node (lf 1053962173398212802) (lf 1117009264142909524) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 7231871364596804927524) (lf 16040911055) (lf 16040911055)) (node (lf 3359103) (lf 1098986069003403332) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1409392645) (lf 900827139132686376) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 1117002666804314140) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132995625029) (lf 111059801817096) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 828753596270444582) (lf 2056315) (lf 2056315))) (node (node (lf 11476885643) (lf 756683904919994384) (lf 11476885643) (lf 11476885643)) (node (lf 3422855189) (lf 7896161319033439420456) (lf 3422855189) (lf 3422855189)) (node (lf 68725718491165) (lf 8117450174931155845132) (lf 68725718491165) (lf 68725718491165)) (node (lf 3490073) (lf 101160438923312) (lf 3490073) (lf 3490073))) (node (node (lf 14161240211) (lf 1116971880478769168) (lf 14161240211) (lf 14161240211)) (node (lf 1026937276696404162) (lf 131948912148538) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500738601) (lf 7231925398996240449556) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244369) (lf 107764488110136) (lf 3244369) (lf 3244369))) (node (node (lf 1319055) (lf 1117002666804314136) (lf 1319055) (lf 1319055)) (node (lf 59928820162629) (lf 852031) (lf 59928820162629) (lf 59928820162629)) (node (lf 17181843692) (lf 891802890870849572) (lf 17181843692) (lf 17181843692)) (node (lf 89619861815312) (lf 990902974870585418) (lf 89619861815312) (lf 89619861815312)))) (node (node (node (lf 1105927) (lf 1116988376039227438) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 1117009263874179100) (lf 15772016811) (lf 15772016811)) (node (lf 121510330671253) (lf 7231790286609372577804) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007727) (lf 8707773021182350671910) (lf 1007727) (lf 1007727))) (node (node (lf 5301985295) (lf 900799095143366672) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 954858784151781422) (lf 101717107859607) (lf 101717107859607)) (node (lf 942187) (lf 129751768203276) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 1098987168514752560) (lf 3326245) (lf 3326245))) (node (node (lf 14228299908) (lf 92361661317144) (lf 14228299908) (lf 14228299908)) (node (lf 118210990497927) (lf 8855365006862502707272) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 107762072190996) (lf 16040960235) (lf 16040960235)) (node (lf 3309923) (lf 101162049732664) (lf 3309923) (lf 3309923))) (node (node (lf 303139) (lf 119855089664024) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 81372987424776) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 828752496758816804) (lf 68727597867123) (lf 68727597867123)) (node (lf 10938974232) (lf 134148204068944) (lf 10938974232) (lf 10938974232)))) (node (node (node (lf 22541666230281) (lf 136350381572154) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026184060971) (lf 7895990182247599030312) (lf 61026184060971) (lf 61026184060971)) (node (lf 135804116066455) (lf 747674509326467084) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056889) (lf 93465468076074) (lf 1056889) (lf 1056889))) (node (node (lf 18143082815497) (lf 8855193839290336739344) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524279021593) (lf 954858786836348974) (lf 66524279021593) (lf 66524279021593)) (node (lf 1597603) (lf 8707601874500905631764) (lf 1597603) (lf 1597603)) (node (lf 3326257) (lf 15838576688) (lf 3326257) (lf 3326257))) (node (node (lf 10330320810210796666888) (lf 900812289282998296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 57729796874249) (lf 1117009263874179148) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429788193594314408012) (lf 1062930883168305172) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3506545) (lf 111063828348996) (lf 3506545) (lf 3506545))) (node (node (lf 100617059377319) (lf 819750793317302300) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843434513) (lf 6567788562548890320904) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 8117477209723059650596) (lf 2023543) (lf 2023543)) (lf 131952334995480)))) (node (node (node (node (lf 1597575) (lf 117660831105052) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 100063880069148) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361361107) (lf 7231952413996934955016) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710259515448) (lf 765703203097755686) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 900812294115631236) (lf 1117005970372755534) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1369155862660448272) (lf 8855337967672552390696) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 6241869909) (lf 8707664920497642422284) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 1062942977796407338) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 963849490866323472) (lf 1543675923) (lf 1543675923)) (node (lf 1614019) (lf 8855364996966898057270) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 828743699055116308) (lf 7047274567) (lf 7047274567)) (node (lf 3162439) (lf 1098976173398556722) (lf 3162439) (lf 3162439))) (node (node (lf 10478164982626875817996) (lf 100063880069144) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8634058124478159274122) (lf 1117012562677792858) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 8707610890496253411364) (lf 1974385) (lf 1974385)) (node (lf 3506559) (lf 8707773038774536716358) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630683653) (lf 954870334661230632) (lf 4630683653) (lf 4630683653)) (node (lf 101166412513444) (lf 117653516156956) (lf 101166412513444) (lf 101166412513444)) (node (lf 64327135158293) (lf 1062924286098538504) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255135803) (lf 9002839861568947552294) (lf 8255135803) (lf 8255135803))) (node (node (lf 1155085) (lf 900799095143333904) (lf 1155085) (lf 1155085)) (node (lf 7852204069) (lf 8855401018067335692328) (lf 7852204069) (lf 7852204069)) (node (lf 1827035) (lf 909804095912099852) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 1098979471933243440) (lf 3391773) (lf 3391773))) (node (node (lf 1946329107) (lf 9150512881256066826256) (lf 1946329107) (lf 1946329107)) (node (lf 1026937276495052932) (lf 1080980466318344250) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500509225) (lf 7748434233061047418900) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359063) (lf 891813886658396216) (lf 3359063) (lf 3359063))) (node (node (lf 1237135) (lf 131948912148504) (lf 1237135) (lf 1237135)) (node (lf 59928820162573) (lf 6051162634893771505672) (lf 59928820162573) (lf 59928820162573)) (node (lf 7718199347) (lf 990882084149395492) (lf 7718199347) (lf 7718199347)) (node (lf 927831143100301328) (lf 13556842570) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 4765048839) (lf 927848737836482614) (lf 4765048839) (lf 4765048839)) (node (lf 15906201765) (lf 1117010363385823260) (lf 15906201765) (lf 15906201765)) (node (lf 990909030104334484) (lf 8707529812508821061644) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105591) (lf 1062940778772955174) (lf 2105591) (lf 2105591))) (node (node (lf 13892722831) (lf 981863889643995152) (lf 13892722831) (lf 13892722831)) (node (lf 1107986675685277846) (lf 95665833590830) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1990885) (lf 1098955282677825548) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 111057654333488) (lf 3309863) (lf 3309863))) (node (node (lf 3691175955) (lf 109955994845208) (lf 3691175955) (lf 3691175955)) (node (lf 8486466154191170060422) (lf 954873080487510088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 9002893894868871446548) (lf 16040943819) (lf 16040943819)) (node (lf 3228009) (lf 945857083797553208) (lf 3228009) (lf 3228009))) (node (node (lf 1368227) (lf 783718697226534940) (lf 1368227) (lf 1368227)) (node (lf 1071978770998050958) (lf 6125057697579801018376) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121131109) (lf 7453367401470543560740) (lf 8121131109) (lf 8121131109)) (node (lf 107214597963800) (lf 990907373722501202) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 79791760533807327459983364) (lf 109962102145096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 91277957943849737030778894) (lf 819747495050919976) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553853078) (lf 7231889365801174908940) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105585) (lf 9002839863767970807850) (lf 2105585) (lf 2105585))) (node (node (lf 44533509398541) (lf 7379481334988652527632) (lf 44533509398541) (lf 44533509398541)) (node (lf 16711622825) (lf 1080959576402952238) (lf 16711622825) (lf 16711622825)) (node (lf 7047258181) (lf 7231871355800711905300) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 129749620686896) (lf 3424567) (lf 3424567))) (node (node (lf 10330428900450345582600) (lf 1116985074618007576) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 110514207752328) (lf 1080983764853276748) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175177957) (lf 120956211920916) (lf 16175177957) (lf 16175177957)) (node (lf 3408249) (lf 13153992772) (lf 3408249) (lf 3408249))) (node (node (lf 100617059360903) (lf 927837185984806940) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436448785) (lf 747672311913824264) (lf 5436448785) (lf 5436448785)) (node (lf 7986896951) (lf 11006509092) (lf 7986896951) (lf 7986896951)) (lf 8322048024))))))
set_option maxRecDepth 524288 in
private def p29397 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1c1da8b4d08ba119c206848d083204f45a7807f00ae0174371407f864e079c8338f670d1e308c1ba86d90e2a1a0c38f838707921c5c343869909c2136c8108f4100fe0d7c0ae80710106087c71c407f83ce308c27084db175e3d04237835f07ae1cfc03780710d2e070c71c86b1038a087c0bc80828013419c7b384310d1e079c61183750db21c5c34386990e2a1a0c39d8327175a41942418487024a3d746a585bb082e104c0048161024e3d4c1c3807f07720edc6538f650096033c28980ed1bb208ac040407f893a28b45aa81cb0ce61324821874b01ea1a5403f86b502f1419634784e109ba0e72826c0fb0b42102a218c447088210ec6a58f611eba04bc21846d989f6138426e832f088210ec832839c8d1f079c61190671ece13ec01080b1194e00bc8358f37062e0dd4347904d065e1b642188f608d1f079c61180b1194e00bc27d871b0d1e1b548348f650a263764837c22b200141a638c868b0d46079c61180b1194e0284834506b83ce308c0588ca7005e028427d85190a2237647b2822b20021b4c34586a320d3416c7a950638c8e0f1c2bc505b805e0efc07d80c6a0a71a2c3b485748e5309b47b246d987860ea483441e78e523d9436c85111e6e079c8298f490162415665383b91ea5414e3948f650db2144479b83a11ea510c627084df086a10ec21846d98e523d942888f370a26376436c81e720ce3d9c27d905b20de4132824c22520011ca60f384fb2092376428c8f3720d61ca47a480bb016239f4653803b20a5413618b8329086a4132394c54d03ce41246ec85191e6e41ac8338f6709f63d4c1b885a10aea0c5c050802109f6138426f87650ed21a0c34587290e320e3c1948483086a10ec82a5057a0c60ae4783504983ce15ac83381e520ae146a0f3d0671ece079c82490711bb141e62a68574a0e3138c27082c30572352c7838045025a00aa824c1e720ce3d9c27184e10a26011c7b2802b20a2146479b85131eca13ec80e83c50076412438c868b0ed215d42a7825b1cf9412618b90490662352c21d812f1eb941762a785748dc70d7c7a041e783ce1b8c28c8f37007640761338ca68dc7079c6ec8039194e1b8c1308e7c8dc7079c6ec80651c72084c36c8f6503b2019c7a0851f00ae3ae4139901d00051b6628985111bb2010479b41e78db2079c6ec86e31cfa417412e8ca6a0bb1b640328e3920e23cdc0f38dd90a263d940338f4106ce147c18c8057003613ec1e2832d0e2a1a0c38f834b0792144c7b283c503b2419c7b384e109ba41742a6839b1e91417627d832d0e2a1a0c3aa84d90b7a417478346e38db2019471c90711e6e079c6ec85131eca019c7a0836703b20c6427d854f04ce1b8a83bc32d0af241d638c90738ef61da2371cca7078a028c19687150d061b8c839825083cf019471c81d909f6079a838c1d909f614646ec81e78426079a36cc0671e82015c00d90711e6e1b64836c5191bb11b6602b80671e821b3c34186d900ca38e40ec851f042607cc8368e7d20e709cc75c50718daa1a3c38d86cf0d061c7c28f831920ce3d9c27d84e109be0d9c1a6832f08d210d421d842f1eb941b626e84e300ce3d0428f80651c721b3c34186d900ae076410981f304e20962833c50f1eca419c28b8dd90a2a3cdc02084fb20d9416682c86e2a0df1c6c34786d520db40041128eb8a0d70eac1e290699e9202c465350678daa1a3c38d85171bb2145479b8041062e13ec8349067065941a628a905b1e6d419e1db8f52a0cb3d842438f5ca0c7138c26f82c31a9604b4156506185723d9a82fc61502de0b7a82ec4e309be0ab2218cf5d090e10c282dcf5306e23d8a82cc7870e29414e7b185191e6e414c1b88f52a0a7144c7b2854f0a323cdc18b8f63065a1c64345876920a5415e26f80230042145428c8f671bb20ae41568f06a0ab10c47ae50538aea41462d18eb8a09f00640088098a09b0c5c8248d4b20970084008814ea093142401f84470661411e2e782aca08b18540b7847ca087072c0d884c90d8e1e643a341258906121c7ae831d0b76049420b50418e521e1c350503f809a0cea81ec15d0bf605f4311903b8d6e1d443c250398b1e16ca81bc1b7036a0a3c33482e082af164414741518616056c2fe82cf0c461bec3cc877c813f055c0098150813b027c007809c8af70c8c81b45778af613442bb45b7a06205322d8c5b10cc216da81bc56701760e6a81ac4f90b3a170c336503389a6150a818c12b0252070a811d0230db140be2cd83dea05b130c1ef47258e8a1c92815c7870e5140a6341871ea04f07740f64005800a000429081f2a04b1c7c811c7870eb5406e18f901a9b4f153c2a68da68e571e1c37147218e421caa001c0050006153c12850218a3e0d2a80fc6870eb91c863438720a03b40640f946db8f121b6a80dc51508b60cfa396c68f0e59406636d87890dc9405e33a861ea02b1e1c36c5013821a40463a686af8eea1aba807c16902da00aa806c16b02ce00aa805c071040d402638287990f15401e09682aaa00b0224047802a8beb095414645ef8bea137c2f750038b4e16947b5500183ae079a7fecffd07fa100c7ffc409124d3ff67fe8935080a2d427fec3f91ff70ffc4954ff980d201b40e14ff7809a0cfa7fac04b02a92ef67fa8bbd005e00cc6284bbd9fea2f3401c8bbc9feb00c401b803d177d) (ReplayFast.packedGroup 6 0x1bea3b7c76f0ef106363bd818c8e6f1dec39b46f58ef61bd2351c77b0d451cd63c487348de71e2437944d98f0e1362340c7870d011cee3c3873a8cb71e8432d47598f36196a3abc79f0cb51d563ce865a8d9b1e5c32d44d98eaa1362365c75909b11b1e3ab84d883631b340d846bb8d9606c2348c6c70361063635d818c801b1a44006468d8d1a0032344c68900191a16342800c8d031a0400646bf8396132c3a4878f0d7e061c0ce878d0c7a19343a390eb8f321c1415d8304a197014422b833e860b0c24182430786120c1a1c7c31b071d105e18e8416a18f0c7c86550bd863e42f2851c1df21453fde18f8ff6a1530c7c85450ad83c242b27b3c52d1ecd41960e89064a1031554840506783a6419a5a7c323169d10ce2e884328d270c8c349504783c6411a0c5c30903151c7e191871e8ae30c642b84683863e1a0a81fc31f207d0f8e26183e2867b0c7c19e433b863e0cea249c4bf09250ce618f8338867f0c7c19f4337863e0cda1cfc323073d0e661918398872f0c8c1cb500783c6401a1eec4c307b90f6e26183da87c3130c1f0442d864a10b2103c1df040d080e0ef82028413077c10442a783c60a9a100c1df04010d7e190835e89031304240447f898211fa23ec4c108f90abe0f182ae8553078c15442ad83c60ab212cc1e104b10d86190836086bb0c841ae435986420d621adc32106b50e6e191839a873b0c8c1ce4479898211e223dc4c108f5126e25f849a892f12fc24b4495897e125224cc4bf093142ae19090c689ef13dc85550e98a2e40ba83ec1dd20f9411626090448557078c155501b80a2406a873c045214a0532872c5910b69438e08c8069040943860e98312a1bf05e486ec74b0d6b1e0c35a50db8402081c293828ca1b31b8c1c150d7825e055286ac5910519434e14480e501ba025a364c6c90361434601f832ea19f139c2f646e18f061b8237fc7830dfd393603481c283db0804101800f09b607b2681cd031c994336295862ca197144419f50c980ca01c41c150c780e214b41b050c581ca0384015432f862e0cba44dc3fd113510fe862843f0876355a862cd7b088e3e1a217c325085d391672384471a09340e8628d03088e3912862c43f087633fa0abc0dd02ad430e0c3819ca18303640e150bf83961d4c0ce86c58e261b1285ec049067942ee2c6858b09f142e63a587818f061e0285bc1cb095a132285ac0652167011404b442f8ba210ba731c325063e118a726cd0b1cc610f47264ef19d9a34cc21e8ef0885f04e421750b1908e1fec03b87d0a15f12b42548a44a15b0c8c2b384f8a15713a400f82068dd31c4437450a980a60cfa853c017003e025a852c01b012d428e0328206a14314ac293866ca13f0c94217509d8ec21a763a2869ca137034c13e50998cde17743265097851642562cc859509f10cae18b832aa127076c0518252a1230dd41b48faaa11f329c0b98c5aa11b0ba417589c09987330c8468cb70756336a846ccc3211a0ea465d508d875e330e6638cc3078232c2845d08b180e03ec643508b81fe04045e05089809e0532843c6650cba18ca5bfcb7f09462e12842c6710c99420e1d883ad1f2541fe01d907ea103076c0548252a0ff1414198471b8e8a1c6a83ec51900a607b283dc5170bd941c628785eca0db13942738644a0d7137426f86448dc714b437150698b0e0c3414a80d304f5419e06e8116a0cb19e420484caa0b70c5c1db85050659415e051905aa0a30c8426184c106c141360548250a05f077402781ec9f3340bc28585071f3140be6f485031bd510ce09c8432859b0c2c16641e783ce1c5a810c0350659402e190806b01d20d827b3c2d10dc53d767bf83c11f912ebe015900d054a0b7a5d6cf7f078a33225a7c0b10731226e20483f312611bae3cc86ea8337132c0cd87698e921d763c786be8e9f074c06e81188e7b36ec7138211181508160ef82048e3f02c41cd46e383be402a36cceeb07563b6234cc67d05f60c4a34bc6991f0a1a5c7ba46998d320eb41d58cce8d333eec1e28cbe8237074c08d469787660eac6594695898603a4817469381620e721efc321051e0f7c03883608d1f1a3c7c283c3199d1a3e1e083c719651a2e6658fd1078a3e02343c7510e9d18fe0e98118831718fc0c583048d07014419d42ab8ba204e4155463581ba18c60e981128ae3148c02f834c89ab4004218c08108271b440f3c7890d3105862c885b280133d8c0048dd920ce415c7b340f580960532004c1e7184603d400441278c6a197c31840098a263d948338f6703ce308c28c8f3706ea049c0048f490756153418d84fb065a1c5c343875d0e321a2c3b4905109f615242ee8570824f00d4019906d1e6d002634790671ece138426e8009062e0c7479b8f5d0a223d941ce84871ec23d4c32383bb1135002634781e7184613ec27084dd00123cdc28c85111bb23d94115839b024e329c02690010dae1a4c39e8f530b42079c611837709c21374347839d0906419c7b384fb09c61b4436986870d161d743b485430a92134c26a851f0a423d0471c8071005604742ba83bb1ec2121c7ae84170bb615ca093c3c90456400436886870e6a3d4c1bb83bf2099049683986d280131a3c27084dd00120e7207ac2311d7101fe39f87990d6100260048f6120ce3d9c218868f03ce308c1ba832709c2137426d839b1ea6)) (q (ReplayFast.packedGroup 6 0x36406d802aa41f061c31e8304a41b074420284cca417180c0b282cea413074c903c2ff23f14816259819ea40712dc3ca520193ba1e544d651ff9dfe312c1118e16a3fb089c6e051fb8a1a0cba87ad0f50ca147e633e8312a3ef47dc8fc8ddb04463aea8fcc231045636ca8fbcc07184a08945f251f18e961d343c087730c4619642d44753899a47c43818752a3eb100c1f68a4aa3e70fcc51a510fa21e13227bcc2ef1ef147c6177815b0bfa0b3a8f7c44b0935440e29d9102a3db05bc24051eb894625ba8f4c63b2249479e0e7817c9f8717ec30f4f7982b62d0a09bccc30eea3de41e28fc2826704dc09981c2a3cb3f0466b83ad1f19478e25784b1094229928f0c41908f1454e8a984af096625828a9c9c3096225ba5acc4af096212a452c4b438cee24fe0e79152880f18f431d8b4286a7039c2c7835287e324fc1f88b6507ee2d621f8c3f1080e2e2a49fc951127e0fbc4964b8f92aa0fd45c751df87fa0fcc5b751dda3ba25441fa8b8aa3bb10241f9893ea3b7166c07483e0a3b30dec120519d82ca46728ebc37b048d460e8c1832ca3ab025408c492987ce0ffc1fc8928a3a7473c8e8cb8307ce2e2a8e7c3fd08062d4a8e6d1cd12a20ff449b51cd87fe10245c147a1896e15bc33881cb07fa456c3d09124a39703540e483f522b647268088108a29303940ff828ea1df07448a4810a8d77106423e40f382ba43bc26640f1830e0c240e480f3033203c407c86bb0d6a05d2079c6c10d7a1ad434880f302e9467e2cd919ea38f05040e3819ca38b072c1fe915aa38718ec32751c1852a28228dfc6b70e0144b689681a2a37b05048ddc2a3232b18f40c38305232a06728dcc2b9182946de25984af148946d633986bea367011404c51b182ce0b6a8d7c3d10e631cc43a651ad8956073c8d451a582ca46928d5c16f08fd42162f184ab0c7a421487a9064a35313248d3d0f50c994696184860305460b3432dc7030cb52bce06a80d315e544963399124a347431414751a1864a0c8c24a519f81d20a3a8cec6030599466e00d814c9b13178c0a58d888d671acc0cc5199831e070a8c5c2f90626197c330918aa32f1b140cf51958d861c328c9c58703de1d123cac1870c7a1e540cf51918d6a1aea3d0c74d0cae1e8235fc4b30d7d463e18487050d220c140ac918d85420b7a8c4c1f705160a2433491888e5b0f4c1e8851f0e5a0e3a1bcc34106f1462e0fb828f231306fc17051878832411287ec0e921f94616063913f8d4e1c7209fc13f227d460e2a29181a03e1c5a8bfc07303de09128bec04521da025a8bdd0f5099145e60de8118a2ef012419c51758a520d7a8b9c75d033d45c609681528db31b64761435386a60f828b7d00d06012fee61e8beb04262fea8b6c58f22b145ae26690dd02fd45a6353876ca2cf183433651658b120f428b1c5cb0cd909ee2c4827aa2c3407c368472d8e5a1b1a8afc03b019145762b28258a2b712cc33984ca860f061c31e8306a2b319fc2da515780f2042a8aac1d100f2454e26690dd02f9454633c90f720c91d9e80f87668d5b1ad4356514f830e45360cf875d0e92131a8a5c6d70e39452680884cc8d531bac3545147811e033408d5145a01a0b828a1c0950235450606b83d2a27f060c0ce513d84da046a89dc57f09f144e606680cb005544de80682daa26b126c24c8419097944ce1339131847a046a897c16508e144b636086b502f11e5632786c58d8a1e52895c0df023144a612c826ea24f01941025125a1ee132a891c511066d44860ae817ca23f14b41af4115837a045288ec1250af1446e1a783dca2330d3c1f0866908fd445e0e584caa22b037c08b511381ba0a32888c047204d443e3b4819ea21b037486a510b830e067a884cec707723242883c3b7191144160cf876909951ace3ae86b2a20716142d65101899643fe3438776a1fb166c146427d8b1209f287dc56b04dd3bc621f8ef0a1f30eb46f050f78c9e43d63bc8748a1e74194878d01102151ba637486caa1df1a443a350ed80c2018c0e150db8d1a1b1a809c409202641923abc1b10ead426e2c783e0a107006404b507f8c2a0d3c23f507781aa042a831c58f0b694136339904989661322810c26105111e863b985aa8f3f1644145470f8e1e1d4a3cec1390f3717441564799801e006c0aa4797817e046a3c7c64d0a06193a3c6c50f0b011e2618b90768f0f077c86d419b8396066a3c1c43f1f1d1dee33b84c88d1f140c831415185de0542345c68f0d151dd61d990828ea30f1483f4745861a426a399c31720411c4e2aa904c8b6719fc2d944158a02412213dc30d04f5094e0ed825284a3076c128434d86320d32167c30b059d07d60ec81f483e707640f9427d861a09f21c6c31b07190b2e18582ca85930c2c164430386120c0a13fc30d04fd093e0ed824e865b0c5c1964329862e0ca2198c31706610c7618e841486970c641a5470f8e261c3a381c7130e051ae638986b883631d440d846c38ea21b0a393c7510e651c463a887268d6f1d4435b400d8e22003237bc7110ded1b5e38886d68d4f1c44353469f8e221a7a346c7450d191ce63a287388d4b1d1435247738eea1dca398c7750e611bb63ba86ec8df31e0c37c47418f061d023bcc78f0f191c1e3c787068d9b1e6436646918f321a4239fc7990e7d1cbe3cc872e8e0b1e6438246fb8f32) (ReplayFast.packedGroup 6 0xeac634534d876e0efc633534b9bc20f14635534989a649129a3c06706b94d1629083710a861d6c3b090150e3600141965343a55a0cb29a0c77d0c3d0f7e80583de8beb48b42fa5221a12a48828b5c1cf22d503ce0e780f2975f13cc5d747898a0a1e221abc60d06ad4a8601c92a08bcb140c2f246db89fa1b6a958c66f256147a625191e8a35f0fd48d75205839648128d6c6732359362625a8d88a2ab10148aa51c983a2472299fc039200111b601d846ca1a313fc868527b89fa49ea92bc4fd24ad07b60ee81eca67b19dc0a853398a1a4ce299dc67f06253c7e0b58f1ea0df00cc837528b80824a2a8adc1cb22b51d4618b87508e27076c389533980820cb299bce9304e6397299ac1b3037a045a728c51f0a423942999c36b1bdd4cc600a801721754cbe8fb8221045e2fc2996c3f515494cae05193298a9e0942993c48707390d5e27a84f3201e00ac1ab847ea35718548d5515189664542992c5fd05994c8e05780ab051948ae265873107a5471633c856f21ea4712242cfbf1fc612147ed51fd80fa0bb48f35091803605a49154f738a4a0d72498c3f9080a0fb44984f2d880a100c1fc89349e3f07f41704c35845a08cc8fe4c2b985630c661880fb0202323a618cbc701fe3032615cee5187203e46644c29985230ac848836f186930ae6148c3118560dac6174c299852424478f8c34985330c46144f1fa1220ddc7b74c35986a3e0a78ac52103e536366c682b705863c7a6c6cd79057234f26b4cd8d05720adc6b44d8d9a720b0c78a4d439b1a3cb41618d429b1b0ae415b8d8c986b0ddc1b68f72986330d461e8367186130d61b8836518694c868b182ac8fe7130c06f81c28fe31fc43f984f8a63f25b40a38a56a63b12b46bf531b9ae638041618fd2a633164c27c51c9852a034c20491c920c9466625f9198a62f072c0ce419f8396067a98ac6771f854c4e1d283cb16d943461b390d0a6230a5c085530f8b8e4a42986c5c70bd94c2e39f877ca6132e241fa8942a60f137c009833ca60b08f404d47258e4a1b52981c23924694c0611b907ca14708ec85152ff8982130c95b52ab886e0ea495552fd8a2240fa93ac501044a49d297dd2832111404e0e89012a4a7076c27e9252973f12845cf52f9841641f22f2c6470bc946068c0832ca5ef0c5c220868f20ea1d4297ac5e117294bce13986dca5e300840a652ef8e3a1a9c92e5255a4aa4002976c12d0299105601c8414a153146485452eb897e12e2974c3cb25a1429602290a502a54b9e290805b043e07ca837c50120dd4b962809000a513171c22c9288a5c744fc19652e18d6205f296fc4ff06ea08ac2a252dd8d621cfc23852db87ea035487752d980ca026a96bc051218d4b562e392d3825a0ab23aac23d2221187630e87810ea94b4602f852306954b3e85c8622a59b05740e786732597437c264503d85ee40f23abc511219511b61d6833088d7171c15643cd88da11ac1e783cd0ead4b261f383f3137d4b1e4dd83fd13894b163c08622a58701048a5833092d325a425284b313ad09ee06b827aa583132c87fd0ff0b594afe096908888670c9421952bd8a26444295dc4bf09864ae62ad8396a56f019c1ad52b58ce619428fac4af23e94ace0ef81dd047d447e038911ea56312ac2ed91f58ef647ce85c861ea3d747d48f98a2e92d347ac4b452af8cf618ca956d1810a8504560d9811497c7017c0f94bd197a20ae415d8bcc97a32f441618be2a55712145b952a989ce081a953c55b07354a962728204a547159c1ce52a189fa49ec94fd16120014a7605283b3018d4a6e15c8d44a4af15342d09256a52702942a69292a127153c849529986de3eb294bc2d1040d4a5628f836f0a891b6e1bb85a10a851a1636d8684a5270ecc1c6529185a20aba947c3c5065947b630a91eca51b0d641b08067070d4a2e01c803317851b760f9829d0dea1b72944c50f0be51dbe28792388ed71dbc3b55287a02a07ca942c043249d4a0e0098021019d4a0601082a6a4ff09cc14d527d89da0aa2347c54f0d1d04960928574a4f7147c2d0927aa4ef147c93b527b86d6150a93cc081213a150a93bc36b24eb169c2a152738a3e150a390c721071949c614a8574a4df171427c526d8e4a1b1a935d059065949a627285808a83407c2a0526782ba3f0c932d03b02f1498e2c0926189da17b292fc2a9054e139c00d8208a4bb028c063525b89ca082292cc5670176096292bc3a50ae949568b08542a4a7153c26c502f846e40ba209c4132001494629680710411493e04c924d8032033a925c06706bd3fde28a84551fed49262ad8580a48f012419d4573a0e615ca922c4fd0b4615d2921c5c70551490605180c8a47f116404f523d8d461b4a91dd02d06c148e62e285f2869b0dbc28f805d069942f628a90bca46f012419f5235808e48ce28b9026a4630194100522f861218f4366514ba2964002688c041007a3442915c4e706ba48aa916c1e103be0a2a915c429090116be33d85aea2c7173c8b152298c7a193a913cd491eb60b0c6eb45f5805643142fa5225818a07240cf52238a2a40fa910c28d051e095c0fd84f8a43f17ec30e521d8aba16028b2c0d722c9486e32f86690b5d48662fd815d08e1485e023802aa42b128c31d86730396469c8ad51af83a203548d784cca35319cc8d45213839e01e4202916aa423))) (q (q (ReplayFast.packedGroup 6 0x437c85b545f9ec608946ec542383c2077c9a8537fa6fe08941068e648c4b508c7f546218c4a194c310545d8bf6188aa2dc41b08f1516627c945788364112997d32f045a47daa29c67328a551562fe8df705464b143be81a70df64c92a29c4af098951462f085dd1579513e3a587490f021de430f8655213151365b485e116bd512e2f08b86a89351241fc83ed16e151265aa83e716b5511e8df82cca88b3f2c7bf83671f41510e535938f143d510624d81bb090150fe0a389eaa3fb056c8fe543d839e056ca0a543b8c9a50e6362819ca86f50dc1f383f9136550de4d883ed137550d61f3922a860718f4181517ba2f648a2a12c5dd2849500e2ee9402a8672bbc9c78acaa8632d4c9c78b0ca85f056c49f542d844a08345ff493f8ce624faa15c61b1f95509e7ab8f3f06ce3cd29b4d369284d1dc60e58770a853088c70651f58cde12bc0e791a90caa47d2a13ce03041a3972a12c66f2849438e89390e2a84b12bc0e792b4a84708947085369844a08646cc52b18462085c1118d9ca35b30a49b482408bb7073c95885db0caa46b2a10c3e711b5507e0a08c5aa4cb499430f518f8c7a463aa0ec4b127e12ba61fa83ff15d1506e33b84cca83319bc91754178df61c1416482730605505686f84c6a7e3050417a867727e24d729d9c1cd028203149d9541380824002a08c16f05c543ae31e81cf0ce612bc8b584cd127e46a43a381ab21d54c5e0a0915b09661d2c3a486b50eba05dc0d59316a65b0ffc99652b5a2f64ad287ac6770bba43d22d4c9870b52260a87ac4b321ea456a2d4c4030b51503e0a0814714a9503633b81cf271e13345848b290e921de42ee863d0c95502e0e784cd0e921d740a0935d22d606aca04c0f9033142fe85f84caa80f0bec31654058ed213229fcd363044a4dfa6c6c231044636329eccbf50b4e350e6a18d8da7b24fe470c4bf59b1a381c67782bb1b99068e0d18bf4a807192c32a861e8ca317743285401830e1aca9ffc14114354ff60a0916a8b5314e42d453fb80ce0f729fcc2bb058637429ebc40327ad4fde0ad86751ef2479c2d386b78d6e1e146fb4c1997e20ae460c53f582824c7a082c6af02094fce03f817c8ee70fcc0e78772a7e306ac0cd53ef9bce088c61753e9a7d208c41128beaa7db056c99253eb8932124c0c7909ea7d3380c1118c3ca7cf19dc3a953e582b61ace0a086b2a7c72c3c58f8b25068633aa9f0c7790efd1d4e0e78752a7bf19e426653dd82b605e29edc67909894f666a18cf49ad319e435f4ceb9ad233aa359c1c70d6605e2882c4b1220948f691e86b0a7af14e43b953d580820cc29e9c2b91e251dce33c877309994f463be8fc2a32346440bc53cfa01a0b7c9e6c135038540ee81d817ca79719e4201893ea7930fcc7bc53c78da64f1637a829ea78719848705299988a4a647f453c1a67240029dfc67702fa40ec30f53bda77240029ddc16f05c14ee636986f505354d660a093b2a50f4a1c3674bdd80360262001c54f000615d23b2c04117b915ce2b986d280071d943b6872b0dae000c8005339a6b21b3a808c1d1099a40440824be38a462f8a91ec6fb059d30766c082b71e452f768a5933897a300e492e923d2001068e0f28bd117ba0adc60e417f82fe2f620d0c1a1034a068a9dbc03d200105fe15b8c1882f705fc0d3817aa76b06ac0ce4c9f8572327a9d9c4b322b61da40d153b1958a27c46c48ab8a75f42ac8058288a75b0d740728288a7574e54038859b1ee54ea611782151b394e9e9d382f505d622ea9d3c91505d2232a9d2c97d05ea2b0a9d1d3a305ea0bac4cd53a3964e0ba44ec53a191ee0fcc4775397a72e2ac2999c06d040d37ce6f98c2504322fe26f9c231042e38ea6d1c2bb1b4537266ff93331c1933ae6f98ceb057637229cfc79d05c54e760248098a73737a463883ad1bf54e669a68de9077231c270ac0df0c7d37966f28dfb1bd20ea470a539787ce2aaa9cac07104094e4e5ef821917e14dae036936aa6c303849b052f58a424b9c8f9d0230a852fd65e88bf48e4f24f41f389348d1317840a38d84831b17748f984cc828b177497a41218cee07441fa83d30e621332053c5dd0cde03540e6861f0f0a1df435b8727036248bc366817902fa0f4409080a70c7605040a28075031a1a229c8c96b13b636244e6538f839e17f40ad8677099a1d2c9c5c6b50dfe1e049c54fd98c7a46927ebcfd70b463f629c5d32502f20aec30f5389a7164e229c6cfcb0b463f329c5c5a70b4a362a9c4cd770b4635d29c3c6610cd218ca9c2c66f0bba187a9c1c0ff18d94e06008801901354dfe70682191b35018e032806305c54df663580f917d54dee33b9379839e13329bbce07056a37329bac2bb1ba54dce1d58788a6e30eac399536f82b624fa9b6d01903e54dae16b8206a6d301c41ae53679c1e168c70651518c7a4542018c03117cd4d9633b92c4a6c73fac6c082bb1e454d860578288a6bf05049aed0df09994d6e0bc81ab03314d663958712a6af19ac2db4113837e044a84ed09d01014d5630d8feca6a70504896c1c722594b3e33086690c554b1696784cc8ee31dc42664df78bfa188a6f2cdf71bca0ebc6ef4df787560f046fb47718e9617f496241e7806a02040f387328b5319d42fe85a90c461e043b8535181ba0a223b9c74d0ee616a29a7d34f1bbe0ecc633534f878a) (ReplayFast.packedGroup 6 0x16a44b589d9136a1fe44c687f51336271418685fd0cee072c06b83ed258a133429a874b0e8e1e0439786cd0c3e0f442dc855309b21bc414f4d698cc253da2d4d1ad012a47ac9e689b30112531c349856b0b06098c6b493530b5126ce20189b2a6a74d4c99b4d69a3a635a29ebd47b13b54f3606f869303a64d8e1368116a6af155c2c051eba35a02549ab86930ad619849b181d321c251d413682e52926503499a87f323d64f341f6948316cd4f36a458b8ca6c74d5c33090e105ca4fd28bdc4b322f54d5e33090e105ca1a4c2b591ad012a01cc330858326ae51d49b153918c7a505c3be5363839e4f5c9fb8b132916283a9abd47504da4d5a9afc2a30966538a9abc1d326be44548e950c18cd604c49e64693a35a198434981d321c208f4137949321814d4e29c85a3137243d44af4d6992da27746b489aca43f050451a44a7838e129a899c5fb0bba48bc3be921ea18319aca7a80b72181208e11e823905c11fde16f823b05c502de05b94f48d27198487082e50fee46b406594891046544c087808f022219849ab90e105ca44cca3a809501121a4c80248af8b4a3fba349c18f097219ac09981bb00e619a4349847d1ee6527ca6c85ed248e53fc23394dd27c653149c8815b26c5208e33090e105ca4d4c3fbd4ff0fee208ca4188aea6a746b4087866b0222070c0ac808f0cc24d5c87082e5226651d4a4480cb012a01cc076820b200a403c099813126a553765fa8d4319d6169c1b58b64a6a753fc14f93f50de65314368935309724d8c911845f0bdd4d8e2309391028a073c9df5353a7ea02fc3338421092e157c38f849d07aa4d4c6e493632446545c800853529b9545e020803d1aad4d8e5fa936306d633aaa8ac66905be531c11f551383c604d480246938b26165c0dd866b0cd204cc0c78692a9130c84a4446938d260f7423e835e86af19a4a32847d217610a41ab4b9fa36e2e1c8db8b9ea35b44f48d65511896205049da550f8a4a0d82210c42109354d7e33c81cf26be29145148a6b0c7a46dc9bac56f22494d7e9af9483165530fe9ba8cf6987b30f42d385a3187d30f661e85a5189554361d08764a9130c8ca44950b81be0f729fac9d914ce520c5d0531fa7ea4c7a210c499084212f2a02c187280946b68d6950b0cc201c4a3a94c6aa170904a84c2670235541e7b285a31ec546b61c291ac9e474d9c9c482b71e45540e02e950180661352a74c06d298d46b62d8950329fe540408d82670cd2046c8a394992a0e14941908241235a077c038911f227211f4214841d0bde53a2a83c32106760ce427181eb048201c488f91392a0b107423e55038b6253fc1b6950196ce28d45b289b518670bd4a45436daa020db41bb836b18650db6621836d1f55540661c8fa106de3f2aa7fd38d0b4e16947f454c58bf617f45924c1d983a38329a9d4c526a653f651c8a371e4b177479254fb9f1e0ae478554f983a61fcaa7bc2e521c13c9651c91f514593c8e79185a31e4953d62b08258a9e70edc3b254f198723dfc1ba8fcaa9df05cc6b8514d89624532a76c52506b1044e0da8112a9b3136ca6c53f5a7ea052c4e754eb8bc217744e854e98482146c0ef9318a9cf37bc5f6836f1c1953961d58764975f3c7c5d75499836a5262a71c141232953164db94c5137153062e394c0a9c307ac28d54df83c2077413754dd8a0e3fa2a6dcfb51efe3f1c9558fc8a9b313742ce54d787da0f9c44041e78a0a079aa44c4e92911531e333866b0cc2531aa6ac55f0735534e2e3907aa9a302b405581c2a65b4cb447783e711d9533e007801101d553361f688eea99704d415354c980d60d728cec2a32339531e8508208a98b522c4af5179836645e2a61c1190482036c10454c1a316118aa5fca4d14d628dc50e815b07da24faa5ec1cf29770bd4a3c44a78282129aa5cc61b1fcd52de33784af099152d60a184b5296719cc9da5493836a524aa58c4af15d552be8049228a82b12b4a0a54ad8282071c33785dd24c95086a1088d8a957037c8ea549d89622c62253c63b094e0624a4e54798bba19dca3c5043894a062482154a982b617f40e785dd271e04049df54058966501490249b387e626ca0cdc4b103354e2e0ad85fd2715529e946837ca94b07c4905473187da0d0c26687312281528e21285d2a94307441fa84cca93f139c276859ca93b0674362c6c52131342e1398d0aa4cb056c2fe9264a9370b7c16e816b04094b2e33992caa90719cc0a09482a93306fc08c549782ba4642a4ac74b0991524e0df81168ea719dc3a95491883611f2a47c0f9262d50ee25a943aa91b0bd46a5548b8cde072ca3d548989de1672965c1cf028e12ac9655487a1ba1322a42c141054605e48df93248d6f073c0ad8675271e05042d386b702f1470e0c494392385520e25993b4a903077c0f182dca8ff42e4310547d8f3a41129dac1c709921d2c3a486b50eba4ed40bc547b89661774a3cd44f099151de917863d0f161932218c033086241baa3ac2f921c151ce177938ea633165c98c54718b463e32a37ccb90e3e3deaa36cf651e6e0f14653546b828e1784932535f82b6073c174935ea8d3106ca33c47d08f205b41ae5465864a0c8423c546382de0b8c822918b83c60c942e884f8a06f0be48c581f7206d1d4e3a9917f1ef136366c681a2a8c3010c04d50df8576373a85bc1cf0286)) (q (ReplayFast.packedGroup 6 0x220c0e786610826163c33385830cd22bcc3ca86731e3e237c5048a4d099a46bc398874707120b941748705062628740d981b514520b7c150879d0316126c5314731861a163c33088df149a19cc0e786670b0613348d7874707121cbc8a083410e6229141c58a63127e056c0ae8a1d14be0be489a81b3062524fe0e78673099a1d1c9658691127e295c0c080730932126c22483828e63163c52681cf0b0628dc03c8731297e46ac52f48df839e237a3cac58f0a3a29ac5c78b49039e2e1c06287948b7310642dc48838826163c2cf851d04160a7c37890291106253461988d111b6035c2ee942105ea19dc0e785830cd2506c9c7874b0e8e234c3c0872f05f23f0c31083d3069a463a4a6c58f121623944a0814101ae507417a8677039e160c334941b271e4d743a3891702b2057439782f905be25341e983410f3a47b2441c1cf0cc2147433488e312aa220c0a094b305ca4e9c18981b5231a41222dcc58307a60f441a083890b71253e02f81f491bf523c9ac465b82ba40ec7e144138a3a199c33086690cb60be418981c5036606d416f82a10f3a237c4a784130cee4814a9180ff12d626ac35f89da929f253c6b48a05052a29a451385dd0c7a46a424e84a3092e2982502ca0b05ea51e424e84a3092e28126b4d1c114cd253e4a78d6905ea19dca0583ff281935a617a86750812502a4a7c141129e2d146b48ba0929f0a5433c840915ba1afc58048df91be104c45a88bd119a177431e84b32351237e46f9049129e30cc4a948df91c6239417a9479093a128c24b88de929f412433a82f502824ed424e8497290612944a750499246255444194e28eb319bc824465b8a3a160c9c895190cb6510418585fd27da25ac4d589db054618f43378758a7db19d4a91465b8cb64fb450d8c3316514fb614a89f718662b4232dc58306160bbc2fe951b2a3e29a4513866f054618f432d93ecaa3f0bbca8e94a9168d54760a0815b05de03c2a8dc2ef052a1adca548a0a8d6f0bbc35b551988265464a8d8b26aa330734a8c829514ce2d145d08141054635a66b49194aa33056c1748add141252560a080f0a723160ca8c9391119222ec45a88bd119a19d418585fd054618f43acd20f0e0e1d629c8d519274e4e44489949511a552162b79228a723056ca8c85fd274e521446888e511aa4e141519390a90b52b40e3815b290a2492a8cc413122a238c4918955038e05041518883232952bea578306aa2b34141398d14aa0f010c06754e984ce0902a6bc5a70b4a3fcaa4ec5ef1b0950ce0e391bca8573d4ca158fcea83b25041f38938820b549408253d783a2506a8a7c3e711811e56258914e8ee30eac7dc41058f2a02fc28e86610cd21dc4189826704da07140da824729d20b7c039879d27ae481417a810508120ffc822940d14d229742ee85fb02ba4efaa06c2f50cee5016a3d8b84820b19dc2668b430e9a06bc08253d7a80a541c33b9518a31f19dca0d916b16861d1c0a081af035623548c788e48ee30b9417c940d283a535ca0682e505f250743ca851d03a219dc3b8943327ae25aaa19c2950b46256487a8990a83b1e54a0e840907fe2c64a548b84a83b074405f938f283a0a5450d949d27e150769c781d113ee4fc42589432a81b14743ca940d116a072c172867728f62332a06c2f905ca5034a0e5495839e19dca3d86b7122d50360e78677281a23844898935271612c4a4a540d87fa5032a0ec2f905ca02fc0e7938f11a65074487522589624892a74c247047e0194a6347958a3a1e5446584130b1e3c7c4ee93f58b3a25b2726c66b29d239341044795aa4a1e5278fc3ff07ea2dba3cac795039e02fc330866927ea0b9417483132a3a099c0da8f1f2a4254529fac1cf2a3e4fd23cac7952a4b09b42d847958a3a073c05f8794a40b19dca91896b1356276c0c384b30c7a1b149025523852a10244ac89850d7e2642a90c2a12a3e2d145d08a671ad2538aa8fc295081228249ac8b00aa3b4e8ca8dc295159d501633b82f5116a2334a0288bcaa332384a3d89528f2b104c4a888e312462554441867926b216943ca5517a50603d2a7bc9291262249aa7ac043013153be339922aa9bb17742f08946a9af0ffca62c409137d44ce3379132a6b7071c0a0935aa9132d9414a8ae4a8933a741398e688ee319dc3b881d1099a1d2c3c08df72883266c14a89828ee319dc45a87711175104e4ec898f052a232a041c413010550de45f89b5052a261aa18cf7f1f9a0eac7da5417825e1172a06c90f0d6e23629f1c0150046033a9e6cc7904e632029a9c313036a0b8299ecc3929de3d4a962cdff249b35c48f5c2c31f9d46b62d3933c9e4b003c9264d69974212cc533488392aa12cc47147f98b8a41ea3fad49305c51a4ea6b888307f222422dcc6670cd2510228ec66128ea14722d4c0cb292514d62bf85b08a3b46b428e85350b52163c04a80890cee50dc2dc895f13721afc4d045b98b1e3dcca1b85b10afe491ca2245a9812a163c4db896d138e0fb44ee859da36a26b229ad1ad012a022428e858f1ee601cc33085350ad615fc92390e105ca16742d485b92892522c79245b99ef250c4a128b128b5316742c7944507f251241f6948b147516762c794bf0b3a520c5b4459d8b1e520ca2494448a6b16c428ec66128ea47ac3498557235a0254076820b0b064f342ce851d1ad2) (ReplayFast.packedGroup 6 0x21e215849a810b021c0008084841f388c1078229043a3642a0ac55b073d0d661ac94ed281b14a43364abba8a22aeaa05d11f051e166ca764abb9576178c5634e3b841a088471d53e1a7c2192a9f6d3ed07b534a66948ec4a7eb139ca644e239d76388c6d953ed86be01ac8164eef9d8e3bbc21e8d2ca777014419c53aba8fa417a4b4c675080625a29cfc16f2356411498e939ea72f1974332862aa72b19ec2da527980ba168c27e82310a3e0dbc93c52c18cf2072c9604faf9fd60dbc7d74f43850640424e4d42713923cec1b28f42a09314348244a498ad629229c9c60d29214e46306945aa28316248a050918c1a42429c7c507267d4c9630a93baa63b14b49ca49ff93fe4f7a107ce2d041e370298ac5272755388e1098e228d2f1a5c663ccc7076e0efc1d28cb0a4cb166c191926529a93ef683a83289e670e947994cd39f12334c1d68fbca5df4bbc196531387860ed465252b18026006c04d52ab876a0e8c7604f7d8abe0e5a663ccc7074e0ee47be4cc799760e8466352658046425290aca9f07fa2a5a713d3691c4d481620183f907da2db28efc015003a026a8e7c0671ee547066648fb5075a3dfa5e8cdff1cb233247478fcb0a02084c5e851af9b7a3bd41098e28a31f36f477c82c31a5546362889246a29f14941ea9346a02301948084d698376125a634cc6b074231a2678ccf119f335a467c4cf18876111c6785135877a0f0c76150ffa72e0ff487f4e279b763ba41098e26a20b149c10151019d723d8c1188c228dd31554374871297ff19e488085aa972f2ffc5cb4c07980e3aec10f8e228287072c0a194149827304c1158dc2a1ff0fcc5524c01877e0e946604bdf97be39ac70b821118952f7e5ef8bf3042630025efc22b17bd43ee7a98c2306ee3d8a86dc9b3136925364a68b50a15f017c86d4df796ea0fcc5b54bffa56250b49c94bdf9b3e087c70b48898a023fca113c22711122fc45ef821d17c922264448229041e2ffa444cdf71849089e44482330436089c6ce50498a0a13fc70b50438a02141c2868f94a0770e8472b50118a4e0812798ce05075637d278fcf03088e34c2704c3ab1b7137de1098bf89ad310f47044d299df2111c6954cc3982208a45f04bfb9a4a34b469092ab1a512e5e6068e29042236f25c7ced11d8a0da46064b739da230341b78ef496e3303477a821f1c512d5e76983cb1dbd2bce5798c0b1dd20dd47614af395e60dc41bb8c0895e730441b98ec894cb2a5c54f83e91531298e6068a619b7a08ac77a48899bb2084471c487f94c221fc1fe888894c30fe4201889494bf3d5c71b821f1841293e5278bfa94b70fbc5524a5787ce2d5a527ca4f043e08ac6cc4a4f9c06084472e4a4d807a2f4a524c5051f31286677b8ed11dea3b9476d85a12625285e7688ec506ce3bd2509c5a116a128161d283b71d8127fe33c90fe93af12945b949c9a84e0dc41b58f3093770bbc93249a987fa26f24d2d1cf16c925a69ef853921fd258e2868764929b0fcc5a5493f9d723bd430d8ef89107050c98e47ffa9723f8a1bfc321063e0dfa3fec255019609ba3dec63d030e1e56a1c864e8eeb0c9400b831f00521cc60a6845e8e5b04bc2e9470fa2b61c3c18346f98d7612e2363d1b7215e2e5a210c18f08411afe8ef91d08bbf107c25e45db8a1e4c322eccc2701f232ba0c6c677031916e625784ca816f19ac2b08259016e02cc0e14413a64a06ac182438983a20e2209bccc3026e1dd41e383c31ef90f463e083e70f790e260629104868f0a8c0d8870d241d0b1665280f91841062e2f68462814f0bd42fd815d014d0416209858f020a0b140c5834707120ffc1fa89ba871319cc330858f0cce160c33483d112c61774a5091af0b721d241c482e505d61de4189895b036606d44ae82df0c7a1e74326849b12d116e62ee80d50ce6160ca50874b0e8e1e043979315270a0f4c4b385fd0682256c17c8553a3da14763ce905e87a319cc33086670b0619a48ad87470e5e177435f9215134a03541e8838929160b941758313036606d44d4899305be1e7424d43478826163c78f93f483170b1433084130b1e167c33385830cd225bc4ee8991139224fc33b830d01a652848d783470e8e0e2417282eb0e0a0c4c0c5899e868f19dc3fe87ff0cc2082c33385830cd252848d7874707121c141a3899f05f20c4c0c5c1b3036a26bc16f82a10f3a062c24d89d6868f19dca5087470e5e0f4c3a58781235e17f46fb86cd0c3e147c2a985d90bbe1364363875b24e60d1c1b7901101860314060868d0e5a057c82142c58826163c28e88b5119623344618677229e1afc45e41058826163c0e788830e6219dc3ca810507fe0fd417a947b1475041633b81cf0cc2104c2c781050cce160c334941b0e961d1c3a486f90f021bac397877918660bd42ee94a91f860b1406a91af07a60e241a085b905f20c4c0d981b528f20b7c24e84a30f3a12648f68a5a8b73073ca0d87470e5e19dc3a5878105ea17747e18a1728f2176c2518a150b722862162c5dd1f86160c33489ff1426292406982f92776417c0f782a104fe0b14a01824903ca43ea3cac7310cee220c0e786610826163c33385830cd224fca0d87950e8e293c38291af05ea0e24a2182f9062606cc0da8a2b05be0a843ce818b0936299249fc3ff07ea2dc23cac7310cee220c17a940a8e63)))) (q (q (q (ReplayFast.packedGroup 6 0xcac06351c5a63a1b8c87e905f2155459e6ff85a71c19458e11782211c1944366538f6327723762871c3f513893ac60ae93f3243137ae2c7950e9abf037414749d18132011c11f49cf81be547a4e5c60908f91dce2c28772938f19ec87249a9a5e24a4a4d3c6152821266675882b71a6525ee6af8dea92db0d3ca8d41ff8a7207fa4b2c257212d1fd6aa290aa8fdb004404b47eb8432168c2ff86e50de649fa3f4c39d0f164a923c7c02f24f112262b1848907391e2e95190fd07311c2e28a85f28e130efc78b46cb83ee0a3a329c4dd2a5519360088043008e44a2001c507041a09cc2d280028c0311542f745ff84e64caa165c4c122cd067e2ff88cb13ba0b2c06e828d0492074c4d6896d09660c1c0c3870d022e1b0c05f819e8bff277433981d1135a18f42ff87470e921c143ae877912da12cc0c3920f033a0aec32645ff859625b40e889dd0ce612cc8ad906501fe27642d9856b240116768b182ae8713137c2c042cb93ba25b42c889d90b36271c1f9859c84ff144c123424d88ce4c9c231424b88aa06a628a833e821b11dc1b04107820e06a408641ff8cf2100ca2a415fa5924b1a006c00d118a057c4b289d1236a269a0d3c96513a2269c2ee81870c7a19bc4b2800d118a07243859197018a26f20b1c3ff0711057e1ff89bc801b25940e9800d139e2744385815f267627342ee91c51379057e0af89d1001a273c17c89990826269a0afc15f001a273c4e8870b03a625940b189cd0cfe438418089a70c7a42643c58705241e0a842da85b10cd2163413690e30fe9058e4bd815f131600344e7853b0526057c4c5858713a21c2c4b289a92581057e00689cf13a219bc385827f0492074c3f587ef01ba4d4414685dd0b0619ac4d3841328ee26642fd81ff13964114099913920cd052615d8dc4801b2744904897b0cfa09fc12481d312ca1fb43f4870b0d320c4c4d3899905ca061c31e82a3060a1c2438286ff0f1626f4a4289cd221a262c12581f1049a0b2c16486530bfe18040d3816302be1e3c365919502920032a42c671290950b633f90e084ff2744385827f03a6259434c89a7285a273a13fc9d104fe2734aaa870b0ce2269c914856f137955564b2878b0e0a0c1c4d3470b89662592376d1050b6909fe33f90e105ca26644b289a7060e104c15187090e16273c37f86ed241225ec13f9553131509fe0f882c9059606bc32c827eaaa716448ac459981ba4d4414681c30b324ccaaa8c2fb0c1618caa25c2f105ea2ab25bbcb770bc6512a65dc3bd077632ea87cd55121f237d2aa8c3a70772377aaa7d54f07720f147ea554f9f2a0efc7c1554d8e4a4b42aa5c55b0739336e1db8cda9e2313c4a6f4d5f83ca371c78882b71abd55261dc83c51c092eb65d683bf076e32d2600d54918023ed41d98cc8aa933f3466b83a71f8113c627884e30b01551e27784e10b01551682286e2aa8746ac98e93248d0b182c16f41f38d0a07ca092c507024a4e3aaa0c5210a85336e193868b07720ed466d45798a9e15e2a9fca3d09662de2195d13f0655523e029948eaa7b076c0518680a15f0764857527981f249e295ad1850e653c8633992b4882f16ec20b4d3f9e42351c21d8d3e9e43111c21e8f20aa7714449245539809a033a268c0a309a154de0c7813a89a354dc26884cf26db4db41285537a0024a1c36784d32a6b1cac12852958a0208ac837916125294a1e9439000891f123c245845eaa6725f40a089f08df713f411285a32779104e17582a30bfa18f4209877d2709104e37d8705082546a625981cb235154c60da8312a5e317a42f384f8a17742ec2da51d583a64752887c1cb221d17ae2e2844f0bd5331e1c38043198d06460c892f0a953010ca54552f8c1254b633e8632aa5713b42f95197a32e1932a94c64109f20e4424c5523869e548a91bc37d246e0e1239bc3230a1e1cdaa93c051067d4bc60c7802aa3c30044978439588324e448f0847b0cca18440dd900f09f20e5424d552388f611e40df866907c15486923811a8c83190432184f8aa3f163c816551b81be0f8219ec0510679546605c839ca97f0134a5f54f78ab2156c24947378ab613e2391c7370e45538e1389250a60b011c98254bf8162033aa5cc06706f6026aa59c06706f952ae08887f2a95302c40155491815e00aaa47c519067551ee05580b120590d36814834c871f15341c744d58066033c07684d48dd3076c37452638a1e498a494d4f712520fd45a5547983a652aaa2dc60b0cd90b3e2fb8669059e07bc147513b8afa44ea81ec1cd00ee40f2951c0bb2545514603894509ff33fe41044dc79b8e0b0c15c8d36a8a314b41ae51afa6fe46ba6e3cce90576371aa26d16305512d76a2685e30bba2d72a21c9e500ee257a453c8a71152178445948a78bc617744534d879b0e35741d48d6ca883039410345cd80ee068a2e4c5cd0b9219b25bbcb790bba2dda070c0e10519448e2249122a773105411293b8a873071c0e488c0a01319bc31e830720121932a16c63d060e402484c45c38b86170433654278a2e17ca8d3c67b02c1131633984ab0bc618f48d384c484fb035c13e54218b1207c43a2541d8c0e181427c539f83ee462412f823ea53b18549cf52938c1218aa820d29d20824a4aa0dc67d21c14f2e03e93ca88ff19e423f4e23869e476a23fc1d108121332215c60908fd) (ReplayFast.packedGroup 6 0xcae195837b1f190e7e0f080670642010ca48432b8656000c2d184fd00160dec1b195670a42150c3b0875f0e7241cc39d81e10ea237841cf92571bbd1d4639d81e10006002c2d184fd06c6559c29085430ebe41cc1bd80670642011c0158f7f0176495c7bb473b8016000c2d1956709fa0d8c29085430eb61cac80a800706f63a0a003c2730a9e3c540038250873f0dec6f0836300ce0c84a54934d18ce417407f8da508160f242bd439d847a48d2195c0030b4613f4005837b06c60cac80086d1203e150c2908e46865700f4190806706c60dec005800306560e741cf8d54873b00f4190806706c60dec005800306560e7467f839f808605321cec37b06c6148493a875b0ebe4054839800524ae09cc1ce81e101ea34421cec04300ce0c84a54802b015e3a02195c4fd065610548008c75196600b429092750eb61d7c80a9073000a495c1398cb1073a31fa195c5a309fa1b4c3689073203e150c2698521248a390c059c3bf18e9000e005837b06c602cc821800308d21d947c18f95197203fc2d293c7271d000e1bd80b300160d8c033832100860e7c01581e10b621cec145942306563e0c7248f951d0a169400183ff0f950cae27a84e324ca0caa39dd0430e763fa4a798fca8e7707842d88f831c923e5474285a504e621521cfc0af01620cac7c18e491f2a3a143a880028657410c1cf832b2a1a3f121cfcfd529ca3ee2195c7510ec902ce1bd839f01661cec19580b1015e16c4a7f87711faa3e0c99b8fb907562bb23b8c5b1016202bc7328fe91d3209cc3a88aec8e77019c1908e0d03ba485a195d4ff08d216c424185c1126902ce706839f065610d41bd806706420774023802b016602ac05a86970b621dc4a7f873a8e6b1cd45554771808e054a1cfc321073e38340ee804721890e7e1448e0d03c2019c190804704aa00aa195c00b06560e7a39aca73052a23b2241c1d3022d0caea7f832a88d3553c2418cdc86570c8403381dd008e00ac2d8800b06f60cac23487351556120eaa7848319991cd6057936101622aac53c8751266d11a61bd832100ce0774023802b08d20cac2d8823d0e6a02bc9b080b101ea1cec3a887711f051d461db95688e77290c4df8aed0282341c1398d168e6b0c840ee802b01421cd479d94771eae32ac07f87510076461239ac5b109ae17062e08fca89af232417482f512262544305952c865702841b18f951faa099c66e954f01fe0caa234c32100ce0774023802b01420dec1b180ed08d23e5489c8cdd2a9e0caa234c321008e077404a8067005616c4005837b227211a405d90d314f24cdc5558483aa9e0edc65c44698d2e2aaa1cfc5b106f60d8c03383211bce380c9b38e1720920edc194871920e615d482e839f0a9a36b4048839d1bf10e7e1bd8de71c060edc03383210aea41742a68dad1bf2078405d94a9005631bc04980ff11ed002e00591ae873b078405d802a823b047410c82251b3d047670b820d1cd5002e00582191cb2002c10c95631cce002c2d382192ab6082c88884fb06f6435c1b183b706521c64839905d04b63872005d55b0416444427d837b21ae558c1b1800b1cd639741db85a506521c64839905d04b6387a005c00b042a3d5c10591112ac63f54aad84fb09b60dec86b804706c6019c04b839d1aea00fc19787150e56099c12d8ccd0bfe3a4a005c2152ab6082c88884fb06f6435c1b1800b073e0edc2d283290e2a1c5c38c873b0e6a41cc2ba84d7023a105e0979088823b444426d804706c6019c04b80ed2112102c08e812b025204b41e4831d06c250447af439f8416444426d80472ac6019c71e8097073b4224097812b025204b418ed5650602269ca7c400baab6082c888851709ba13ec26d837b21ae011c0ee956306c6019c190800b1b163fcc01f832f0e2a1cec18e83b907420ed466e8fc51fde02c4a549327073a04747f08483082d0c76105911109f6556c1b1837b21ae558c033804709b613740058d8b007e0cbc38e86a704ce096c66e95591d3d002e0ee8321076e169419487150e3a1c5c38c873b0d4e1cd4839905d0aea135c2a6826704b6320c74580ff0076031c205800b01420f240158361073e11a4213831d1d2d556e1bd955b2acd55a61d28f7aaacf0dec7235565939653e6a7c8360a1af011c10591110a2e435c723955b84323e2a86bd0d71cd208647f550d7886a10ecab282192ab6435c7ed5565886a391486b8e60aab7111c6c0513f80760cb489f955aaac7082c95e91ae884b524c99a8424aac319ec85d555f897a12e4aaec48708c5108621084b8aab700ecaacc0ff24b9365eaac8d970432379aaacc225041a39224b2c4ed12c9555e10c8c6ea8b30c841aa9458aaab0ee407f88ecaa8b00fc196552b9ea60edc7b252b981be03641cd442586420d541a784f90c1a10a423e92110056109495c80bc9cfb38e41398e7c88530c841aa816908513d367ab83a11e9910a623e842909f151de7ab83b91955515663283b91bad5046234831ca69300ec93cc4ff0a424d0a6cace3b1b2a08646ed4e3b844a38ea71ecf6b043238f2900d27924014b262c88104a58f3f2caa08e58a5831c5c38c92a5a03e41cc9a48542a4ff09c498e527987420eb466452019f6a0ee466045c181fe33521c9c65f0cd216d2086c32105b60b740df900d0cd214a42e0810d09f20e4c816432b8076)) (q (ReplayFast.packedGroup 6 0x220c005812112fa073c63a8a8505ca0d0403982cd07bf180c55f42cd8176220c00585b1024231d4001837b000a0ca40b4897d06c60b34561840707be04bc55c81470c3d0b3630c8300824302ec2d88341012a0b3438189d3131a23241a780d305fe27144ec858902411c0e05d82ff0b6202541668c751106000c172837b000a01cc0e783410e061cfc57e8b271732056c1a7814102ea2e2c8ee86b10e5e450239fc1cf25061cfa381ca5d069e1c0a3a1cdcf29e63c2a39fc67704de496434b940514851c0e50d8a6711c2292c1fa8f788c3f33cc6c18d7129e6355a166c0bb05fe0b32301c60302ba4fcc89742cd812a31d405d888305ca0dec00283290b620d040398cb113b223244cd85fb02ca44bc33b87430e7e1c0c3a3877d059a4f5c30f862307fe0ae43a84cb182ba073c7588b270c06337263ac0bb05f202ec4418003164a002c17285b1068201cc4be8abf039e0bec7588ac2964b269c09c9044910708ec98e44fb87563d1a26bc57b0515121e839857688df1074203442d83be009c001440782d2272a1efc6092a090ca682190491bd213f46f340bb800a0dec1b180670642101c237820b01264acc11f852d20a20ca409392070cfa06dcaa8863324a219a4304860507be0a3405d8567215a00ac97884fb085a027c2d880cf097a121ca36846919b6169c26b80ff18ae0af463344878b62220a216c1b50366027c2d88261055204ec21684870d16220e35c93670eca2c9235ccb75137e220c521432988de082c002837b06c60ca47bf90491bfe3f343b286631eba10d425e4663808231d2194c32906f60014203846f041616c41b186631f16378c8e6861b1f1e0af41588d5725aa3c2a194c37b000a101c237820b29fe16c41b190490cc632c419484351a0e53cc8e685ef0d71341e1b19049065210d43b880931c1e31b482d803f19e6412c067432986520cbc1db80411c1d32c6824871d0dae504c8248e0d1c1e0edc9604b25a8e22c9263ad14b065d2c967c185a51f2929e6706861b1c211ae69aa8fe88cc73d4c79b8f651bb24124a79446f880e019c2378cb08bef10248da446f8dc611bc238c67d2aa111be98e8271080e00142d88761008653fc88691632749101e1908091012a074c870865f0cc2198c33e840703be4c7437180dd20ce444c99193cf073d101e04885b10642002c0018021004e4514a7f810d812a01cc63a8ac3158a2a140e785fd02b60bbc2ee93be800b16c419081dd008e11bc002809529fe438432f867d1a0e4c74005800318ea2b0c53c8021228a2a14177825b1cf90016039806706f6011c2378d170472000ca7f810d04160d8c7a98f371eca3d8c27f83b7000a4b04194410d83ba16c419084d708e2043409390870cfa175428b863312d619a42948609283a096c1b085690722101c4ed410d8042077419089d927464c9481b810d228a04142e5865f0a520c4c1b081b7205a07ac4b584f913b60e442ee8407880e46a2238c02103ba16c419081cd08e24e8c9929037021a4514082812d0cbe14a41898361036e40b492c82f514ce2bf40a0951488e30d0433e8b252aa218cc0ae85f708e21d0c35c817705d24ffa592c67d2aa218cc30482e91649367e1748ace9a2f011c3b04d118dc60a3a237c067008e08f4237809698f3467c2bd446f9a0e31e203fc15d02fa01fc2374d0784ce419a63cc23d18f2444266ed2dd02f931e611e804700ce31e404b4a7794ee0a544794a7594f60a5447c48f194ea0a544784c7980ce08f498e800300160e741bd831103a6136c2d8826719ba31e41b086090c2a0c0266ecd07090531e626d9051004e008400985b1064218ac8b78cdd1a0e466408b906b0cda0f5463c4d0787ae037c63c4cdd89b6414426f84dd06c2536423e866d084e1912658c0030026025a63cc6970e691d860338096821b009c0108013226d001600583630f960014086475f9b06111c7f6410d84ce335a002c36300161f2c08685430eb61d843af90150e3641cc1968c79000a099c12d93cc98f331e412e905d1c3904361b1800b09a604342a490530ebd04361bd80030a4233741b185b10c3232c4196803f004e004c0338d051cd243a40968517047a38e408693a299bb10ec722812f1cc132c6005836325811f2e01d832d0e2e407c2a185212582399a3a8c00b06f60d8c6f18dff0f961d443b847cb8f96378a63ac09512f91f2e6cd8c6d268a09cc1308daa8ea331d438b8d9f203e5502195c3290a424ab2001c75100060cac27f800b06c653fc3e58dff19074b1c020929e8f9753fc3a88003065613fc00583630f96383c73380410a4249523e5c4ff00160d8ca7983b718ea366c636934504e60e7c6d5475180060cac27f85b100160d8c033832103ba011c01587cb0b461d441db8c7519064d14576936118f1320e1db85a306c6002c63a804709fe4b0482d8329007e10d40a99515073e316a63fc5a3258131d61db85a309fe4b043b848558a5218241b047519cb2000c3e585a3065613fc00583630a42150c3ad87610e56405438d800706f60d8c747839f19922eb43a847cb9f9a399c00185a70642019c0ee804700560cac27f800b06c614842a187610e361dc466b94a9015e1f2c1949345065a10d4139803f02a634623e5c3a11f811dc61dc875180760cb239dd27522c2105239cc75b0ec6405436b80052001) (ReplayFast.packedGroup 6 0xd5429490970cda533c0b886330c5641b418785f3091e070a0e0c0670006025c02280bb001600042b581c10cd62ee45d2828f2a661bdc2d388fb119e46d447440038002074c00181c126c5000e033800103a6043433e800307d60f7c1ab43eb8a520d8406f936286af0004086867d059b1e343154003800202ec005810d0cfa554487082e5059a4af42b5837b06c60c842608355069e1824315850f07be13ac81a882f1092200c0018832859b15ac1a0832110862b144be8a85039e0b3455c835709820d5430489a907bf155c2ac866c86af073c03983de821b02ec005806700e60d0419085a90df61704048933529260d5c421897d1586073c0e981170fe648440868b25157e0d8475882e507d5043605d800b06ae16a408685c086af000439f857f06ad1cfe05d800b000215ac42287db1072509442443578b821bec033873f01220d5a3a1c15b05de479a1abc483292603641ab91588e83035c2c494348e7f37ac8ac45c18df616a405d800b06f60d8c1a08761008a011c2e0873f0ec20d8c1bd80010176002c2d486fb008a011c2e080110afe15f43a091590b1e535499691c10e851d0603988fb116e23b41a081cf296e1d2c3a0921911e60d3c1c5932d1ef2239a2e0c8f70b82187c280875b01fe0ffc4b18cb48e8717046648f7f09fe00ec8c092c68e7f2ab4aa988f907fe074453d80d3158e456433984af0b06163c9158ab28df709b400045a9817600042d486fb26a2099483346fb8b5202ec005800106f60d8c03981d30ad609a41368263266a524c3f986fb158e2ad44c089f50cea0fcc17a93fc8df71bec54989e30e7330cc4ba46fb81da1bec53d89df186625c237dc00313e6255c4f4942507e62f42001c63d0966072c001912504e6169c1fe8e4912c636722d4c0bb001600042b585a914ea1bdc47d88cf186622da37bc29514fa29bc8a889de8c4b189447846b992e20a5445b4663895e2ab22d4c0bb0b52198c59290450f36269a331c067000202ec2d48097008e011400982a727b217bc8389393037e098c14445a98176467c2cf800100ce0d842aec4db24d11006286866287d310041f488ee89d7467c03383210122508c9a880dd04aa0a3c01586690852543a1f5c32109d614a417085a922890e2e1aa831d8c2a518a05dd31d2aa602ea166c5e3063902ee03380bb012e010c85a8001257a157498e82710dc615ac35c87f52156185423a82cd27261aeca0a879d20be0b9417d838b20e24f621c5c38b119224d44a9942512a10e2e1c58b8316da2e144df8b7f0bba19bca2783f526f50e2e1c589d5173650945ce438b87162e340e883ff23d10e2e1f5838b1f7237d49dc8cbe8daf361467982b91a810b3635c90ab0fea019c05d80970086000495e86e30f3a417c17d85ef059a02ec85a8001257a4f6235cc0670176025c0218013216a000495e855d263a0dec1a786950ab616043c684df049a0ab484f862527b2250c5ba83ff17e918963c1843f19b23f3c31295548c3f4e0c6ff455d80ce02ec3f6442da12a13e42ae828c863b12ac79042cda63a554c05d90b5263a09c4166831d084f503c0a5896a863b316c6c093b919e50b3605d90b51286003452a81411ae203fc62d40bb812a4c7405d9066824319742e940bb812a1b8c98e81df00ce0c8489c81670175040e2ab855d222500161128e0a800719cc25994ae8003019c1908005085a0484000809100061ff401540bb80ce14b4828802101ba0254088919902661fa434a87f4800700840018001012a048405d81030a5a3d9c9b582cd2a6e1fd43c58694859b040c296806720a2048400080dd03a604ca081c00329fe000404a837b000a0ca42d88363001654cc30f40038242000406e80950176019c001812f025a04a40958103051e149418e4103812a1fd4a55906680070004048814c800353fc1b1837b000a02ec09086d70002019c02280970476000c096919f041609c419485b105f20bfc8ee8103122624f449082a307ce1d0c166410385361bdc3b685b107ea0ffc59e8b1f082615dc1664001824202ec00285b106f6019c000820b001614b49b590a320a20b6408180970022004c021826f061e0c441408f430cda070c0c9848b091e1ae2081c6d70b62109c0e781031191109e033800104161b5c1bd8427198e025a213c00b041610b4002806706421bec85587f50af609bca548427169d1bee005852d0176428c36b85b1068201cc1a783ff12920b9417d88c91d624732000c6d7017616c4000823b15560ffc47b40018dae04841bd800506520d8c0018021000238343a884d70df637a41d08dfa8df70edc1d28dde8003467c13887390eca00046ad8f95007a400436986f520e60a742ba80ff0a961534a3740018eca1bec39f9001000200f467f852123e63c5239fc6d3254a1b4239cc02109ae4a0c34b46fb9c961cfc6ae44d7a33e535426b46d7824209c405d80050df6082c11d800329fe1b5c39c475b9f96320c7218d550e7f148401e92548daf0dec1b186d68e730484138837b000a0ca41b1873f0eca390c7c185210e72150a39fc37b000a0ca43a88e028daf0ca436b8e0525064d2a36bd2c70eb61d8c80a86d7200200040208e431e2a3e0a37dc067012e00b40908271000a3f346ff86fb1f951c0e26e92608c070fd455842cd9fd23e347e693451ccd0486a7f85b10176))) (q (q (ReplayFast.packedGroup 6 0x18f4337875124ce228a0d3c31f00060c8467584f309c213bc18a84e906460c9440087e7034e1fc425a814b1a7e33e41a490091afa35bc2df850d0dd1067627984e10bda005c014814d1cc5062e17882f5108d05960dc8165033a0b1c00f84e90316081c240880483170d0c176882509e600a4270831f002e0c9424282e505fe20a43ec814d0bfa19d40e6815b28d6062c40d448586860bb441283e310320fdc24e90650e961bfc2429207105251cc3ec4485836e1f640ad82e928e60b3ca96882885db0b1c1a183e30b22121440c880507ea1f64a39882905da481a265c26321a9121600f84e90416081c240c4e1002e409c8538b9687df073403b9310833b05940ce81b887a31abc3a684ca833b06743ec430b85b2081a0cec80f09e600a4156880b0dee20a44058321064a47b441682f5093a18f433785dd21321e443c08fc3103d05960dc8343093a0f8c2798029002e0c8419281c902ca0c2c156814d07a20fbc42f885b01aa050418481870c7a067435e86c30d221e4c0ac815d2132218c432860909010fbe2798029055a07241f184e106420c948f690370dee429c2f683ef00ee42c441e883510820bd406a8309030e0504a4b43ef89c2005c8138029029a13cc15681a287a313cc270801710ce40dc37b90a71096409c2f685cc868f02fc885430b82ca0d0c01484f3058e0abc185876310f90c2e0ad81c9093a0c2c0a082e9068e0684062886a868f1b0435a817500e601e41bf88688617072424e91bc82cb0d0c1f1816501aa1f9a0b2c343093a05943ef9037214e1f8c0c388010c7a0724279802909c2005c156814d204e1bdc3fd85ed0cde17740d1919701f226646e2416582ca061c3f141658616072440087e3068e13cc27084ef09d20c84192815902ca11ec3f843438f5a1f541a191b50f710d0e1f183d0838b061c8e341b98ec206e43e881c50f5240dc3d882f706420c948f687c702ba19dc014831f002e1eb485b87310f8507163ea81b90fa21ed420987b883730714270801703720d0c17f87b1214e13dc8138b96868707142c8933b05db06dc86a82630b5d06e633f859109e613bc3058699036606e48d086450cd907160e287b50686182c17d867d0c5e1dd439f41c58f9a07143d487b102b60bb433c87a90f5a42dc3ba87c2838b0d0c3e683e30f82481c0e281b30f5246843d6867907e61f240c484a5028242fa1a1c7d106861f341f187c107de14ec3d890370f6a0dfc039848487df1f441f787c309e6138418f83250df63f7c7c8843b0be23fc21f7c7cd0cea0d0c1f187c10b0a0c7c190832508ba0dfc2ea807307de1f1c8f687b5090b4f243d443ef86460c942fd8485176e187431b87c886870f8c1a187d10f9a1eec29c87c107de3f2a37dc4ad0f590d0e3e683e30f821eec1f783210df61f1c1a187ad1f4612cc3ea47ed88261f7a3f4c3ab1f6d1d860128017019e1d823cdc85b0fc621e4a56887c8c6f18dc24947838cea14ec81e47618f061e6c2b5954707fe098c3f490d5105a06f48d087608fd307241ff87ed10fa47a43f4887303024682166c63d05991fb60c387e9818a07248a6479b8f0615ac1f18891102a2274435863d07ea0b323c1c3e3063e0c8c09b8891102a1d9444b83f710d646d444e47658cfe05823b1c2a3105a00a400b8801029a056c0a082e901e234723b0c82103a247a23adc4b30956206a3a8c14b0bc650ea3a0c0c520250f8e2cd8321064603a41f1473f89e613842f946fb8c12519237cc321064a056c0ae886123da228a37bc2fb0c160b7c0da86988cd70ff42b78bfe8c9b1b8c8cf4625a69e4e6a2e0c0130022064a03fcf2d24290006000809d00ce5184833807e8b531be425e44eb8a1e10b2260c1d30d3101fe000807f0139128614988fe80ff0004033946103a64454000806701364ac403f931d25fe4adc1ae8f7309b6139425085810c99128633f90e10cfe1282254c1d3222912861809321134d123e4f291b5151510964f189f508262782206c3f315310fae7bf8fcf088e35c21abc4a1096212a452942cd8966072c892424d8a52182492541c19c764ea46ca410da7020e6a05dc0bb041a555a05dcc7b044a318203fc00125fe019c33e81d328c24cd4a4987f310aa4adc1ae8f730c56136c273866d0be61aec836400b8b1e473a001cdc712f5000603380010176002c08680030cf616d433485910aae37ac2c7862b00fe0244287834104c609b4a498425139620e4417884910761f6c3b7841923c619cc0e7874080ff000400183210176002c086867b0b6a19a4315850f0b1e019c6f5858d0aae199c1bd80970022005499892a7135201fc2e284bd0376126499694da80ff0c841aa926f1395000e0e08067021a000c04b8047008a010c00a8013002219f405d800b000215ac1bd80730682098c1ab824d036e0c4c17282cd0c5619a4304828b07d6118c233840d093a123435c8a77039e01fa246cac512fa2afca9992cc87d712f424693b0859b06fc190862707be0fac97883d90ede272ca87424d84c619f4144824d061e049c31993870b86182439b923a849b19f4aa88313049a19a42ab82cc891b1ae437b88f111f652d4467424d86420fac304862702e20d840e1902d0326156caaf824d091a18949d843eb8c560f7c336850f0b8619043224357802a004c33e95510642136c273852506a2) (ReplayFast.packedGroup 6 0x5be00b80df02de18543fb87f32a2602b408b44b585fe0272240c59b29a911b65b783f323a11196a2e930b243110f622a90c68873148428082130a89104628684ff1b81103e41c88430ade21221f1c6070a5d0f361e692ab1dba0e8476343cd9db23b9c1d48ec2871f163c9ca438d82e630321b2c0170bce17a491043458cf20c82198c2ff047d0c9633d862a864707344dd4321839e4d7218fc10507b50c5686e877a8313338c68782b91a3505960e890f0829f07bc13e40c985ce5292014c0c523910096111820d17ed007e30582dc802f005c18f802502ca053c11c8e471f163b1401482691f1a096c3f58e82802f00942708017204e009413483210646007c7ce802502ca3efc1b384ff1db608e41058029017e0c7c34b8fc10b461f2a00fc02504d2007c28284ff1fd1007e0128165003e0c7c00b8321066203241b1814f0472285c0c480ed013106262a68029014a0eb401d831506420c9406390410d421a9c815871d0eda0e3c23692451fb63eac732840f08220d1485740c98a9a00a405283ad007600942708017065a1e2438a871d0e3240a480a902b0d4e41cc1c6838f018e032483c863b03120724338902702ca0c84192820b04720d947688eed175238a41e6857086cb168c14a8fab17c63992198c029014a0eb401d802502ca0c847d68331065a1c5438e90150d4e031c0a7820b04723bdc7f48e670f960a545f1433186423eb41b38fe8829f0f8c0124029804a138400b9027004a0c7c0148267196900a60a780250052099c6474029841600a418f832106460c94844826704d2335465e8cd118b61a5c66b84ff087a31fc868414f863e0c840ce4025804a053c18f832106620d94a224331829e0c84012831f1f560dc4a22419da88a0d941b88faa829f053c21a84650339053e18f8de3029e0cc421c8f8f056e48fc6ab4439863e0cc415c8de286630c7c6f18f0b06623e3c161848086630c7c0a783311aae378c012836302ca13cc014801f09c2005c157930d057a3cdc17e809a866300a418f832308b24a247fa8697112506e628692c2829f009418f8321029e378c6f783651bfd053e0dc802500520c7c00b8325029e0cc4398875b11510cc6192831f1f0e00a400b84350872054c6ab414f82ca005c1b1801f0136082c01483250a1a010480086d50e3612d41988435086e110c0a78d7a896b0c8c1d483b51f6906e6012831f06423e247d483651f91067627984e1086a17cc0dc402580520c7c00b8325033a13a40124155a40247047bb83a7196900960ce84d502ca00a4012801702aa06e4442881b096a02fc06780950fde20fc37c814105e222a425b912c896b0c7c19184bd096906760ce873e89df54ac79b419d864a0c7c0ce845f09e613842f6816509720c94191801f063e005c19084ef214e481c17f90870366126a277d20906fa026a25accd3096a3ddc1d88cb489ab13542ea8815113a46a431e886a89ab00a418f8017064a1354274c14d08c513560148017112605540dc44d19e6e0ac47854485a0c23c1a240c31f002e3c2c9768d5688cb00a400b814e86ff00e4268416586fe0594240443f857a355a0cec029002e05320b2c31f064230a41bf819d0f7613a40b2831f06fe222c44695470ade3e320cec31f02ca30b421f8025002e03b407c80cf196905961bf8029004a005c232848502ca1eec3f28811019e0534062941e82cb12141bf846502ca21440ce843f004a0c7c00b832106462234274888b2a8e0a4c2b78e0f1f5a31148f2850d00ba1352274c88d0646273c4088693236a21a225ac3a907863302242c37f09031194440419d89c2005c813820b033a119421f832304ce096c1348481096a03e46608c8119ae15341d58505090a4dc225acc37178e300c622854d075600ec282832d090b1c5438c872b20e649c4389448188ca0c8c2408c37178e300c62283ab0076497428292e289030c7c191803500ba020434d86a30902479466b925d1d35120601a80810d3e1c7428281e726e20f14660419d86420c8c7ce846506fe12047d6826b033a32f2240c32106463e741d5888088cb0c8418f8c28887f10fc6de846500524222232c37f063e0c845c78d2b0fca0504408443f887e3ae4279802905620ab4755443f86fe303418f8321171e10fc2328eab05f22174151886888cb13cc01482f9055d10fe41b83e314c10f3e1e78eaa87c7138400b9026879f0ae477c43498a1a40021a1cec505db258c6de420f8a46253a0dcc31f064a069e21f8f8f1b0a10f47ee419d875a22020c5c1c1041d05960b281d3003e13a40c592070d32081c9a8826120cd062e00b8029029a13cc15683e309c20c7c19083250bda067444f8829116621e43fd8309030e071c0a0818b10ca0a8c8de82e902b634e424e8465034d062e1f1889f09e613842f6801706420c948f690371156409c0c5815d19d6398c0d3c4f309c217b419188a71ade0f3c8c8419d89e613842f68017005205340ce81a710361a243ec41a7914e13cc27085ed06420c940d3887d10de1f8c337814b05ea071c933879b23da21c20d3c4f300520ab40d381b90fda20020dcc187038e05046a382a310c2219c31e866f0ea1069e0c3830909e600a415683e304e2138400b832106460c948f69037204e33ac0d382f5038e05046b781b9114222b41e79496837305040e382f5030e)) (q (ReplayFast.packedGroup 6 0x5cc6c1483fa1560e0a41ec1c30ec61f4241bc6650cba18b241acce31b4636ba391c81519dd102e391840a905f08ec893482d89fe4d0a415c2d124a120a63db8208904f4abc093850f0f3d203e096802a8293203c0a4482580c24fea410c515089e48e240fc81f028e052c45a481f918a050446e481d857a0b046e2481b8322125a249c6410925206615e82c11c21205e0c981c2902b0af41608e0690230af46ff480f85862662406c76108f5202e6ff8fcf05723c5a404c8eb07ea2a62403cdbd100b34ac15b8eaa90031b5c3fec2c3056e3c9a3fdc7fb057a0ac469e47fb9a920adc78247f7856e0af478347f59ae237fc15b8f168fe3045c99a813b0f151fbe20294cc88ef11dc8ba47ed99123b0c1d38ec08fcf4bf428895208db31b645028ee107423b2a3f2c167027510363f2840311d6546c20647e5953e23dc1f6951b15611f8e288842c8fc30a040e145d18a1a4f52036c06d00d2070a09cc1390ba24a42346c03507721a323efc0450b6d1f7630594068fb318f48d4456387360e642b184968f83044408785b68a5319a429485f106b90e8e1d187c08faf0e8ca2643df87460f7a2cec3a30b3916661d185988fab0e8c99047d3874653422e4c3a30b91170e1d185c286b30e8c1ac47d187463fe23e7c3a328b504ce1d181328f8b0e8c8be47bf874643b23dbc3a321411ece1d190308cdb0e8c33641c38746070a3d7c2e5186a4cbc66147ab830e18f48cb45b7874616da261d1e309851e9e36887a5a03e49ca3d1c457013d1df61e289628e7b091483e43a387464bac5da46e7801e466a36fc04525d91aae022814c8947128c4f7468d81f64ad2303c2f524cd12fe0ae832087470e8c25f84c38986291c2518a40898712942598b80893f127c25689d6893f290424f8a3c8747130c1d18bb089874aec26143a387462eca261c4bf09862d3c5dd83c71745181630386050cd21e4c2d745358a6a1ea2327c7750f7518be61f82c3253513560089082863b0c74198d31d235509ee4e8809c83ff114496b41e1878e3b2a00ac01509a904fe304862e8213318c64282b9192d029e0e3935e802b19fc8318014804b0bac0ff401d8cf216b200ac0a7003a005200fcbe12372301200ec3ff07ea223a00ac7ab0fa6083427a81e3004e077427181df03c2005400e83310f9e17b43d3814d0bba05040848d0b031100763e9820d0f7e16243db81e303be00743d989a7003e04fc3e287cf0efa17eca0c401d8f5e08340f1801d03ba077c00a81f1054638846c98097004900a6258802883ab1a1c23f413f83c6077c4d3801f0f8a1e9c3e785fb05ea4e12084c1e303ba0504060cd331a3a0ae467240a7814e042410680d303a22034436887b0b1212cc8ad94ef0e8e1d24375872f0eba459409f827b10660a448e5827d0182030c0ea427b83ba077c198887729761f820eac7a5041a07740ea81df00be1a3436f86e7210209ec1488833041e0cc443b94730fc104263db80a78faa1e8c01180150fa215ac05386ab0d5e1d743bc874d021220ac409863d0ce612bc3274109830e456c9128898814f074410680d30216042439e80a7018a46d444c473d80e607740ef873c8f4708343ea82910fb2029e106830d03c607740ea81df102e1e8c4018589066220ac41387d70826029c40489a710391f6610687d5052207740ef8187236a212419888b10cee058c44c47d58f5646d43e947d1819e537a3e6c679222d039e073802a8b9b18f42e647cb8812074487947c9844a1404019805d0202427493b47c7876e258a1a5d26d06951f0e095814c8cd719a4330862c8a9312bc335415380a204bc22881528a8f171c28b846b0552004c0fb9026899f152426785468f831494a064017802e5582216c017085913ae00b84ea8f77005c8d147b9802e25923dac01725e11ec600b94a88f5b005ca944641802e19021cac0170729064600b81908f53005c85d479f802e50723cdc01722891e4e00b913a8f23005c98c45f5802e17d23c5c01724211dee00b92208eeb005c84a476d802e44e23b5c017212d1d8e00b900c8ec3005c807475b802e4012015c017005513e600b84f881c315ec3c58f7d01c11d66141826e829305246d8468f83ba077c8d745e58d1e1dac2f247518cce16d2374c1cb0dd11b0e26f86c28e7f0bbc9fb4731926224a2365c29128411a7e27a869e8d271814349434980820d220c7c5910d95021e0c780868df7005c138820d21891be633794028dd319cc8bd46c389ce5302360c2eb27151af60e593168d470ba49f246a1839e4fc234fc60f175d10c611584308d27139ca344689838e4d6231dc3ff276518de0e387588c3b149c72645f3a1fa4eba2f8c0df2059007e0f181df003d17360c38750803f0bec00f45bf8a7616b22b8c2890cc206dc18944f799ee0acc6e944f39b9a375c1598cee89d313d427185f30c55083610684e1a846077c0f0879f09ab4f8c788420d90b2201c3ee81c7041a21349af884e841b135417d885710b219bc106884f0c7a0b940f181df134e214c2fd87dd270a1dfc3bc864b0ad60574a6f8807017e500226ac1e303be0b7616e82db0cbe54c20bac1cd00ee05d2106c80710b2009c00a84d50fba053442781e303ba077c27082fb05fe213441782a30282339c67e820d1a3913860f181df003e213417482a3028234d226ac5dd10ad) (q (ReplayFast.packedGroup 6 0x15f41cd8751031619fc18981b302ae130c99684b91f91266e2d88091013a0d8c26a867f0626098c13481b721aa0df48ac8001263a163ca6a8bd50fdb266c3f68ed9075a323261ad4771e752eb65d68f8d19ae0ee47e644fb986a0edc27d4c359e9e0e847ac4ab5876e2ad2603cf891f1e11146ab4c0399fe0adc7184bff9b6e36e46c88dbb015236825fbcd211b6a0adc7534bd59d8a36f40c5896297a7010c792809697a30b0c77c4bc79d9a36d41618d208e471c8c9134b1f8b8e2c7a5dcc2df29021d8a048d5250122046a4c1d42918850b6e4c181df05b5055e24d8499089212f2048cbb90122055ca49839305c627bc8ac4bbb977632548838c8c97772eec76183c51dd52eee1df83b91d952dbe61082231bad024604885b095370064102409184da12a4048942c8e7751546ea46c39bae100479a42a59ea63d8c6538eb90e763762048c1570982055c2bf81e30cfe1b0c08d84830f52024415246c382ae0b440e9867f04d2046c3ce85db0afa2ee48c692b10d560ab499a87bf16de46bc36181a715352ee60ab82f928591e6ea40879a82af055ca164b81940a2e041de8ca0976f265c4e04bb58c0a4aba5d9c2c117630acc7934885910a2aba086c10d0d2d2ebe1dc8f369753171ca134ba58cf618b25d1c51f0e752e762be88269737016c29092f287670ecc7a54b999be6301a5c5ceb30772321a5c0ca051e712d3e5a78a3696ff0a9c84882a896df1d4442e819c96b319042e946eda4a20902205c76108f9055ea92811b0b621bb404a918d0afa08ec0ab808916b2102c8ac81051dc9102e0e991150cfe055c2cf80ed0ea24564241885d020a4ae40ce899b08151f6e25787da96b30bfc3764b4f944228e42098a0e967b28dc5b491b5166129265aa8b2d236a28b24ebca45170e46d459c4429804e10a24e9cb5913a51bb6376830093a754fc25584ad148d20ee1118e128fb719cc87b94528ddb1bb4a92811a8ddb1f6c1c7867b21ca16c42da86ed0fce15fc005875504da524c215883185ca06748d78a488fb716c489e867b0b6a163c172807313ae274c347883b107220c43ed884907ce50ba4ebc67b0b6215ac4e386ed13ae07748d7897093af19ec2da858f0116543c2c685b10afe162c91b49d387260c9404885b10afe15f433d85b513a6074c4eb936285970b2c3364b2780ca45e40364149827a0522592d0c1054d2c7e2e2813a957f02e41cc4ab9846208945f64005800a3f8a4e9c58d0122274c1be4ab58a0a3ef42ba4ab38f6e080a198c331134d2a7655184b313c929ee0dd80bd0ec510be21781a694ef1d8c01581c3026a0b8a043c02b254e021a21ec43d06f929860c89518942f43e450b8c6694bb0e846624a31896628c23f8d4930fe1294e4f2897729062a8a524caa314e22a0454c8a8b153a19cc2c48fd8893f19ec1c980170a1e18b21abc357093d1ebe3d791f6854b0a943c5419da88a06747b8836b1f15290601f8c5092f70124a5c461182d225ea1aac61106a9285e87c8c68940b4c4c7aa83b9195127be2c8901093af10a43c549d59b6a3b3415c8ea68817102c77249d38b1606a2390ce5f2076392a205ce291da23b6c97483cb081502a62aa80a907961c8497449d187361a5a4e7c98105ea2b1a107d023041d079e1b981e693773bd41b88ec49353283c51b947312bd265e4e189a30826265a4cdc7ed07720e846454999807e33924b2c39305bd205608889648e471c8c40a82bf1af1260e42d82de925324a417a8d9e925324a44c7497b883a11ea2efc5df097125c641988490dd2200a311c6750c45259608787b30eb5253e284850d1492386a4a4c5c30bd924f6175895a83431da40d045c98b86172423149119e6e3d4c1b98c228b831994488448b8916170249dc065105124c6866862d0c160822494c2eb130524462b4885a91ff1e7c19248f385fe091a2c5c58b10b105c600c817091e3432410448efa0be447a462c8ab04111d4632e8750916730cc4df48b1830e1a8a23bc47707ae070a456c5c320f5228e2db814d0dce228a3eec67d0fb922ae17c82469153276c4ec89ab0826266a453cb67165e2c3c2098b64842b08b410a8bfc9147008407548a1a1fe2fd244fc06d04011f463db87d080d30a2c1468069110122763718384913325e40a089e6912f169c08088f690a737744298d4e912712c43504891919e43d447c488f89664b32446c28105c5222e2c88271041a19ec3cf866c910b279c3878a8c910700041be48818f6e081a43ec2d90cd921ee15b82c31cf521e643c8b6885970b2c30884f890f326e4a398b1290033c3c15b8d5c8daf1b5c40090df1c21111e2238cd88a5f2004636435586aa14ba43bc673064121ce4dc89a108262652438c8d7125e22fc619892c90df251c4a2891108262472436d3c3222521ae1d1900a90d30fcc49d417382e63112433d08f178d21966568ca3075e32a2431c641294521860a385e38bc6361242fc447088a3e2242ec3a306b90d9e1b38d5b17b20da46b2436790ba0dd41b38bd490bb2f4c1b78d5090b7184c30784f890af226c42b48598f6a4b3a42bc3ff0e4d214e15b8f088ebf1d7c7c648518c4e18a4336484f97da38341ba8de282e300840b8484d82761bea425d1ad27cd109ea0784270019211e118882c88ef01bc23b48458af61a5a420c4db040d0c2e295830a82e7) (ReplayFast.packedGroup 6 0x25ec1eb84831d8a12b4176446d85ca00b400b807308da03f41be91db20fa01248d780652022546c04b40fd86820d3c1eb84831dea323c8e68c830a7603f44df8eb116f511b600b872706fa41f477a91af08da32fa393c02d19ba419c241931d257231143934cdd802e32fc77a49c5a42a100c55549b3802e43fa1f6d0db13660fb44e24cd1828205ea662c09700ca46ba65eccc5007e00ec6294be380ae174a52dca5b15552db64df8ae9970a520c5214aa58aba449a44dc89b197a24d254cc3ff07fa23da4a6caa515560fdc476481d903a339415f8d32906348144a647cf858636da3e2c17b039e521a3b9c439075b140494f437f9f060eb47dc431d99d63702052d2b72496165c2f840398ca61e32016c039005a029483e837f002e0c748338471246253fc60091af15550dfe18e802d007202944bd801720ce11c4918907d2a16098c8d790ff1cb237fc6648fa11d1e017c139837e8d4b1f3c440431d805a00e4052897b20fa18648338471246204367728edb1c523bd46de8ed106d64ba48128438818f1f1418e40a5814a000400b819d06fa031c34b94ff16a1031e052800106fa00b4a4980390856542c95e80c720ce11c4418941a818f00e4063802c814b1fb401680ed1dca323c76d80a51d8a323c01d8ef5137613fc8c2832c818f419c238923080af04bc3554039805a03b400b80570002542c086907d0ee646bc87f80011f9639646ff8cc91f423ed472884150a02017c05280390daa4a1c3528273018e3a3c1318c00904b144457485808ee700b4086907d002e11b68338483224e036426d84e50b0244a2086c057000200b408681dd008e0df4958878a821b005c016805700020434a85819d06fa46bc54f8a9922ce0fcc8e083cb92c63dfa086c02d00ae0004a858017033a0df4833912709ca0f2c2ae810c87972d4c5a88a9713622d2ca7f853b0ad61dca02bc02d29264cd400b805703ba011c95e911120fa1a5c26d851720ce074c3c587f32562529c772929d08da0c0449f405780ae00b44bd950b002e3b9477a8ed11db61f1487f846d079614ec5b640578fda00b4a499335002e419c02b81d30fe61c9e00b82c79dca46bc87f4057a63a0674a85837d16a233745a5402d99a2012404b8825095a00b4024809700ca015c00b8001095a02741b18073235e43fc7e58e511cb237fc6648fa1082a1b3c3689015203e07d42808be30a8a0b1c1388726918723241f988c299a302742568883005902de1ee83db23b606dc0df80b6987f19f43058c3e895b0274023907d095900b60168049012e019400b882519a1018e17991cc805b018c04e836306fa019c04b802d1dca3bdc7628ef51db6416c83a92568fef1fdc6954cfd85e20032675cd2f05863c02630d4c51181018e04e837d00c61fb404e8363002a005c0338097008a18a46618dbd1dea46bc8c782290a5a1e3463d81490ca518a67618dbb1a4e258c15e82b71c4e3adc7b38ea8829318a463040c182920302031c09d06fa1fb400b8ee51dea330c65f8063235d315e7728ef70e7f0efc64747278e7e1c9c7e582191cb12ba62728103224d2ac60208c5687f712c451c43e587f60f9455849039d92324c1dc8ee8875b0eb4666472792062ba4393473f8c061cfc67540bb9b2e02ec1dc8e268c874ae42414399a9aa0e6c1cc864310a1193632691da99f333ac56144ada966025a255c4ad095628e2520c03b1481315e01c803d18ad33ae5428f7912f91e2e3c5848299cf323c77b8ef51da23b948d792a11b79338e20f849299bb0fcc7724cd1a35e33724f4c9e913e529d66688a7499bb180c772473f8d721cfc4738a6d852a29b266bccd705260a5c4854cd792a60a4457f48e194960fd44704cd393e62b1c3878a9299a3334414982971211334657e829112a1240e149829707e6240a53aca751585180e9d08cd10c0527a64f489e12792255a668c4092741331e3c883e0998b322401b8d2099872aac20488ec99830a4414b8aec997f47349968c830a7632f61fa8b6c996b290c1f98a3a996345242fa4ca3948614ec52242a59ec63d0428f82a49917019491880dd0f0d216e42d879a871313b41c44c83926a320629d893698ff4c7429685f2885f10d42174c7b9bb23cdc75c945f12c531d66978dc1056e3ab2634c501044a4ef2630c62707be1ed2628c39b188b137488846138c1e184c3c9921a987f0bec9a947e389c21f8a346c3730d190d962708364885b138421644eb89c213aa2c5c58d0b151f261bb87c88f7748b43dd47b989ba1ee23bdc4e10ef51dae270876a986f173c1544bfb839641324f7c04123f507ce049808d012a005401541d983b207ca4cdc035256919461fc90ea871719d48f843578cea440a1a9c38b23550c96337865082af087c97a40638d2a4c7200bc09117a616c42bf857d0122135404e801502ae018c33d80170f3e1d442da84e70b1e27bca6a858b064a48dc1ce876f12f60004852928d0fda272c0dd849b097a0d5c5fd8dbf1c563bec109889880c716c495e8062863b3b4473a8ee51db602a471440638b6215f404880150afe055c180885b061e0d4c33f809d22b21ea42c785910b1a27bc18e94a70092025c03185c7235e4cb496247c5991e3b941d38eda86a71aac09587c482af16c4048809d09aa266c024809706a6019483e815695d30a4457441578122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x365a09ac01704ce025e00b800528c2019c04e804325b2024404b410d821a001400b92fd013a0444a3087bf0302019c048804325b202fca479223235e025ca7f8ac3155627c454f867707f2066c8f58dc8821b001404e801728c2019c048804325b202fc0ce810d235e2a844bb9215153a1a844f2410d84ce005a04bcee51dea3b448d7836b2429022e461840921c5001600b8005012e1f3c048810f0cfa30fc24b8267011600040868135246e12f426e84df0a2a4b3c9cb862b2a36182438f937f27d643fc261931a826b0244199813526fe103c2f382a90122331c246413581224b3ca8d87d726fe2282086c88301171f3c002941b002e099c04b810f011625ec065810d246e145409a410d8c320ccc09a85e7058e331c1cc810c858f1754347883310921f64401413581224b3ca8d82c681171f3c002941b002e044433e82670116125c04b810f06c6010c1be80cb04da04d48c7862709d2216401541358196024409a84390eda1a3c424880310861e8441c4439886a1864099845f08721b641cc848907aa214221cc629087246bc44c4135a59e18ac09a947b10a9125e08781110fbd103632084968317168477e4097800a005c0218065012e044434c82611915001600b804300e6240c4bd87cf012204440878005081a0c4c32f866107c2032c13682670f361f7c0c590ff0e4e27a42b381412712349a206c301000a240c00b87cf021e0444045809112f6010c83e87df081a25c4065907d01221db453b81310cd20f848d7848da1fe1fd2206c0cb20fa024440e876d14ee1d8c33481c323320f8455f826d1431001600b87cf021e0444045804303be032c3b68131000a0c4c130865f1772322a002c9030f9e005c41289b3008625ec0ef80cb0222043c045876d0266203418082e503be024416b840d20fa4664a7f84c3000a1232412c091104926ce3e7801703be022c3b6810f0222240c09887b320fa201a2e0c6690b81267626d90ce9207220c481497189ea138c2f681e303be4fe4207c40f12e1240e3e780170116044408787df04ce20743b688598262201a40ec4e303c613d42f680c0902f254c1fa8b8c8fef100469047cf97a6005a3c5c9fd0526290a39ac3b71dc91c9e7138cf88d73512c4bc46a585561b5a301c56712ad174617a89768af72d4454b829315c1159e4ba91b5130113566768dfd0576372a256c2af0dad120e69187cf1dad10363b19199097104d62318133081904c609a8131038511b61618dbc881b463c0ee802a87970b9c4ce43c985e20ba454343c39a3e3afc15d8ea483c30c3c40b4063903a3ae2016c02d19120784763402d805a0f041e18c94805b3bf41e28c9080471fdc6de401780c601241e480170042008c3c5401780c60f24016906720fa005c2b343c9805a005c031907d09aa012404b80650177135c2b3401780c600b400b953a80c702ec24180d9095200b462880630176419c016840d090502ee04e8883017508a66f0954918d5018e016855b0c8602741b184d5257a02ec0008063005a005c11492a70792439c8ed8aa526d20f2c7c18f6f1bc232cc721954d08290f2e95383c90ab60f2c7018c6b1bda366427f803b07864b447009029264e1e3438a8cf1065d0f2e95383c9069210043679029079611b41e1844318b111b672d92d11f450f2e95383c90ab64c9c3c68d0325a2358c1618fa6845302ec95e8063005a005c1148aa526d21cd2114c00109aa476c95341c1879637fa07ec22112c502ee7728063805a005c236806320fa012405d80fd04520702206c0d90acd070604b806503822a6207ec06320fa00b400b840d045202ec031897b20fa00b400b84d501fa54ec8ed8566881b311405d8063009241f4236802d002e025c03281c12a76400c55540bb8176018c83e802d002e08a683392592a7609ba05dc063009225ec83e802d002e025c032953b19cd018e622806308da005c2bd82290002476c54c80bb28da08bc23440bba57a157489380ba8453018c236801717162eec48192bd081a08a454c440d98c60ee46da42ed8d7225f207ec60305e208bc11088c301fe31ba031c063000211b400b837d033a02748ef92b101da4384254878b0cc20fb4023840d05e231ea031c5d1095202742e8846d005a0d8c1be806707aa0f5c24184ad00c619f484386a517a9018e1be802d0ba20f5c241801700e60bb403180fd06f917464d9846d2836005c2e883ed23a60bd475c45d1936611b4a0d872706f9159e1378567225115ee016857b09aa0e6c95384dd222209ba236c46d002e174404e93352926074c3f983fd07f2295a38bd55d08cd174601680170ba24cd4a49906703a6120c3f992b921fe139426e9127222246ba2e8c46d002e12b42e88883191e0ee476245d19532012466244399a42339469785d106e21c5c80f843919f511b6236809d29264cd40e987f3002e20c2236c02d10b211b433e81d3090603645bd4c83a93e170a5bdd493266a1fcc5bd911120fa0e7426d9293294d2166256846d05f626cc3269231002e46bc661455f8abe165c42c446d88da31160168483188a444426e92b8988b00b4a49933503a61fcc24180d916f511b600b846d000226cc8ed8cc3198224d4149890096f715ec953826e9367005c44d446d805a005c23689b305da0df477a8c8f1da241f46de92a12a763bda176c363005a) (ReplayFast.packedGroup 6 0x20361b88b5c88cb05ec002823d05f225c4232880d0dad11964b8843502f6001417c8363047a082c1c4951708ca210c4d9446582f60014105823d05f20e24803809306c60d04172880b061e20948e685b7069e19dc1eb885716da11944cb47c18f8237fa4b8c17b000a0be411e809f12e128166ad82b71e1911b62368d2a8f63038c3d883dc93d3005494187b0812b025400249e384760012000c001239e467c08249b786b649424d9cbc7200e27520bdc37302f5244666b8a7d158a0a5447d483391ce23a420988fa86b743f441940e5a8160394074835a906720cca2884db275923d608080ff1785122645b88fb119e23d40e78141091219cc8e146e9972e1ba21c5c38b1221108e70889631f1d02de92c80b6837b108c0de49a980d603aa4cad41708cd25fe63c925892f704144034973972e0b444a04425884a27ca143d25f0fae0a1c592497187120aa436b417b84da046c0bd448f891e2a8a3dfc9f513c612bca4246638c060b9407381cf099a1d2c3a487810ef2198c37c951113e905ee13483870f7e15ac4b8817b05f620244bb8aa31502279454e9433151505ee172817b10e125c617c82ff043b21e45a7821d18662cf2331c663158e48a454949419b1a0302488c8e312aa46d4491452b92de51cc50f438b90f651cc4698c33122d05ee0e880e714a613343a5874d07161ad4357807723ce05ec0d783ef243d0e2e4da89770a560e2c4db476b90f226a487a9483136d184e30988b688471dac21186fa920735cc42c881e8df71bec14446638cc62b1a46dc231044a2fba3dfc7bf07fa3fea461c833263911962d38465162e1adc51f46ed85f21bb2450d31d0705220e5368a8490f722ec46588bd0826233242ccee7199603e461d4857942e1004a7d4855846208945f3441788ce105c22e414989e2052221bceef1dda10dc762484d806a00fc5e647df8fbe4942424cdb51d9208ac604483190620ff452b48479d8a210e2008dbc90730b4492f4149871215740a48038906b447c8229250870349441c04833a1fa51443b593f5051120b60279170904b215c44d481d98c61004644481783ee09021dac3b522123b9a1dad13519120ed464641bd851206f40df884c901b176c15584628e5b0a2c3b582890cd2199c37d812d0e5920269f48dbb1dd208ac60548038df60a323facdbf12c63b1a3f7cdbf1df608ac6074149829241c23efd45921551f3e259895481cf19dc33986791741038e07180e68f8310047bf47bf9e5a3ffc5a8479b87e6236a165c2cb08f902f605e8760874f3dec1d38cb88f23148494343f7925e2d9c1fb8b5a8e77006c94b47178cbe0b2a083c0c5020d15d6154949f0fad0b2e332866905950cb619685748937190424d443b9e6a10ec7a84627825a1f520f3c375108d055e0f38091002a2e740ab461391f6520c46741e783ce09140488015267606d41e4861305c1111e2238c5a83cf24440f3862704da079a313c24504d2189a374c8cf11f61ba44744157848a055a35cc7ef10110cb683a832c8c4f089c2cf8627186a1cec280871725164002313c0910b3e189c35c88ec8ee306fc53d46b98ee21ae407d8c1f26922fe235ccbc1194200d435c8c728ee3309407d8caa8e2f1b54368871b203e150c2908e351c6e1dc463946b98a4232ac4168ca08c4f297c7ab8f351c6e4d24652457ba8961ae417989c0894719dc96d43cb83a2072c45a43c987960f22244c4b3094508764af8879236a26820abd21b255e08740ab8765263a30a4244910114a508760ab83830eca4c720abd21b255e055c10e857a82af167c75c8f630c4e308c7b28e391e6e13f41ba815704c239f22bdc3c905c206d499d447588c611d42bd44338e2e10ca393c7d3019d08562c88cb083cf085475c8c231c72016c0f34215842a2e62116ca8d13ce46d455741e79e6e3d947a984ef0202079a10dd48f1e6d085610a821a844308841168bea8d1f3f3466483c71f911a2e1e38ca48ae715cc80044fb89f63cf47998f348c8b3cdc4b18dd88c57406c49f448d8a2212322b2c5650c89125e24b8f04871b2a64661421b9d72303410d8e28858b3ae41c68d2a8467422c1628eb6843b08741198bfc8c530ffc4754373a9e20dcc621837118590dce1bb83731f15087610e821b188508ce119821b1cc9189e6118f631e6e0dd4a368c231c723d8c6538f37043e4d222f3c0fb11d517465f6836f1bdd15ee231846708e616a22b3c019032601b2295c9b50a7626da1e4c3c912fe0bac4b943c985ea0f22274c2b1057e3c9a24bcf5b0572375a246c455066d117e23c911e85cf117c17382f11329122624482f105e626da23cd0450dc611e423d852b266512262e88aa088bf25dc1748a8087970bc417983ca88732e045028f3487b71e441ed4189831221ec41a440f9e360adc70143998d16336c65d8f93077e32da1b5c81707e610244a042c782b62c82114d4fb1bc504d66708c9f18e104760c88abe821b052c0a38960812f0ee452e4017a73208a2002c017000a027402187c1000a0474a478097002e001404e8111021a0474a3087bf0122010c96c8c3f299604d49118bf527f20fe44e24135987e532c048922327f248545fa411d821a04d400b82c705ca099c08e42c7800a506c04e411d802e001404e946100ce0674048804325b209b413090d30af6294c9b4811d076e)) (q (ReplayFast.packedGroup 6 0xb547e740c784d2070401c820b06c6031c1a141c18072082c136826304d20d8c06381c103fe108c1b182bf18da378c6d58509227d07fe0638363017a09a401c820b0c8907060638039041609a41b181c0818f021c13681ff09e247342ee80c683ff021c05e803904160d8c136826903fe3f3c1c482d58e460afc15a92d31b9907fe913843b0872113404f40c799b20ee47c740bd810e498c04380012a7600e4136826304d20d8c05e809f097a07fc8ec80c7258a0dac87e831e83ff021c05e8039013e0c4418782f904c609a411d8287070a1bb487e843c817b021c188830f00720be4000953b0a2209b41318269002a0cd41c4855d03fe16049ab855907be185c16a91d902f602f41ca844909863f2216ac33505aa01c423983db0842118221ec4bd06d62fd2198cb0b236a2caa16ac335072a18442b383da810f09a401c808706620b5220fc6df17c50b5601c808704d2456416a92c90bb6018a198c2470dbe0b563a8933b0cfe45640da859112ca2382043c087007215fc105826d04d20d8c16a8093067e456425e89d325920ed43fa42d58072021c2bf8269112d021e21a80390afa15fc105826906c6005433f91590a6a4b2416a823b010e4e448ec8846810f00e433f906322b21644187801504d215fc2be82d50126228c04692c90b1a14d417c8751072637ac04383310b8a206c452433188c2107c4524087887a021a16ac67f20c61f7c120422199b2326c15c8c6c80d708845b74039800a122403582690f5e0b54136856b002a0e242ae8127070e143c39b88210072124c198448980d609a43d782d504da15ac1c68603091208b43b082328913224447d42d584d209b42b58005070a45642c8931d05a910b68db880d170d0b5661586e8810f12e42ef9281010d080e41d8c4883c312cc258893880d701ac47f8511000a09b4134856b002a15749ab85810ab20b5442881e105f6054c37380510eae10b4101881b172e0cc6261845d0911078647f851100d616041c4800504d219f40f042d591fe14440358581000a0b5493181fe85ab0e24134831124c6078616a8725018101ae035867b11fe00542da858b04d20014288857d0ea2222c33d85b50b1a0cfc0078205172e4b5c2c7826d097a4cb44e9890280df236425788e480d70c042be88ff0a2201ac19f800f066101ae33f8613060215f447f8511000a00548ac87a90b1e1634a2b83851bd6006400d806f00d60e6c67181e08c2712f447f875706020014172826d04d2115436b82d1172e30ac30948ff800a0e1a470c247047e023441448a7a0fa0002324c66f0c9122962618ef290b312bc25889f4901b46dc2588a6a8fbf45641c285910fbd177e25c85df16b1117642c880d08b90cc68ac92370b220cc46f54897a46e45642c886ec912b15fc2be88fe874f19d43388a6a812f025c1d3447b8f3e18ca05ec0bd08f500e622a8038902320446b8483d842e20f2003c219000d20c6902883090d33c944f447b989c21ee2407c1e3101d215e00a80911129210e00a80911149021e27a808686970c641a5483d8b462e6a24fc49f0b6120be0ef883c83cf00d40f3436b905e1e6c6c4836a907f20fc122482fa6121024434438187020902415c3cb099902f60dd81bf01791e6e47084090f362382406c10101fe2f223e2c92927460a549d346c384760e1a1e5c1cf0795183e273860f293510ee361843b1eb51d864e782f50c7627ca3a0c37d070e019c859466389621d02165c40b0ec20b2a1a9c131054d0cc61a991ab10560cc22bac0f91a5507fe18880010a2216041ef875703fe53dc1c482d50aba09a4a9380510ad605342ba82f905b200145cb838d0cc608b22bac6170c220d3c41284c30ae90b5615482d507bd1e361618be08ed73ff4772442d8b0215741c487b9288210b2392c1a31282350c44b8bf4888b34ac77c84451de51bee6a18bf506ee068a355c72525d117d65e78d2f06de348a2bacfd31e320ae4700445d981e03ec64843f79f5e311a1f9c1f90be90fc615c8eac87b717d4104417b802a0e2492483db10490006000800502f5023e009929109ce4a5a000c1490002067417c82ff02f60fdc1f8823d07e611741368311095215d45a784a917ea474c1f68c33011d117617c82ff02f60fdc1f980730ad60b9409e826d0952027c02b80e708ba12743b587c507d90fde0bd823d07e6000425a82f90b520a9c352819d05f203045fa8d430b4e229a1f8c17b047a08ec1f98001233e098c9a8828900c246cc25a82f90b520a9c0ce8d4317ea03042d383f107ee2c3c2098b2e855f0e2415746a58dce46ca2d4c01317b9149617f800489e30ff41ff895288ef038c1f044659d9210046e043f380020df21e6c30f0b6d023e5ad83f316cd0006047852502f6119404a91cf0b3620bc0338005260a082c04a914f0aae199c03384f10f1a4b3c00084ad06860f343f684210ed911d604981f306bb095437d408f829205ec0028465011e0254033930508ea0bf404a80670aba13c41ae835f0be2156c53088432926272c02b86a48597197c165447588ca05ec002808f012a019c2ae84f106ba0d7c2f8855b14c2203423a80570d56117409485a903a611da406c9d3097a3f9c7f18f89101a3f22421c0cb0ec252aa256c9bb1dc911960bd800505fe498c0bd8005047a019c23280990026011417c83890959) (ReplayFast.packedGroup 6 0x85e5b882190462085c732421998862dc410c8bfc8e7708dc39d902687531dbc7dd83a91fa10d361a69161271d1f1e1b882250f8d29b628283ab24d61c4a003c72b202a001a220c4411b090da61b4950290c7169c4314a6580a24bb2531d48f1851297e17a8b8694bb33dc67285a319e9296e53c8dd88e4f01343934197832e29922efc5df1bed295e28385011dfd292e6e18db9074a2ffa524c22d0cfe024481c932c948323c4006814b12ad186e30d8d8489ff13fc8c1499b85fe17b2071c0e307b91c2e2e3870a90bf48cc009846a8f1302444be47338b6223da346c2370dc50b1e0ae82c68b7f301c42f84431fcd16b649a8c8111d90f96a2188d6865713fc19541b18122249a0cbc3e514b5065633a85be823f00145e7405984720012017c0a30a0a1a3418b854f032e06540178789065a1ccc4cd86710e2a03bc395932b0b0e16b43bb81b1023e0164a9e4a1f9f7e0e947e5476f876e1dba18fc013063d183627a860c814b025405242fd85fa00123efc3270fbd1ba62bf86e88ddb1bb412347b180861ec2196c50506591836273860c868f12cc8ad82cd0e1e1d242b582490eba0d1c1374833906623e250cc4b72375177e1fe85de87cf0ff41f38a4a8b031ba42c04a17942e26c40488b510ad62d545168b2d0ce2071c0a084b30f79285e5248ffd22da1cc24f4c0dd0ef527168f0880e93774bf400045e98bd2049a4d9c8bf081226d24d3c2c31f2d239e0db9206915f24ac5718291153d15a684393870ad1218e08d892a8d3b0124457436f812a00e21a6c37702490c8e8b4905c810709c441a405d8456017401980832002540494a836f039a1b3c33a92670699049628085a1077e40cc09241f584160012040c21f0a42016c01992e50d9e40540fa86d1203e1b5434e850106ea4b7c0409541042219d419143fb895e0fea3c9c79305fe205e96491588f271e4c8c684ac8f270dcc2bf948f2246123419d801306da09041c987510122005429688350f26205c15385d28c1b183443148838ce612fa0f3c88311cd00d601a81e6932f26dc6144983a152055a34fc69f05590cf622d833c84b3496c12c497180ca21424b2c0dd1005253e15b8c84928334ac2218ef292633a9c69082bb1d991c2e22a870a9207309c15c8c1691ff02f4123477384261dca478c141287d238613882048bcf0ddc2f348db856a3c5a3b8c0910071170621a809e85c31dc42e082e0915f019c45743ad875a49d2457c37b01311e9e130828c86df1404115906f06de1e9a452c5010f4e4eda451c50104560dbc02e808283cf0dd42d184fd03ce134c1964897847a00122a0d38f024a1b442698540912b13f42a1876720b92246071911a90fb51fc9bd421180b6084404145738a0e15ca1bfcd8706fe35641d78d5290ab34ec1d58d3690a308fc0024849841600143d7473b89be136c39d9290907706bc877482980ee1f4204ec09d181920460448004901b450c3fd4803800a046218ac1cf062a05e23fdc00502351fd60028372868b100c1a247f3808a012c08d40b39c8602cc72547e980764b8c8af47df956229023e8c2f123cd1f0604a809110610c6629183188f1b3e147ba83af1f011dbe1e087e88ec3074c392c09522550d0e39289e3235e12b41a1472588c22bcc1a140838066020a030c06101d510ae7568c05045636c20ddc6e3113e06ec21543eb9e3e3b2a1c0d19f0b3621f2090c65f024102f605e811a81eb19b416c8828817b0fac04f80f523c204bc095812904ce0c440e987f30e9e0be421a820b0122090439287d120da02f422b838106e620c43e047578cb24d9239bc09107fa26d20c5c5a703150fae8a3917905f25264a84820b0122074c3a794c30fe61bb426d8385067620c41b683ea8e4b074c17c874f29850fae1f587c08dd3144400046558cce098488946498b460a72317cd430b46156230bc5a7115d184e15d8e70863309cc02f936c83b30c64139805f03b1184628184fd1e01177e1f38b8889bb137466345db87460d7a2decf311bc1159e1ed8848887310e44e245638a7218822acc62f1e5e386c15b8d8e8a6b253c7cc450983be01c4015433d8a2a0cf205cc0b9073513ce51a83fd145913ae1e081b8899b36a46cc82731b75124e2de92530e2912263fd84f288e70004137420391b6080a230ca631572260a226cc1b17e60ae462744499fe60ae4795443d9832313221dce131fe20ae4794443987f2485208ac1150c6a227a211d27d2251108628a9246883b2a44537829511d1104617c82a6881719cc26643db90aa4fba1bfc3c1075635aa1b5c4111b6a1404764431f8042107420542e383ee467a152cbcf0f1a30520bdcc53192e0aec642416b8caa192205ec5630929024e33489a705c605ac6f54087981203ec644403984d200e4049831f23ae021c9c39395024e14441368363203605ec40882a4812700e4043826304d202f4287836b00020e242ae9357048e024c1be837f09d617cc40181bf139611bc3b7437f84d200e4043836b0002157411f847111e10dae04380150afa0c7c41341ff8ff607fc677431f80720bfc04340bd810e02f4000812685ab19ac903867d036e0a3449840bd810e005444a4097812e0dfa043c0bd010e498a0ffc2b31b9907067e780c7857e37fa05ec269007202f406391d7010e14440bd80bd1ea6021c1c480bd04d2))) (q (q (ReplayFast.packedGroup 6 0x1e3244dcbad02a120ee14b84090cee01dc17b883b16851fae2b0866c87cf0f9c65a420f9da23bdc7148ef51dca083c93d47b79f9639647478fcd19921fac77247758f6e0812106c271041a1dd2442c23f1276091a436ceaf1b860adc698484b909626646da484b808200f469048319a4234941d58d30901f203c5dc40e1a1fa03823edc28104b116fe08794e8822f046c08b80df0f81110660385bf088235fa3ddcccd0b46333a255c4ab14622d7a3cac2450f2323bc4db478b84b643f233ac2a30ce90e561ca833e8f070f1c0a8477f86c64a123abc80d00711ab601d8505251d191611190008b1701e42c586ad02ed02ce32280b28c6b18d40f64753943e3f520bec079039a1d2c3a686b50d5e05f40d7858a8e632bac50080dd120a262c31d8af68e230e1498e82168cb3196431145838b06357a34cd387051904de09b8150821b043451e4121878a054206ec0dd001a048457a8af7296252f2090c0dd03a61a6456680dd140203740068141038e2bdc56b8a1915d503760e980dd24122592081c671240503763a7820d0bde03740e98095000a022481b835320ce1db40819177026653843bd812121c2278c81046bd828a2e4a081c09104c6040c2c0886c8d7701f41788cd08d6f141c88e90008d0b41cc92b4675830e0c12322c64507720f1472f464598fa0edc63b44a391b229142518a3a88331aec20c8d688c0b00e497e44438ade18f43ed4441888611022fac2b1057a34da2d6c2bf1b0901762fa8ce51a4634bc5e78a5700b9162e0e691568af720c404887308aa7071c9ee437981be200a1aec9690a72100c3ab4021802200841bc434580220d72149c5010f2105461a28293206e05440489209176e154c2bd8b85170e1adc58e457ba412154c5db857b18662ce22bdd20918662c6c8db94328aa728445228a230826291a0a8c55305260d1481b857b05fe1814322858b02a2275ca3985ac8c8b24e459d8b87163a547452346058b3e162a2bdc2932aa615ea2a9c293068a40dc5db82ff0aa615ea2c5c345052640dc2c58b1b163a16b66198a108b174234149955315d1054633c82931136473420485a7233e243c0f781508af70d1414990370b5a0d1414990370af619f45db908d0b16226c8e6919f03de212c574457b868a0a4c81b857b0b5b243c58c8b05163a17dc508457b8af60d141499037176e082c846858b11363ff479690fd23b6096c8eb86448b170d143a989d68af718142bd89bf1386268c2fb89608af70a4c18981b7068a40dc2c58a11148e0ba40ad92cb0af628f22c5c2930c0a0d1481b858b16322c142fb8b1c8b170c4c0db8345052615ec04f8141097a274c1748d4c80ab0cd402a457b86ca049a1aec02106b90fcea288c2886f30fcc3dd4345800a16b42c583790c320a4c3a7834521fa20942bd822d184208c47ab4345800a0a4c3a785ad0b1609241a2838d1109188646c878312c116b600282930e9e0de430c868505ca162c388877f126a16b446086bd0bba18f433a887d0c4216949f0477f8d0a0b9414b858b16d91c4659b829712351af649c829717091a161728293000a1a143a788ec8d0b2a342c58aab08fe1d243ae874b0d6a25e40e789e71132061ca048cd08c97098c0b0458b8cfe4394149437985260de4556858b126e0a5caa98b8286f30de42c5c0050e9e0a4a1bcc29306f22abc4e388ed1556279c2fb8a8c86f30de43028297170a26fc5218b37039a12cc4df8141237646542c58b188c0b24e446088d9123650e40a084b323764654487858b85421bda1bcc9c705250d1612d87ae85270de41a28293012224e45788291155d0de6149859f10ae19fc2c58379052516d68da89a28aa7167c42b85b4868b0d14149859f10ae19fc2a9858b85fe1814319455385260d141bcc67f0aa506860a084b311be2fec07f81a0868b0a4c0488379068a23b446c82f129050d161bc82930122192c1a28a490072285c20280790d790d1632584b306f252f41a281410ce60a4c2cf885701220bc41489213296a2b8457580390b1616ca1bcc37912f1192e4fe829113cd16d617f8bb48aa704142da4379852602444c4829111810d161498091126e2ab41488aee85270a4c1a2893519822aac5c28a43039212cc4598b83240e0bfc4df81b502822cdc8ca943305421a1458c4345868a2bc41a28293120227f42fb8ad4868b0a4c14a88d9123624e433881870c7a072c8da84b30b4a1e540a088c085270a4c523834524120a4c52189fd12c229141d385870bba0bd43c58073012a28b429c86210f0a1dfc3888779144618f420991330c96284451f85a505f20de42a9478b8236482452282671446104c4558a108d6751cc50843458f160a4e1a28a790d6627041498c3309662ab42608a8328662a32149c2f105262ba24e0cc3309662bbc2608acb28662b52359caf1170a0a4c5574345868a270c90489c10bba270c3ec89a2868b48240e38345170e2e0c0a08671085a13243a4875d21862ce21a2c34518662e121a2d2091866297c0a086b7163a0be4a3a865f1676061c54383450d662d5405f9142950f05640ae82df28fa2df253dd20913791e2e3c589e694f326fc4c4829312f126f604f810d16ee5272086c141021a26f253bc0390b6129be10588af800a11823b7c5b11049128610588af052e128210bc20b000a085a10cc41314cd) (ReplayFast.packedGroup 6 0x9ac1328dd9048e3ae43e488c31e8103ee7a980fb017e18a403990fb1d72046c43182310bce06c4123948f175d087e7a983770a42016c10f81ef00e63ae412281010b4e10c436e8dd91cfa097412f811b0e6518d6290821f0db61d9c92b45f98bf218e42eb866f0d9a4d02314c62100710f961f28f648c470efc3c646218c420254123901d012a1e5a310c80d012a3d8c1c387291ea6168404a8c230012024475c823102a20eec7b090cb2a66352a089c76d02250fd6058803907e9176631085d901f2326415c8c648c43240c5f2460f862619843d3420d841a0a32305c3ff16e9181e50f8d8a8bd30544162403f80822132018c03f007a00c22e3c1c7039221ea03cc9d916ca01e44a8458389be491a2aac3bf19a9062e0c58efa89f73ba43a9815089970b443f244c5943e3fba251c409170912865ef8c4f1c363fcc7818ea31cde00cc02d82730525127e1688261136d11be92384db2495102e1fc8628824b4e3c8b0812487eb13ec0a840b7a3b602da1f9d48f009225c404c43e5877e05421bcc55506310d36115834c86af12f46bf434fa3ea0542190c4b102a109f6062815084871a44970418f93a2054208ac40327bd01ae105800500d61f7417d86f710be4cba035c21700d6082c537878b03d901ae08a82fb00d6082c002889d042d045608a820b000a4cba08ac20b20fa01ac0028217022a063c3ee90d8831f41f400285470dee436208ad07d000a2282035c18f0b62090c10b806b05f619f4105800503a6045459388810caa0802121c2430416001413e424380d60bec1058217048640bc37388408487082c0c7806b042e001412182fb28a241f46148321136a029e51a8b2f161e029c5b343218416001461e829727120f940a088be84870bec133863480d7082c002867d21c20c4c7fe81b700d641f412d820b000a085c1f986990941063e0c782430416001433e832121c23ff4134806a8643082c000907d25fa1fec13ecffd27d1063e105857f0afa45642c88217220a0bec0c742438416001489e803883e306748c6836c832b00545da418f8c162e9404880150ea2127c44585c70c1d06364c1824282fb45cc364414f812229da085c58f0122053a04ec15104fa18640c689e70216024446c896100ee0274251858f029f00e42d9409d82a2042c04888d912c206344f380770139042e13e818d13ce290c0858a3f0c42290c0a7827d021628fc2fd8619031a279c65186230f0a1a1c4b0817d012a4dec70a83e682fb09f430c818d13ce328c4b0815102fa28b20c6c18f148e0244521810b147e09f44b0814f0bf6073c49b818d145a51e41f3418f829e05440c78a1105f23ae20c7c8d9031e290c4b08a770329063e13e8961039a042c51f814f0bf610240c68a46829f09f417a89608217053c516827d021623640488a430c0e24dc4b0417d80fa246a085c14f04fa05f430382e503e2284451681510cee0744202920d267625843a681b700f20bdc357810b13ce034c0c789fc82fb053c516827d02a219dc202920d02fa25820f8c14f12c20656516827d05de056c13e867722aa24dc46c80911485053e13e8677032a2364190867f03e225848318a3b07ea52843a386eb0d66054417c9037264a053c4fe41f18642065446c827d0c3205444f3896100ee128c1a78e23213627f40df81f120fe28420f8c2f70bfa1d0c0ad81f124790c864b08a43032a236413e83211076279a190c27d032a2364204937b0e8e1bac359815105f240dc992919313f906560ca80910ec20f9a0cac27d0122290c4b0861902a20c849bd874b0f020d5c1bc89e70cb206521bcc96104fa51d4359435792c209f40a883210122290c04a86190cc225b45238a3b06ae279ca3982f50bba284417c88ab20be534c75f432192c209f43bb868726f509f64b084c511b2102c13e8a4505fe074c190837907cd0c8613e8a430816291417d8a1102b60b9417f89e7039e131446c867902a24f7c9b783210e96051c37f8a3d08de28fc90580c903de087c4fe858313fd11be2058a4505f628440a8846f14460a9c1518eaa898b102c13e8a430cf22914204893a8817291433e840b1422258413e8a4310260544a0d88d90812291c51184c505d20a8c51e8ea50bd249f423d440b948a09f45218965148a250413e8a4312c2073c9ef874d0d5e1d2c35a840b13ce01dc1f781af0fa1102e13e8a43148a0544904903711b227f423f85870e8e1bac3a281ef187d09f613e916d147509f6354809111b229140a883f50d9601cc4b489e72676102c12281b70e8e07bc375827d13fa132c8d349698122236403b89608d97024446c83f503a2054483b86af0e9a102e04888d903a2102a354c09111b2291417d82ff12c228444f3807722b2024446c81d102a216442c789fd14761b2c1fa86a920ed102e2058a468cb3291417b859f194619624b2c4091283506c46c493b85ca0bec17f89611422279c03b936e926f05440e7835c8c0f290c516815112c2073c17b82ef12d2279c5088587206e27f21d3c8cf13e6255c4f889ed13ea0e9c2ee81cd0c0d246e0028c10920b019410b48ef8eb2041234bc69702a112ae2558ef2906f18b441b860b156518264a08ec48bb7199430485da90b71ee442d447da8ce11f40df951e91bf4b242d948b380662932037c1e100dd16b615e85ac8f1b054475c43a98752)) (q (ReplayFast.packedGroup 6 0x804770835b0d3a17c418281048387070c34e837b207e138c021833908de019c294828f863e1db2100c067008602bc1cf80cf0a520c7a0e1c261000a070c04a81110196488c81f84e3102a03ec0f3c1e50dad070e00295070142070c1058f471d123e6c11d854f1dca0c6472a41c3aa0e0284280800504161684004823b209e545c1b181c3276e22943678e4f1d9e001c74341c39a26358468083771a4906fe201891280970f2402881bf0096011457984bd095506fe025804f008a014421a8af308c2211a0c9c3b5068504f616b87e0809708040f382fb07da08043f980390096079c09e80510022064c16c839883270804027804b07da1fcc1878039027a09bc0f38051002600441c08667208e06fc0e1848b0326124409b41bf837e22320e1c28f05ae070a1c0c3ed04021fcc01c804b009e079c188813d04de095c02880110702063a09ec201009e0144025801107f20004239915d027a44a418887ea827b013c10081e7008a0b6412080510096013c10083f903ce04f43f9861505b211cc124800114ea496409b8911042e12742ee841d20120e9a1fcc3ed009e012c0088091007209bc8ae83f9243609bc336856122510fe6188820087db080417281e7008a01441f682f906e6294a1f6c04f008a1182100c04f008a0144025820107924cbc08d83df06e6123a1efc07f22da1ae21e4c04500a20e1a131cb67125e0a5457341e78096014402783c904c601140f382410fe60f7c615838a87bf30c4361837310e10f2613182ff03cd098e0f38201809e011412341e7809e0114028804b0026003c09e83df265e079c1378249054e080404f82630cfa506c18981b5071a180c1e483f9119e0fb42ec845313950fe612483f902b6520c54a80f111f50fe6544870f14fd0f2630182e9151229fc38789e084c70f24131908b023620ca131c3c90c06334c212947329062a22100c15704021d642d941e7801e0f7c09e8051008a013c99781e7079200220f3d41b23f2098c01c81b70f0e055c144807f1222079c176815b05d221da1efc04500a20e1c1ef43ed93da220c4fa43df860201ac3f982e5008a014409e8373150223ac54589e512ee056c078439989ae1a5a1aec58f1ee50d3e332862705bd0c8627484968317185c0c54305a59e164c2cb87b521790c0e5588c67006e33a212fc5910b1a163c54d94d484bb1f545fa423587320542116d0870cd906ee21a81a9088906962fc84d8833717741a74025804a099c01291310ff5065e048880301be065a0c0c14102b617f415194470aa5045631e86c52185039e1ef8580804b024408a80e705ca06040cd81cb004a0504a4193b5096210b40a8835d1709009617281150302066c0d281870376024408d800505f22edc45483f9236a2774012899e8377024407380bf0376454c88741bb81ce06ec216910e834b0b940d241bb83762ba41fc88928377072c201835d06421a820d2c1a5135a522c4d741a583960244073814129064ed45a48b47096205441ae419b8302024408a80e705ca066c5158a2712ba28a420181a521724de20d2c5dd0ac5066e0c081150122039c04e83f903364de43a48779034a29ac29582f9000a11844fa41a5895e52f4a428a66833702444b7844312d5060608a82e5030253f44af4181822a06044d08b3318662cc20c0c11503a602440c3819b05f2069408b80bf04be1a8c0c041a5a36a21e20cdc115000a061c0e58091023602fc0c0814103321d743a4819b16ce2da45aa83fd26f5066e31b89a5236906060cd89b8822b0bec08a8181137226844af819b84ba46d20c0d209000a02440c08b6714722ccc33c8141030e046c5aa80bf07fa066a0c0c1cf0122060451a8a210c7a28b427983fb26e90606904809103022a2c597806b0f422cb20c0c4b3012250cc12f91b4822b0bec904800503a60b9408a81810236024405f8ae9034a2ca45a388b114d10696a4189f1144e01f43284181812225ac4ed89ab236a44ac1f6411585f60b941168403022a1c34343915327b5045690484030c0614f403581bb12b625bc4ae8181054618f438083050d0e069408a41bb839627fc32b81bb236a19d44cf41bb935e1e844d14181a41200140e9895b12de2574151863d06064674182824912ce06042cc81bb172d08b6201867905f60b940e793790e961d1c3a486b50dc21c143ae8779045a01ac29e93cb00fa1aec8fe823513fe06ac8b58a0d056e195c182422da4120014172811b045a02fc9ad87be8abf0adc5e7454187ba157c1f044ef82a23b92218c5070a810f963e08ffc87c74e1c1f143778a9e0c621a6c68b1eb109ae2e2942684cb0bd4004425f961a0ff4587425d8e6e26c210fc62f0181086e8f0881481f71d6c087813081c717bc2f14035a31a0002004ceb902a200d4611800901f6491c04a86290b62038a07dcf3720aa1ca42b584ee81c73d4c7fe88250c52038c277878c81c7005401a8c2300920dec07d94bf2506038a07dceb9194e00d4611804900120cec7a9862907c900d67b180fb1eca3d4c01a8623194d00d613380fb1eca3d4c0398035070e18846ec834d20de329c369907324ae52fc7a4403581f63d9403980091ea643ec01a8dd900660d348378ca70daa1c6c82d903f1e6d00d607d8035291e13ba01ac21b01f63d9401a8eb881f73d4c10f8e3900e6002431480fb194e) (ReplayFast.packedGroup 6 0xa9c5d843058a9e168c1828099209e16a40338381274638fc6578f4501460c621c0c69f05b90c162d180ed053e1bc40038e6884f7085c7808e6d19be3a8413985ff0146153c37283190de63ecc14c806701da09ea0b3c00502ce3fb411e812700123be47f585a32745059e04a8005047a08e481b82dd264a4afc0b381b5036e0c14334825b0f3a0e041bd83e10725059e002823d04720b7495f9325206e025402381dd0626096c32f86610f3a208c0b3838106f611dc1c9c8251f9d0e0621784630e62512477c437990b2054212ad18904aa216a1bbc50711110dbe04a913c84031c5c165802708360802047c73b001e023a0e2c1cf09921da40e2410787a2041a1afcbd901f23172190c49706424dda19cc52111290636a5087470dd6162496d874500e607bc0c6433783920314054431f85ea05b2182c82300090c0e6098231044a2fca177c3850af50b9e1b883b724f10b7e274848485b31f7c18142d580661912020c0411165009e013831e8577137c3064293804a12d2135c45304d50a3e64184f884370bfc16a421392e61eba0ecc52303b1083e109829283ff0b940ff408791ea021a100c4e10c9d078e1618f6c83970dbc8c641c3916e03144ab416d83c62b0c0b689f3158e2a4c0f18ac30c7a072c0e141e393e62a4c0c38ac70ce6024447c81631559070e556816f895e4dd20b6c3fd155905a633985b882631b9c02589c48227025406f911902d205b408941038206074c098816f013904c609889bf0806057c39289b08363009487041318122040e46081d1138602748a98bfb0e8e1d24382875d13461f6490782bb218500460d88005038608e410581310d3a00442d881511dca040c63091cd00120bbc10741c3826206c434e80110b62054442881c300ca0054772882525061ec20e1c13103620014105869d002216c40a88ee50206070c63082f52399070e6d98ebd1d76321c9508eb4836304c400885b102a23b9408181b1127e47320d8c1511dca406c1628c60826306c408d8267026106c600885b102a23b940818095248e145449f8b5308062e0a098c10302a204c431582470f5e2ab20b7c5b51385040e0a88ee50022040c0b7907d215248242d881dd104a06c41bd88e70a8106c60b7907d0022049c80d92090b6217a4630416f89de040c00893870b5e05bc04a8c6100120ba4238890f08122c620b7c127203604c60a882c5048e21244bc4103a91e05440938515248e0cec00784710cfa18cc2ed800911e62dcc1734011802214440819247207e30aa081c01101da00e2008c01102061f9c08ec26d0ead040e0a88ee501f700e47fe401182a214442cf885701f60e4c3a88103029e15f48c681b1066e0cec1208247001e00443c98b730a5a0d7c27c841b0832552c23e4103812200e4a4740fb812223b483e8039231a1182057c5b10afa456496482ff104d02a62b781028113001402f82e52566022410d80a881130b9495981110112043c098876c8153032c130800500be0b94959804301521d8c16f865f28e902a60f2800500be0b940528095047e1e4405480890412542c172941b133a1f045fa40a980be0b94088810f0c1d029602180b110d20254087808902220294959823f102a09843c880a909020a32054c0a909ca13b441784dd023902a6015839b14c2546c3f2861c814b04440f180fa80bf017c16c886880bf09b4002805f014a02a4a83820b209e0d8c100815112c63b22054d5070c0a1a7405780a1041613ec0b7823b01520d8c827416f9d763dac50f8150815302a40a88a1f1f623f1474f83791cd502a67698edf1dfe39dc7168a1f015102960028043012a02240b780a50a52070c19c903f09c60a3a0e1c00500be082c0e18ec91dd23b7c25683a112c5070e0a883770386080618284fa8387025404889ba82df017c0b781c302a208041bbcf4d1e75070e02f80952a16070c0b783810ad60ddc75d438189f60c140a88b5716950c1650f8fc507423e520b7d50b012a02440b741c3aa160254048819d02df4bf41f284fa80bf001418281e500be070c088816f06c600920b7c08906c6272411f80a528a217c434a816f298d0c163bf81c385b2001402f81c32a0e413c01c820b060a3b120e1c1c305b2541c02f8151209e00e4a1841c385b2541c792805f000a010c1c081c307ea02620e1c151041608ec82780392a2e070c02087c7075a148439041c387320e9472581c31ab90e666a981c31c810e0616c950700be1404002820b03ca413c01c95170db2212c4b190011d823b2c34286d286ef02540488005041626ec76583058db2258a100c0950049017e00281e500be080418283770122025408780890222488c81f84e307021db43d9813117e90e061d28a1286ef017c100854d0ad600141059507014202bc055869d0b620f7441280091f423a3c11d8ee506323962182c04306c6493c1b182d68403080434e837b05ad080610082d9812a0b5e01280088403017c0049507015e02843028501000a082c11d904f2a2e0d8c1008d311dd638bc76a86ab276d08061008fa51ca6359c0e1c5210385080628f820106f23a540e18d188403397c68481c3807a0eb202fc0050416070c10082d72a0e18140578f9f1e9e3a3411d8ee11cae545c02f82731ada00f414942d7812a4bf47e0420180860dec23792fd067240fc26d84e3268e)))) (q (q (q (ReplayFast.packedGroup 6 0x702063cfcf1f8e16ec00480c704d2096c0c24203867a3f3c0008fcd0a06278c61c93011bfe054c772820329fe0b541b686d3106a0d6c37a827104c230ac14e420f9efe059c0c6836303ba000498089e31bfe30e480d82039f9e00cc7e68fcb09fa3b94a7f82d50da2407c2a184cf09a617742b941f39eb230847ab8f3f0f1e32920eec11d1efe406c7bf81dd00123f3c063882d11b50776004843508b6115c2288fcf285607047e3825b04ce16ec0c2407180ca01c41c241d58d9e153ca9a41af8c82206a0d6c24702d9066677285b10482168c182418d9efe063480d8fce831b3dfc0c680010332014c133825b1dca3f2c72c8fcd187230ac41e8e8e833329942ea880a831b3dfc0c680c700110636029873c830b3f3c7e48fcd19921794747417984463b920b3cf7f25f23b940fa93e8800f001c378414f85ca017a09dd0192655014e02c85190eaa0024029825b291e025408e813b1f9e1edc16092fb1ae104eea47814f023a025428c87550022014c0938167239a17742784053a15214643aa845b089e05d4133805303ba04ec34e941b072505d6a698471248504ee28c875508b6113c888930304d216c412d820b08aa077416e817524120f8c1c092070a9606cc0da81b7081a04ec2a088251dca491c0f984c301423e8c74883191cb505d628c87552606014c22d844f04b6099c13481dd072616c43db808b001105260a483bf077a3da20a4ccad077632a208fc0d3052a1f2a089c3c305820ad468e410d89ee3772079c2bd05623512077cdcf056a384206ec5710515035e433933d077e05ca068cce51a6234b42758d208127012c2db408ba74e10249d14039a3ba1e6c0458141291900c60188ce8803b089c87f400d81ae003404b8039003a29440ae847f0e961ad441489eb08fe1d1c375874b0dfe102433c800d05fe024c50a82e926de45fc905401d801a0f2c06b8039013e050400e4093a06e30fc39881ef0b0e0a543a2401d812e102433c800d003a0b9417f84bf01a22ada00ec01d0812003423f874b0e921d3435a875d0d5e024c1f78ab702ba05dc2ba86891579024e0d681af02ee03bc0cc401d801a00743989037058e11fc3a587490d6a1d740bb8d2b01f206640c3810c803b082c6a584090cf2003430c830d0b0e0a5406981d50dde1ddc3a2906908e216ac00e82c70a9e13f4290809301e6162c0c2818704a6151480f86e481270ba4590403981ae0f2c04b8409013e00e45128a590c7a05bc0494039812e003406e8b41012e19e40c3803881bb10248ad874b0d6a03742fb810d960e0504174815b02ea352c17f8a8e81af025c46e80d7128d037617d93aa81af12cc33c800d038a247206ac14114b103460358077023d03260c3830905ee01dc33781c90bf60574890903d1d62196c12186b10a7e14cc29b85d701a20354382922f069615441834097812e29545ca91b5167d02be35e85ef013e109c6c24097812e182c4a14097812e295404984b1139a071c05780dd108600240648b9102262e242ef858901ae131c3a3872f07a60d048d58b23084e50f2064c9cd14aa071c06e815d021a2e4c90482fb060a109c5918179237e0322086c9cd02ba295404984b1084e0c52057c2d7012f273467e82f5060a48245c9405b813e109c6a5403982c6024a01ac2ff2a5d00060008035007204347724039812200540574001812e00e4000401380b6083a000c0010a2200d417c833b00261a0ca4780971ffa05241578bf481cf148427f4035812e00e401a801900021ba419d800f06160c440734035831a006404b8039006906360c6810d0032229c52780971dca054401c800110b212347e4418d803204344538097000200e42c0851106761a0c2ab8013062209720abc2030fdd043604b80390af6025c8b68ffc82170f7c0488438812f0dbc01240938216024c17f80968217024c04e810b16ea29ec499840909dd042e0498b790ce604345a6811d02a20244085876512662dac0c68730821b04345ba815108063b92086c091126605442028ee4812704340028092821b025c553810300ee24cc2608b1516f2274c04e94331669025e4de809c81270544086809f179d006600c91590b22025c12f40198b6215fc08e80190676003c1ae9158803316c408e8019262a456200cc2170b6215fc08e87510122005400c867b071e1ea41ac885d0d261e641ab40198b62047400281570afe15f43a88091002a0c0433f915901260e8c2c78f7329da462c00780190595097ea9280050b6204740488c2b11d607c608e81f0812f00142d8857f023a1d440488217263a19fc8ac877504be3c94007833b033a409c2b38a1710120ee41d087ed012e08c45e24399842e05b21c9c1d3261a1fc21c0c67d08f508f6412823c86af29044e98356860b2b1418288f7155627c431d897c860b0c144f88ac50f122a44a198c33150a13040b6430593e212cc562427b987a03e43dd4089821e04443b6813301110936422826e847b3b941d4815083b3082c2004123880a100c464403782ce001411e8059042e011c133825b04f619aca0d867d187e18b404c85a90b3a09343738f271b0a048c1598e3f1d7e32bc73f8f45014600dc0ec427b9fda059c02c8005047a099c12d827b042e011c1c083051d390e0611e8059008e0e040e981171dc90e0675f8099209e16a437383811b0a) (ReplayFast.packedGroup 6 0xe2e00385a886ef001c434436f800e0e2a1b4c0071ff90bb600382ec86bb001c4884359800e13c21abc0150e2d0d2e0039516868f005424d4341800e253219ec00707190cee003886e8643001c4384319800e207a18ac00707d10c2600a87b48607001ca5f42f7802a1eb20c8c01503210bbe00a879e85cf001c79242e3800e53d216bc00729b90b5600393a6859f001c82742cb800e4a0a164c0072399033e00380ce81d7001c07542c7800e2322157c00711f9026600380988547001c46742a1800e248214ec00712450a2e003892484db001c48f4269800e23a2131c0071179095600388d0849b001c4854249800e240211ec007119908b60038926843b001c4a541f7800e25120f9c007116d07c600388b883df001c48441df800e231a0e9c0071175073e00388ca837f001c47d41b1800e245a0d2c00712a9065e00388d482bf001c45a411b800e234a088c00711c5043e003891481bf001c4a840db800e244a06cc00712a503360038906812b001c49a4091800e239203fc00712710096003823c803b09044ce88c4802b0054003c0cd003a01fc01280950222001c2bd874f05f2475492885be804b0074012807f0e9e1c4404840cd81be01fc31f4091800e01fc048863f01be43fa00ec00700fe02440e9941b0e9e18fc08d810f22f20c4c06c80df01b6033432f815f07ce050400e880f1a960bd435f401d800e01fc0488247113e0072086c865078e0eca05cc0b9199203a408685ef08aa3d541a683b12a763d1a086c60100021a3a05cc5ef08aa02e40a480fb839644f407d40b981d214542f68001261a406c18885c30172166c04a8ffd18020f541c2805312f6001205cc5150bda13d422a85eb01723002079c85301e604320cac1491ea905e68f7849882c301fc942406780fe03a43b5804700fe0264033802b00a606720a7c0091a560b0477c4143927e049c1cc413f80fe1a72099c07f2365046694e8a02822f045c015876a822f074c03f8007225615ea088c00700fe0bba087c2670129042e2b681a4812b046c03fc095000a082c03f40a39b8236446e18db50b420b9a017c0a3078a141401787e881f7002c07d40ed8a2a4c32074c00b0b61023e11b808e80171dc400580cba2da15ea005c11d0196002c0f840e5870600aa065c02b1dc9002e00c811d0196002c8ac40cb823a0004122916d28a1032620281be817b06741be802a815f142c1bb40a7881e35d2052d281084500ae01580a504161fec012826710910296015807f8362198401281d30122001c0cb811704ce032c2bd887f0be2037c08c80a50eb500ae01580a700d601fc438829115ca261c4fd8c3315cd029e085848e81130de408a407f80fe19fc044800102c1022603f867f267606dc32590d480ff00ac044807f091d0226044829711ae24bc48c8ffd236902260158a9f00d62cbc5b38b650cde2a7c4958887146a104c0e48b0f0b9a02bc4da80c9094e2d848c38b6280e307a40f581f704a900ae015807105fe0652038c817005701c40159037011200ac81b80711ffa029c5888b0f16264dec3a487790e961e0417a85dd0df2168c43e40a79ffa01c40159037014e056c1749473125a525451b40a7966251cc581407180e226d445f89a112be17dc4dc4071805640dc17f80711ffa029c5078a35145e288451c82e90b0a19e4151863d234a3c145bf8a32814f00ac81b8ffd014e2c4c8da8b02814f050417f9207036e19f40ad82e90286352c00681310dce46cc1b2813f06420394134826703e50226439819e80e300ac87e8071117e26cc4d081d112be096c1a389b880e300ac87e8249233e07bc1718071121a24640ad82e905460b2437e88d7125e1c1c183407180560b8c0538409043a00ac17180a70b3603a417f80710e961bfc0448b13141e17dc58140898cfa056c17482cf045901c683283fb02a100ae1318673286e073c0388141186612cc044802b286646d48ca87bd0542169437b8b0e81135224438407191ae28d414a89fa80572cbc48c829515a5001e00380730236099c6ff800702f20794003807300e2022401582411c2a5142015c00700e601c40f2808900563dfc076850d06d23e82044c091060a001c0398ee5227a53fa015d22311fd001e0038c391efe01c4a478dff1efe01c49238515018e4932003c327187213bc05e80430222001408788110196022400381df047208ec01580a582660292003c1f5017a09b4772800501da09840a7823f05ca017c7018d99099a36a470280070c91053e13380bc811309b4002808904ce16f40a7823e811309b4408800503be08e404485bc817b02f41939201051612a4126428b8ab6190a05ec269064e2eb2038c09500e230e2042c5c1080101c60388095070d01c640680cd012a0a7415780850a2a06a422782c7048e02548bc9499019603341c282410a1201c42968b1f099627a41044085853a0abc1458ee5064e059c04a836301da02f499e8085278a1a6a163c26710190abe19380c6853b0c9c0b38091060a0a2e772836f271900ee01d92ee84bf15bc04e4253a71234aa05cc703133a0e5c05c840c8487040c0a0809c81b3032c06c8630844f0c0c8ff420f8a7214f40b642039c1236d20e0c56f1ded063650f8fe8817b025405e4185a9fe0c12063cf7f02ce0634107833d040600249dd843508ae1144a1580c704ce)) (q (ReplayFast.packedGroup 6 0xbba01fcc2901c9006e15382a900364aa2019c353050a1f5a018c3091751009630d8d4a804306940d88021047a02440c0828a80430bac0d24019807e01040184013870a0db401540038596099c1a58013000600640b08021207e090426f9291100d0086001834b04ce0004019886d00260be400c816104ce004c0218025004209041738209009b136c273899a8067099c00c8013008605841208003069600cc0108838804b099c00180248087000c00c816115e500961a5918e803b1fdc6724019803a0b2c13082670696004c0018303078e028400c8025048220e41338806804b0c0c1b1800105ca017c11d813f14963b9200cc20b000209c400c8025008633945e78d0d1a5e075483740439b7a295c01e90010d9e1cac9948e74804b39e46988dc31dc2295c01e93c0803b0d8c00180130596000400e80191dee0086138826121fa099c0018dbd04ce0d2c009820b000609040108bf70e6a258a010c34b04ce000c4258013041609841658033252204e498784ed1de21c7c5e384011b4229b46dc401d84ce000c1b5834b10960d8c009820b04c20b940108033107209041bb805f003a00946d38db9174e36846728dc11b6a3644196831b14da076caa2852101ce09e408587148067082c165800105ca3b2c6e1840100be0fac9878240804b0ddc02f82028043099c001834b100d007600082e506ee017c6e18da11b6a36e42a79372803308ec23a400384ce000c021801304820be40198261070e265c0154003819e004c001830f05f205c43e9400380260bfc06780b1015a02ac019826704c20b9c00082e50006017c00c85ef003a435487e80210cce05e425c802480330b9402f80330696010400982ff016202ac05081510416099c13080bf000214d480086cf0da61cac37a830f05f21f4c1a9815911be013400c90fd00ba009200cc019076a026200cc019052a282c03a8a09082627da00cc09102220064209811a8133026414c8019061a02a4068823d093a05041bf401980320a2a068c18702fa09d40c44099852a01d40548ad1160254744c84075849e0622026c5350082075c050820b017e0a7c9de830d01a6020402683b500e9013624e804c8103286c5348219144d01d60be8187030621d44d5868100ea068a02ec02100ba19a433385d30576106c25d405d8002146c3bd404d88ce110404b400384ce00cc06782e7000600ac04c884e800702c41338151000200cc187801305f202ac1a9834b05fe000c0a880b11bca17bc2259523075a16f2001c4d500060eac2ac403380260d2c133826105960b9c0008303078e0134a92830f06220be417f87d302e20204019810500ba0904171839f06aa0eb412e85150e060a3a02ed251041203d426d839520d900ce1e380a1060605441058271068a08ec02e803281030c0c0a8800103190176000805d1c1e14049db86cf0e5602043898fc08103000474d405d8102369c02e82511b5501762d1805c8103168c01e8c6880670c0c00086070066168c68a854f04a2017637286f3053500ce5ed8cf71ada346499c906e803315bc2ac4013800201740a8801902ae0d8c06880050696099c13082e7006630a418183c7009a092c81f80ab07ee136c0c685d12532168c18290d5040a0b0c009403384c2099c1a5800500ba00641b1835b263a0204009cbd719e634546828d81006609cc009408180320d8c130835b263a000402e815102ae087c068800504ce1fd4181804d0496063404084a10586383a040c2670002066200cc157003101c6a6b8fd6803301740158019010200141a58267059600041878071054e0b4c1d183868103034402e802b000a3fdc1c3405d800a0d2c13382cb02ae06ec10a821116e6000452b884b20021b5438d82e5231e02041c185d5261e279402e814b13de2fda108c15703760d2c1338215000a09841088081263a0e1c1ad4211800a2bca040c00114ae463c76285d504222f3c67d80811a5d0846200843511e230341088e28842b055c002826105960b9c18183c7009a02ac1138215000230347728e291db63bdc31a8ef4842b1e1c98e90fd042a0c1477283150681089e00280d1009a092c0dd81570696099c1138b7313ca34ac152831d090605044514227800a0e120ddc2671b79055e13388ae81a30014133846102ae0d2c13381bb1de6000430480d110b222620ddc1570696099c130800106060f1c02680ad0376089c42c809d154e0dd42278495094a2aa21bacef71b7a34ac73a8ef90a9e00f432386b6844f3bcc0abc227000a099c0ab8c411fc60e1c01583751f11055e002815702a2000418184c500023f942d1823180320c12113c151000a099c0008859044e0f041d783db0606287c118822517d1087e1b183a880e3087c1824007800e0fca00ac01500e106be00a81ae879300542064039800e00e21e3c0072a71022e003808a8387001c0e143c3800e26a21c0c01507010ef600383ca8773001c9ce400d800e0032091c00702450a3e00a828e8403005410043b7800e1daa064c00701910ed600385c680f3001c03c41e1800e07821d9c0070d490e5600a8394875b001c3b743a9800e102a1d3c0070c090e8e00387268743001c97d439f802a2242170c01505c1018600380608737001c3e74399800e1072037c00700dd0e5e003882a8727005440d438f800e1d021c6c0070f89) (ReplayFast.packedGroup 6 0xd408e8ee5294e062c1c884b8810f3bdc1338087156a315c7648e25067239ca037c037073a145c0398047011a03c411c82dd01ba041c1c09207036613b4272849d00de047c261808705ee01a208fc4091dc9041e28b87f9133a056416a892901a61f2c24e81af173d03c611c8037073a03c416e815d01bb096c06e40f1806e145c1ce8053023a099c11a869709720e0401a84e50722529a043c11f020e03c48da8086823f0ba402dc10d014646d4099405982720ba406d4037823a096c0a7814300a601cc01b8059112e0374093805b05ba4c942178009012e0b04129405b80b605f4694893f06761cc4363811e829f027c0a1c25b112e050c0298267008e04740a784630556001402c81eb264a10cc170414f8286011c9764143912e053c0938143030601640c04143829e225c0938053008e01cc02c814303d61cb40c28417093a002416a8929023e05620c2d1b12111053e44b8185029d044e0898ef8830b225c0238005047207ac09381bd0301060e0238005047207ac396418185ba05f60ae80088167269c6ad401788d2005c3b980b282f30bd480b417181a200420a2c1671b0a02840a2804c82df08c420482a281d3083c118405b82b2016a070d2a301c102060748080822f03a408b403981d200e2045c0e901150036074800c812f03a404b405b81d2016a091c0e9024500de0748036819303a4064416781d2109a03ac0e900e9059607488a880f303a403c416181d211ca0aec0e90719056e074833c82b303a49d1414581d205120abc0e9059104e607482c6826f03a4150413381d226aa08cc0e916890456074898c821f03a44ec410d81d225aa085c0e915f9037e07480de81b703a406d40d981d20362066c0e9019902560748094820f03a4584410581d22b6a07dc0e9140d03c60748a1a818703a453340bb81d22bb2051c0e913b5021e0748b28809f03a457f404d81d22e82016c34b009a00b4874826b0a2e225c027809f08b6116401f8383171e0bfc4ce83210dce06bc261845c809b00b4874804d005a09ac04f804f029a04a405186e72036225c18780870b6d028e9c9840720f5021e1b0838707b20f5c9f6402d813e116c016836307660dca016c02d08a6116422d84350002028c4f1823517760e1c772822d08be36f40ec80868147000422d8459086a03a410b823517763bdc232881d1dca02742d08125012a030c051402d88b2116c01689e323c2064c00080bb026d00b6000845b08b200fc016845b0685034606880fb01e2323c1df8ee481e33fdc07840fb9dca0eec77940f1800603be0788ee501ea072c77b800901de00441d28303057e3b8a07bc12518a503d60788ee503963bdc39f801081e303bc0f28127127e039a077c0e91b7a014c7728ef501f63bdc2d08127127e037c07783a1186103be07482c513b1039e3d781ac81cb184c686403b9a422f3c629803b04b6343201dc6ad0e3241cc38e86a70e2a1cac1e2850325ee00ec84992410af203dc8ca40e39df211b41b1806715e503460038ef680370b4400d40cf81d20eda009c387002502d605a810d1ed1032e2588106817f0d6c02140318062534a05ac49d021a21941d88f4e81630efc1919056815b02d41e140ab81960da2054d3d31be102961ab8428814310d4071407f8cba01fa03ac35900e9002e005855c813304140214091800e2112044c3fd02dd01fe333834e80eb128c03f4069800e0eb2019c26f00660292032c00905be03ba02fc40902ca11fa02ec7ff1ec1004e1b9802a800f0474005800100ea001c287851304fe017c1b4806502661c8a003c11d00ba00ac03a80690016000402f921d136e0674003801280eb047400583b7023a001400580690056010c2ae83890fea004c32694c90fc501a60348075011200141b640898002047403a806900be07f40ce83b906d901d6034811d000201d402f939f106a147488f4075800200141b9832701f60e9c0638cc902ce4cf40e1810280d30474005811680bf08fc033824480bb002c08e83b68087010c02e82910082017c5058a090bba19bc179895913f201dc0e684130cb604644fb405f80860174148804100be263c56e82f1292a056c0ae8acf253a2be202fc05d00860a44179805f13222b7ca8e949515a2057494e8afa80bf010c179948a80bb010402f806903de0174126406980d208f402f80690082069414581e10cee0712034c04300be010403481cf05e2050403a888f043901d60e781c702820a741cd91bb253a043a035c1cf013e17bc43081f680d3010c02f82f30bba19bc034806b0282071c933826d022a12dc0a8406b8bba010c179866f04c6077c2fd93d10c7a0c3438286cd04ee0c1a034c06904c6104c94e81d280d330cc02fc0410222057c048806f2979017661981f08087010c4ab804102da0bd40cd89f480870174021804102da26040df89cf152a5474a4a8a8902ba550c560405d80820c041728043130206fc54a814101e2057494e8ac0808701040b68739008205b433785dd008601740a081f306f209f43d5405d808205b40448043838e07240f9404181d20104035830505da010c0a081c706ba19c41cc84b30f7a16948da404381d20104035830513be0a54151404181d20104000806b03090106020867d062606dc9c384711a2101068438005024e00fc23885150cfa4e1c319806904ae))) (q (q (ReplayFast.packedGroup 6 0x21400b8327007a014c063837b06c6079402481cb1fda04d45d180a8810b005c193803d00a6031c1b181e503ea01240e58ef702120494038c3f11e01014e1d9803c809301248b8812d08b60ab42e785cb083d00f6042800303ca005c042805300e2072c051836306f602ac01e8253016631746c580a701fe155404a40b38396094c0fa85010166316c20a81250da21e946b140b398be35dc5d18d66807b02ac0e582b7007a327479580af8e12054201ec2b7007a07d428092e50da2407c05785a304622294aa0823b1c6502be78e92771e2502ae0e581f503ca3bdc63a8ee5024a253c62940a3802e1084029407181da0bf49214053810a005c0e581e5015e014c6a180c10ab2168c3fe8d85057201c40018c5480e30ae40fa933f0e1210c436985dd090d014e042801700a6000c0e581f503ca028c0388231047609bc0a8897f1801028e1b181cb03ea079477b831d17a203dc772407180e20b0c9c4408580120ac415e8d41002e00242d682bd0e1600440428d71077635fa042c2bd0396360a00bc1f501560d8c00b80850166005c05181e5005a08a2051c01701560d8c0fa80850166134200bc0c9000602ac08e81e501920d8c05981e70652028c0fa82d920021b4480f80cb080210d400b80410bdd005e055836303ea047405980c90146079c0f282d906524004368901f0196100421a823b002e18642f7401786c607d44b181e505b2047400b40cb83ca0ca40fa8801140a168c11895410476300a064c0b3015604741b181f503ca002406480f301960ac415e80fd0efa21541bb8c5481671b7c055811d06c607d40598401086a033400180d90a4a17ba06cc4470efa1d7a066c0ab06c607d405983490da2407c20084350012021c15e85ef0c3203342678d80819b0af408e8252816702cc00180cc8167028c05581f5019a02cc04582f9248502ce08e80b2819b10fc00440a381560d8c0fa8ec50146258a064c0ab023a3bdc1b181f50012032415e877d12c6314c1bb8830816707d40f281610f3a118c0d38097016606e40aa897f0476006a059c0b30b4635741618fec819717d400440ab8156000c055829313c6032c02983b303ca201401582cf000e26743819129233e4d1c0ce40ab80a60ecc0f280aa8197014c1d981e680a70e2c23580528193002415e8d2080a70ecc1c581f50116104402940ab8156122205dc0ab018d028e08e86d906ee2eea005c20904b2002c137409d842e022e04580a301760324238816d046219c40b783970e961d243c08779013a08c442c856f02b903260648041046202ec05180ca8193028c21240bb93ea028e0518a95030e06fc118867902c62aba051c00702b6028c0a891b50285028e045815b0c7608c42b782cd04d1022e4c081390462255c4ba8337020500c6105867d03ea0c4c10b87af036a06dc12d808b051a149c2ca866b0a2e48cc007803105b6081a045c67d03da20dc42f86f6802b0054045408985ea055a03bc0df01b60364209813680e70084088811b0826065a014c103009e04e401480a307fe04cc8da810c805304e400382951dee15bc014896e809f01cc0278991022a04e42fb8958809f01dc02780ba80ef01dc06482ff011211c400482e915a1022603980cd0c7a0ef407d8089013903ee03980cd0c7a02248da84090491033606680fb028a46d2039c073009e2b72039cadf13f201dc06482ff055e041420481d10ce212cc3e6874b0e921ad43ae8985238e05040d5810705d22b2437b813102ee068403982c4820f0abc082840900ee032425f803515b102ee05d8b00809f02ec4c881070176013c204867703a201dc064937b0e96099417c86c115a1041e12680bb8176092405d81ef019a0ff42b790f504a902ee05d8a09020e03ec085874b0e921e043bc81230b46053c4ac815d8bba05ac0bc412381f610242ee8122829f12bc04e412392b20bd443e410b81f610249bd8958820f03ec065c007020d02ee06580bb0bee2b746198102819707441ff81690e921de405d80cb0c76263a065c56f09660c9205dc10b1866045203bc20b0086053c03b804f024602ec3318a0a80ef02ec03b81150ade001c10580431ded01de1058043000e053c03b81c1008619cc1ff80cb01f5053e1de80bb0416093406680430a92195c044414587fe02ea091c24d00ee264205dc0bb0492102404e8af1236a2b52064c00514fa08c40218a730ade034477b811d15e629c2046c12305d20322026c04d05e60bac17a8139139e267c0518015052a2642026c04d034a277414a82e9028a2c0400a8b2a80fb02346ed81e31a9501ee03d807d0271032e0e880ca8137241404d40a182960282046c5ad0119037630c80dc828b0bc418f40ad87ae02b209cc139028a08f40af91b504c505161fe8102828708c40e08a8c823f08fc01b8244820f097c77b40f1897a10da033c435028900de01b806681bb14fc07440d382ba067c17483311439023667a82c11c31021e01b805f80a6002440c8cf280a716b400440478aaa054201bc037073a002402980470c3200dc1ce930305ba0b5406e815d1252034c30c82d502b201cc02f4053808e1864a698036808f00dc0ba8037008e014c919406fa6564164356405381e208e4046820b006e145c1ce8053008e0474039836305ba0374083838104b6152c3298569086a01bc043838109ca) (ReplayFast.packedGroup 6 0x4740068029058a002406b8150801b000c007824704b6006c0f481eb019600749038035036e040c0878155001a171401081a9017900860d480f0803b000c007824704b603e400d8115020a099c08e803906de00740ac802101a60bd4175893d133e17dc4c9402186c63bdc0b880210566314c690806f1a1900866428e7100de3a9a00ec003020a091c12d80f900720dbc13382328037000c0938387001e006c0148003048e099c08e80ef0022219c004817305ea01341df856f018646d408c401b8006003c123825b03d6099c08e8105019a03e410d801b00720e0c41f8009003a0a9c15484ed014900761b781131766034c012835e803700e4077801d0021003e00d800301162124018825b20fa48cc4ce800f11c2022c4248115238a0e0a00dc003023a0d8c00d80431dee018c01d80088037000c04588490062096c07c80390012000c424811d06c60bc402a803b1ded000e00180330036010c17f82f9004217bc14a80668037006c17f811d1dee000c2f7805b0c223be401b826704b60354058401b823a3bdc019800306c6006c133907d04b600bc045821701ee023c17d85ef1df2019c0bd893101aa14c435683171a3a124c686403380da099c0198003023a01ac11b81eb03d20cfc09a406b808217bc0458067052e0c646c282d700d60692010c07306760284010406d823a000c01980b905fe17bc033801701aa01e42d1806c80cf019c04b40b98066010400185ef01160014054c213060100ce019811d00060bfc02d823704ce00dc77b85ef1df203546298bcf1a5e33ec12d92e70276343202dc0a90bde035477c40338006006c01b907d0066016c1c14033823a000c00d907d1dee17bc3088ef91576085c0478d290065006e054801b001a059c18c814b028e25bc842895c8037037c0548a41263e14ec0b340038036000c01b838681030c44456405b85fe0bec045868d042d015609c829700b500ce133811d06c63bdc65e893102f63be4197825b0e2a1cac99580e4803b33241b7827b018a020200dc033000641f4980825b003600a417f82f92a2a00740a0829500e500ce0019301028604241998335029e41f417c803704b60c4409980ed186e046c1c2401d80aa059200dc0d1048634aa001c00306c6047400d8311061e09bc21a8033041602e44f1897f003902e600d838680ab0504040401d82160544121801c8067022c002821700aa0e0c86486e324fe0c2c09e80bb032219b42e485648037000c199811d05ca0c3c18880ff02a2006c0608033240e02e2019c08b0082010c10b85ed0222170a00dc311061e00cc17c801a818303040808150826b041c0a18109031d02c67728ef71a1a094c5e780b118a504062ac852f077e2fd207fc0d1048602a201dc26705ca03bc77c8cbd05820ad401d409d823e0272017c267006e2eac12d802e81ab4c7c2ee94eb0bc20352017cec9192634bc608802f1ced028e064826e809f04d408080ff014500a61388028801709c40054015802a013a070c0e1009d02b613880ac808709c40214155841a013a0a7c201009d04f609e804e829309c44424017802e29720a2c01714b5050e1a2804e80c309c40304137802e539a09ac01726f904ce0de804e825b0d6c02741258e5a013a091c017109d046e435804e822b151c02741118eb2013a087c365009d043600b861e8217005c31241098f72013a083d19f009d02661388098820b40dc02741038be6013a07ec0171b9103ee00b936681f343f402740f784e207b2076c289009d03ae13880ea81bf005c6e040db802e366a06cc0171ba103360fc804e819707ec02740c98502013a05dc283009d02ce00b8cf2815f005c6de40ab802e378a054c01719c9029e00b8bf08147005c5df407b802e382a03cc0171c3501c6146804e80db005c70c4053802e37fa024c01700f22f3400fc10f0282030a00cce0d002f014c00c808b003e012400b81e504460894038802d0879007e03d8049002e0794038802d003e08ac036407b8032022a038c0710446089405140718092005c0f28071085608ac2af405180f6022a023c327070a02ea00cc0470006000400c8051005a226c05940718092079463a40198006000400c8051005a01c4024844880e3014401687a300320794024843b00da01c415c878319bd01c60368049015e3272036c04900e1014600c81e50092307200cc00100a2006401680030a02082c024801703ca4a2c05592e5007e1b4c37686f504e24ef414c85a3026a03e422640198416079400b8051003214040008049015200fc37682711e464ef2028c1e5002e22ac12080a700060c3c02887c300da00040f2826f012647843ed40b380920f3a053c3110416029c001851503ca005c4798241000202a447789488157012400b81e51dee04244ea8af30ef902a60248804814f0004001801703ca2ef497286d320e601243fe8559018236142d182b918aa1c2421885dd0aed028e024801702fd0126051801703ca012400d80a383ca005c12388ab04820c4418782868037006c04e4095854e4c1c1544085832a05241a64053802e079402380498f5e022a023c01703ca091a01ec04101d1005e00b803d2036005c01e804909d200240018017007a0c9c063808500a6011c00b803d0092072c2244053807a005c02981e503ea012419380c706c602540928220812b)) (q (ReplayFast.packedGroup 5 0x4e0088003001e004c00a81eb205e096c00b812d02a6020a00ac0130006003c0158011002a012c00182470246054c041812d01920f3200ac0030765004e009800f000600ac01b948f06e5004e008800307660902008c0030022523c0098003002207ac01b800b04b64c3400a803f025a026404080030f2900560088003006e2bcc08b401380060044a478011002a00dc00940178006096c01b8245007e447c9d589b6802b0044001948f0006038c08b4011800602bc01580190022005400b8241244604dc24f86d6802f000c057802b01fa04fc00840158022000c00380af01f600ac00580151042005c1208137009e447c8228076802f000c21040158022006400180af0056005412081370df6005c88f4015802a004200cc003048e0044210805e8023000c05780110055005e00182d1054e0aa404a85cb004d0056001838b0dae160c156401180a600641b880aa8017002c020800f8006033a006c0ef15e5002e001811705fe002490381b70016003412d938700e100360058105011a000c123838b07660a9c0ff400b803600dc001809d08e2538c53140038006002c01b800d0cfa11c40078127210e0044903809f029206dc0874011800a002a006c003013e004422c800d001601140a6812900ae1b9c0048037023a02bc00a807f0726130c03d401581f60562008c00d0006002c02292ed006e0192006c003023a00b40058045029a027c0088995000a538409891e100ae04ac10589e3061e024c00a806106fa02b40064015886a000c0228037023a0d8c083812504c2024400c80af01b608a407d832a8023002c001811d006e0c9c1bd834b04de031c05b80688017000c005800f024e406c1c3400f88e219f401682ff272e022c3738881042d002e005800f048e00541c380290006027c0088457064e099c08e81dd0112021200ac00b001e091c1c38105023e032c0019089025e04ac04f81eb04ce047422d80f508ae00441e480e1098602d402e801501a5003e005800301161ebc83e838e801b12e41a8834680170034005824103d6000c025814d025e04ac8f0809f0dce00b4187825b012604940758387064e115c02380c706a2055c03a83c9098617747f3400b85f208dc001811d23c21b9c18780930696002c051400d8006012c045814d042e04bc23c800d26020e0c12d8c7e801b118404540038006003401b800f000a005c00dc67d08e2421c0a4401780060034007800900520bd401b811d015e03ec00f80b2801f000c0068087001200dc08e8005020a490c01180f3001e056402c9207270e06dc03882610219003e00b85a305660362006c003013a003c001824704ce) (q (ReplayFast.packedGroup 3 0x29c625826720fa2f2c0908c2e80030044006907d0002145c0078003005600f41178009005a0014005821701ba083c12d88c3003e0d9a006c00b00060044007802b007a08bc0048001005a001406e820f00910006001811700060044009800120fa096c61480bf15e50006009800d0002002c0018011002a048c09b815308be085c11880e901f6037a00ac013001a002c00880a9011500360018011002a00dc006804320fa067412d812c802b002c0018011002a012c0a2816d0136039a00ac00b0022004c3d780e900f9004e00280118006004c0088037002a003a008c0130022000c057802b076604da00ad48f007d) (ReplayFast.packedGroup 0 0x4008800f000600ac003800500a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29397 : (runProg 6 (evenMask 217) (s29397,get4 s29397 0) p29397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h48 h76 h86 h88 h90 h94 h96 h102 h104 h108 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u78 := (R u96 (R u94 (R u86 Z1540 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29397 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4120 u76 76) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z964,(R Z5095 u78 78),Z964,Z964⟩,⟨Z2046,Z6777,Z2046,Z2046⟩,⟨(R u63 Z3036 63),(R Z7274 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z164,(R Z4556 u102 102),Z164,Z164⟩,⟨Z1167,Z5237,Z1167,Z1167⟩,⟨Z2241,(R (R Z6941 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3317,Z7445,Z3317,Z3317⟩⟩,⟨⟨Z372,(R Z4804 u102 102),Z372,Z372⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5508 u126 126),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2545 49),Z7060,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3578,(R (R Z7565 u88 88) u116 116),Z3578,Z3578⟩⟩,⟨⟨Z618,(R (R Z4936 u76 76) u126 126),Z618,Z618⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5810 u102 102) u126 126),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R (R Z7164 u44 44) u108 108) u116 116),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3860,(R Z7750 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4172 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z981,(R (R Z5128 u78 78) u93 93),Z981,Z981⟩,⟨Z2116,(R Z6822 u104 104),Z2116,Z2116⟩,⟨(R Z3095 u44 44),(R Z7307 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z194,(R Z4648 u126 126),Z194,Z194⟩,⟨Z1235,Z5275,Z1235,Z1235⟩,⟨(R u48 Z2350 48),Z6972,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3372,(R Z7487 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z411 1),(R Z4846 u93 93),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5632,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z7085 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3644,Z7622,Z3644,Z3644⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4992 u76 76) u93 93),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1925,(R Z5872 u126 126),Z1925,Z1925⟩,⟨Z2871,(R Z7188 u88 88),Z2871,Z2871⟩,⟨Z3886,(R (R (R Z7777 u44 44) u104 104) u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4232,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z5160 u78 78) u102 102),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2153,(R (R Z6874 u44 44) u108 108),Z2153,Z2153⟩,⟨(R u127 Z3162 127),Z7354,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z249,(R (R Z4742 u76 76) u102 102),Z249,Z249⟩,⟨(R u26 Z1304 26),(R Z5302 u126 126),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7011 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3454,(R Z7523 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u26 Z471 26),(R Z4882 u126 126),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1765,(R (R Z5692 u93 93) u126 126),Z1765,Z1765⟩,⟨Z2669,(R (R Z7102 u44 44) u108 108),Z2669,Z2669⟩,⟨Z3719,(R (R Z7655 u44 44) u108 108),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5027 u76 76) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1941,Z6719,Z1941,Z1941⟩,⟨(R u113 Z2940 113),(R (R Z7212 u88 88) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z4020,(R (R Z7810 u44 44) u108 108),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4444,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z5184 u78 78),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R Z2185 u108 108),Z6901,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3250 127),(R (R Z7383 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4765 u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1392 u95 95),(R Z5464 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2528 113),Z7036,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3510,(R Z7544 u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4912 u76 76) u78 78) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1817,Z5776,Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z7137,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3799,(R (R Z7678 u44 44) u108 108),Z3799,Z3799⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5060 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2028 u104 104),(R Z6750 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u26 Z2981 26),(R Z7250 u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨(R (R Z4074 u76 76) u93 93),(R Z7840 u116 116),(R (R Z4074 u76 76) u93 93),(R (R Z4074 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4138 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R Z5100 u78 78),Z969,Z969⟩,⟨(R u48 Z2050 48),(R Z6796 u88 88),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3050 127),Z7282,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z173,Z4578,Z173,Z173⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5246 u126 126),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2329,(R Z6949 u88 88),Z2329,Z2329⟩,⟨Z3321,(R Z7461 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z377,Z4811,Z377,Z377⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5595 u93 93),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z7066,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3593,Z7576,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4957 u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,Z5820,Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z7169,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3868,(R (R Z7759 u44 44) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4184 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,(R (R Z5136 u78 78) u93 93),Z985,Z985⟩,⟨Z2125,Z6839,Z2125,Z2125⟩,⟨Z3110,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z213 1),(R Z4672 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1283 u90 90) u93 93),(R Z5280 u102 102),(R (R Z1283 u90 90) u93 93),(R (R Z1283 u90 90) u93 93)⟩,⟨(R u48 Z2359 48),Z6978,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3392,(R (R Z7494 u88 88) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z434 65),Z4860,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1733,(R Z5651 u126 126),Z1733,Z1733⟩,⟨(R u113 Z2634 113),(R Z7089 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3661,(R Z7627 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4997 u76 76) u93 93),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1929,(R (R (R Z6381 u44 44) u88 88) u108 108),Z1929,Z1929⟩,⟨Z2880,(R Z7195 u104 104),Z2880,Z2880⟩,⟨(R Z3976 u76 76),(R (R Z7787 u44 44) u108 108),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4250 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5166 u78 78),Z1023,Z1023⟩,⟨Z2167,(R Z6878 u116 116),Z2167,Z2167⟩,⟨Z3198,(R Z7359 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R Z272 u22 22),(R Z4748 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1362,(R Z5431 u93 93),Z1362,Z1362⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R (R Z7017 u44 44) u104 104) u108 108),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3462,(R (R Z7528 u88 88) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u26 Z476 26),Z4891,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1782,(R (R Z5707 u93 93) u126 126),Z1782,Z1782⟩,⟨Z2673,(R Z7111 u104 104),Z2673,Z2673⟩,⟨Z3759,(R (R Z7662 u44 44) u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5035 u76 76) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,Z6727,Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z7218,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4032,(R (R (R Z7823 u44 44) u104 104) u108 108),Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4476 u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R (R Z5191 u78 78) u126 126),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z2189,Z6909,Z2189,Z2189⟩,⟨(R u127 Z3257 127),(R (R Z7391 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4772 u93 93),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1397 26),(R Z5473 u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2532 113),Z7043,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3525,(R (R (R Z7549 u88 88) u104 104) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4916 u76 76) u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1822,(R Z5788 u126 126),Z1822,Z1822⟩,⟨Z2750,Z7144,Z2750,Z2750⟩,⟨Z3813,Z7683,Z3813,Z3813⟩⟩,⟨⟨(R u86 Z902 86),(R Z5065 u78 78),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2033,Z6756,Z2033,Z2033⟩,⟨Z3005,Z7255,Z3005,Z3005⟩,⟨(R Z4093 u76 76),(R (R (R Z7846 u44 44) u108 108) u116 116),(R Z4093 u76 76),(R Z4093 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4152 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R (R Z5118 u78 78) u102 102),Z973,Z973⟩,⟨Z2090,(R (R Z6803 u88 88) u116 116),Z2090,Z2090⟩,⟨(R u127 Z3061 127),(R (R Z7286 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z180,(R Z4592 u102 102),Z180,Z180⟩,⟨Z1188,(R Z5255 u93 93),Z1188,Z1188⟩,⟨Z2341,(R Z6955 u88 88),Z2341,Z2341⟩,⟨Z3327,(R Z7470 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z390,Z4831,Z390,Z390⟩,⟨(R u96 (R u94 Z1645 94) 96),Z5615,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u113 Z2573 113),Z7072,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3613,Z7596,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4965 u76 76) u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1911,Z5840,Z1911,Z1911⟩,⟨(R u127 Z2841 127),(R Z7174 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3876,(R Z7763 u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4202,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R Z5150 u78 78),Z989,Z989⟩,⟨Z2134,(R Z6849 u104 104),Z2134,Z2134⟩,⟨(R (R Z3121 u108 108) u116 116),Z7322,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4730 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1290 26),Z5289,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u48 Z2363 48),Z6993,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3432,(R Z7500 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z446 65),(R Z4868 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1737,(R Z5670 u93 93),Z1737,Z1737⟩,⟨Z2654,(R Z7093 u88 88),Z2654,Z2654⟩,⟨Z3684,Z7643,Z3684,Z3684⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z5012 u76 76) u102 102),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1933,(R (R Z6612 u44 44) u108 108),Z1933,Z1933⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7202 u88 88),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3984,(R Z7794 u116 116),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4332,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u22 22),(R Z5172 u78 78),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2171,Z6884,Z2171,Z2171⟩,⟨(R Z3203 u30 30),(R Z7363 u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4753 u78 78),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1369,(R Z5442 u126 126),Z1369,Z1369⟩,⟨(R u49 Z2510 49),(R (R Z7022 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3489,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4901,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1797,(R Z5758 u102 102),Z1797,Z1797⟩,⟨(R u49 Z2713 49),Z7128,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3763,(R Z7667 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z5041 u76 76) u126 126),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z2001 u47 47),Z6735,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2958 113),(R Z7224 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4044,(R Z7828 u104 104),Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4492 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,Z5212,Z1129,Z1129⟩,⟨(R (R Z2214 u44 44) u47 47),Z6915,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3266 63),(R Z7398 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z356,Z4777,Z356,Z356⟩,⟨(R u26 Z1408 26),(R (R Z5480 u102 102) u126 126),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2536 113),Z7047,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3545,(R Z7556 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R Z562 u76 76),(R Z4922 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1830,(R (R Z5795 u102 102) u126 126),Z1830,Z1830⟩,⟨Z2774,(R (R (R Z7153 u44 44) u104 104) u108 108),Z2774,Z2774⟩,⟨Z3828,(R (R Z7736 u44 44) u108 108),Z3828,Z3828⟩⟩,⟨⟨Z922,(R Z5070 u78 78),Z922,Z922⟩,⟨Z2037,(R Z6761 u116 116),Z2037,Z2037⟩,⟨(R Z3015 u90 90),Z7263,(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨(R Z4098 u76 76),(R Z7850 u116 116),(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4160 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z977,(R Z5122 u78 78),Z977,Z977⟩,⟨Z2110,(R Z6815 u116 116),Z2110,Z2110⟩,⟨Z3071,(R Z7291 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4618 u102 102) u126 126),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5269,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2345,Z6959,Z2345,Z2345⟩,⟨Z3352,(R (R (R Z7480 u44 44) u108 108) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4839 u93 93),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5622 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2577 113),Z7080,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3635,(R Z7614 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R Z692 u30 30),(R Z4984 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1919 u102 102),Z5860,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2850 127),(R Z7181 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3881,Z7768,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4218 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,(R (R Z5156 u78 78) u126 126),Z999,Z999⟩,⟨Z2143,(R (R (R Z6864 u44 44) u104 104) u108 108),Z2143,Z2143⟩,⟨(R u63 Z3125 63),(R (R Z7338 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4736 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1297 26),Z5295,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R (R (R Z2398 u78 78) u102 102) u112 112) u126 126),(R Z6998 u116 116),(R (R (R (R Z2398 u78 78) u102 102) u112 112) u126 126),(R (R (R (R Z2398 u78 78) u102 102) u112 112) u126 126)⟩,⟨Z3439,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4875 u102 102) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1760 u102 102),(R (R Z5678 u93 93) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2664,Z7098,Z2664,Z2664⟩,⟨Z3694,Z7648,Z3694,Z3694⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5020 u76 76) u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1937,(R (R (R Z6680 u44 44) u108 108) u116 116),Z1937,Z1937⟩,⟨(R u49 Z2917 49),(R Z7207 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨(R Z4004 u93 93),(R (R Z7800 u104 104) u116 116),(R Z4004 u93 93),(R Z4004 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4366 u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1075 u93 93),(R (R Z5177 u78 78) u126 126),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2181,(R Z6894 u104 104),Z2181,Z2181⟩,⟨(R u63 Z3241 63),(R (R (R Z7378 u44 44) u104 104) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4759 u78 78) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1376,(R Z5448 u93 93),Z1376,Z1376⟩,⟨(R u49 Z2524 49),(R (R Z7030 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R (R Z7539 u88 88) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z512,(R (R Z4906 u76 76) u78 78),Z512,Z512⟩,⟨Z1812,Z5766,Z1812,Z1812⟩,⟨(R u113 Z2731 113),Z7133,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3774,(R Z7671 u104 104),Z3774,Z3774⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5054 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2022,(R Z6745 u116 116),Z2022,Z2022⟩,⟨(R u26 Z2969 26),(R (R Z7233 u44 44) u108 108),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨(R (R Z4052 u76 76) u78 78),(R Z7832 u104 104),(R (R Z4052 u76 76) u78 78),(R (R Z4052 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨Z159,(R Z4508 u93 93),Z159,Z159⟩,⟨Z1142,Z5219,Z1142,Z1142⟩,⟨(R Z2236 u108 108),(R (R Z6927 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7409 u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z365,Z4782,Z365,Z365⟩,⟨(R u96 Z1425 96),Z5497,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2540 113),Z7052,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3566,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4928 u76 76) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1843 u44 44),(R (R Z5801 u102 102) u126 126),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2778 u22 22),(R Z7157 u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3847,Z7744,Z3847,Z3847⟩⟩,⟨⟨Z949,(R (R Z5090 u78 78) u93 93),Z949,Z949⟩,⟨(R u48 Z2041 48),Z6767,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u63 Z3019 63),(R Z7269 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4111 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4122 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z965,(R Z5096 u78 78),Z965,Z965⟩,⟨(R u48 Z2047 48),(R (R Z6788 u44 44) u108 108),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u63 Z3037 63),(R (R Z7275 u104 104) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z165,Z4560,Z165,Z165⟩,⟨Z1168,(R Z5238 u102 102),Z1168,Z1168⟩,⟨Z2295,(R Z6943 u116 116),Z2295,Z2295⟩,⟨Z3318,(R (R Z7448 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z373,Z4805,Z373,Z373⟩,⟨(R Z1469 u30 30),(R Z5588 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2546 49),Z7062,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3579,(R Z7566 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z619 15),(R Z4953 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5814 u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2806,(R (R Z7165 u44 44) u108 108),Z2806,Z2806⟩,⟨Z3861,(R (R Z7751 u104 104) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4178 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,(R (R (R Z5129 u78 78) u93 93) u102 102),Z982,Z982⟩,⟨Z2119,(R (R Z6824 u44 44) u108 108),Z2119,Z2119⟩,⟨(R Z3096 u44 44),(R Z7308 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z200 1),Z4652,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1236 26),(R Z5276 u126 126),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u48 Z2351 48),Z6974,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3375,Z7488,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z414 1),(R Z4847 u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5635,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R Z7086 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3645,(R (R (R Z7624 u44 44) u108 108) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z697 u30 30),(R (R (R Z4993 u76 76) u93 93) u102 102),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1926,(R (R Z6084 u44 44) u108 108),Z1926,Z1926⟩,⟨Z2872,Z7189,Z2872,Z2872⟩,⟨(R Z3903 u78 78),(R Z7778 u104 104),(R Z3903 u78 78),(R Z3903 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4242,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1020 u116 116),(R (R Z5162 u78 78) u102 102),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2154,(R (R (R Z6875 u44 44) u108 108) u116 116),Z2154,Z2154⟩,⟨(R u127 Z3164 127),(R Z7355 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z258,(R Z4743 u76 76),Z258,Z258⟩,⟨(R u26 Z1308 26),Z5310,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7012,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,(R (R Z7524 u88 88) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z472,Z4886,Z472,Z472⟩,⟨Z1770,(R Z5699 u93 93),Z1770,Z1770⟩,⟨Z2670,(R Z7104 u116 116),Z2670,Z2670⟩,⟨Z3724,(R Z7657 u116 116),Z3724,Z3724⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z5028 u76 76) u102 102) u126 126),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1942,Z6721,Z1942,Z1942⟩,⟨(R u113 Z2943 113),(R Z7213 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z4024,Z7813,Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4448,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z5185 u78 78),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R Z2186 u108 108),(R Z6903 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3251 127),Z7387,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4766 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1393 u95 95),Z5470,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2529 113),Z7038,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3517,(R Z7545 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4913 u76 76) u78 78),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1818,Z5780,Z1818,Z1818⟩,⟨(R u113 Z2743 113),(R Z7138 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3800,(R (R (R Z7679 u44 44) u108 108) u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5061 u78 78) u93 93),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,Z6751,Z2029,Z2029⟩,⟨(R u26 Z2984 26),(R (R Z7252 u44 44) u108 108),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨(R (R Z4076 u76 76) u93 93),(R (R (R Z7843 u44 44) u108 108) u116 116),(R (R Z4076 u76 76) u93 93),(R (R Z4076 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4140 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R (R Z5101 u78 78) u126 126),Z970,Z970⟩,⟨Z2053,(R (R Z6799 u88 88) u104 104),Z2053,Z2053⟩,⟨(R u127 Z3051 127),(R (R Z7283 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z174,Z4580,Z174,Z174⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5248 u93 93),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2331,(R Z6951 u88 88),Z2331,Z2331⟩,⟨Z3322,(R Z7465 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z378,(R Z4812 u126 126),Z378,Z378⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5596 u93 93),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z7067,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3594,(R (R Z7592 u44 44) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z634 15),(R Z4959 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1873,Z5835,Z1873,Z1873⟩,⟨(R u127 Z2834 127),(R Z7170 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3873,(R (R (R Z7760 u44 44) u108 108) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4186 u78 78) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R (R (R Z5137 u78 78) u93 93) u126 126),Z986,Z986⟩,⟨Z2128,(R Z6841 u104 104),Z2128,Z2128⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7316 u88 88),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z221 65),Z4688,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1285 u90 90),(R Z5282 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u48 Z2360 48),(R Z6979 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3393,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u65 Z437 65),Z4865,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1734,(R Z5652 u126 126),Z1734,Z1734⟩,⟨(R u113 Z2635 113),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3663,(R Z7630 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4999 u76 76) u93 93),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1930,(R (R Z6389 u88 88) u116 116),Z1930,Z1930⟩,⟨Z2883,(R (R Z7197 u44 44) u108 108),Z2883,Z2883⟩,⟨(R Z3978 u78 78),(R (R (R Z7788 u44 44) u108 108) u116 116),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4252 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1037,(R Z5169 u78 78),Z1037,Z1037⟩,⟨Z2168,(R Z6881 u116 116),Z2168,Z2168⟩,⟨(R Z3199 u30 30),Z7360,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4749 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1363,(R Z5434 u102 102),Z1363,Z1363⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z7018 u104 104),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3463,(R Z7529 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u26 Z478 26),Z4892,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1788,(R Z5753 u102 102),Z1788,Z1788⟩,⟨Z2700,(R (R Z7113 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3760,Z7663,Z3760,Z3760⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5036 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1978,(R Z6728 u116 116),Z1978,Z1978⟩,⟨(R u113 Z2953 113),Z7219,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4038,(R (R (R (R Z7824 u44 44) u104 104) u108 108) u116 116),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4480 u93 93) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1121 86),(R (R Z5192 u78 78) u126 126),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2203,(R Z6910 u104 104),Z2203,Z2203⟩,⟨(R u127 Z3260 127),(R Z7395 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z349,Z4774,Z349,Z349⟩,⟨(R u26 Z1398 26),(R Z5474 u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2533 113),Z7044,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3536,(R (R Z7550 u88 88) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4918 u76 76) u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1824,(R Z5789 u102 102),Z1824,Z1824⟩,⟨Z2753,Z7148,Z2753,Z2753⟩,⟨Z3814,(R Z7685 u116 116),Z3814,Z3814⟩⟩,⟨⟨(R u86 Z903 86),(R Z5066 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2034,(R Z6757 u104 104),Z2034,Z2034⟩,⟨(R Z3012 u126 126),Z7256,(R Z3012 u126 126),(R Z3012 u126 126)⟩,⟨(R Z4094 u76 76),(R (R (R Z7847 u44 44) u108 108) u116 116),(R Z4094 u76 76),(R Z4094 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4154 u78 78) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,(R Z5119 u78 78),Z974,Z974⟩,⟨Z2104,(R Z6804 u88 88),Z2104,Z2104⟩,⟨(R u127 Z3062 127),(R Z7287 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z183,(R Z4596 u102 102),Z183,Z183⟩,⟨Z1189,(R Z5256 u93 93),Z1189,Z1189⟩,⟨Z2342,(R (R Z6956 u88 88) u116 116),Z2342,Z2342⟩,⟨Z3328,(R (R Z7471 u104 104) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z400 u88 88),Z4835,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5616 u126 126),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2574 113),Z7074,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3620,Z7603,Z3620,Z3620⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R Z4979 u76 76) u93 93),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z1913,Z5850,Z1913,Z1913⟩,⟨(R u127 Z2846 127),Z7175,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3878,Z7764,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4206 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z990,(R Z5151 u78 78),Z990,Z990⟩,⟨Z2135,(R (R Z6851 u44 44) u108 108),Z2135,Z2135⟩,⟨(R (R Z3122 u108 108) u116 116),Z7323,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4732 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1291 26),Z5290,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u48 Z2364 48),(R Z6994 u104 104),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,(R Z7502 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z447 65),(R Z4869 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1752,(R (R Z5671 u93 93) u126 126),Z1752,Z1752⟩,⟨Z2656,(R Z7094 u88 88),Z2656,Z2656⟩,⟨Z3686,Z7644,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z742 79),(R Z5013 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1934,(R (R (R Z6636 u44 44) u104 104) u108 108),Z1934,Z1934⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7203 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3998,(R Z7795 u116 116),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4346,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1048 u22 22),(R Z5173 u78 78),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2172,(R Z6887 u88 88),Z2172,Z2172⟩,⟨(R u63 Z3233 63),Z7368,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4755 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,(R Z5444 u93 93),Z1370,Z1370⟩,⟨(R u49 Z2514 49),(R (R Z7027 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3491,(R (R Z7536 u88 88) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4902 u126 126),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1798,(R Z5759 u102 102),Z1798,Z1798⟩,⟨(R u49 Z2717 49),Z7129,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3764,(R (R (R Z7668 u44 44) u104 104) u108 108),Z3764,Z3764⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5044 u76 76),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z2002 u47 47),Z6738,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2961,Z7225,Z2961,Z2961⟩,⟨(R Z4046 u126 126),(R Z7829 u104 104),(R Z4046 u126 126),(R Z4046 u126 126)⟩⟩⟩,⟨⟨⟨Z141,(R Z4496 u93 93),Z141,Z141⟩,⟨Z1130,(R Z5213 u102 102),Z1130,Z1130⟩,⟨Z2229,Z6920,Z2229,Z2229⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7401 u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z359,Z4778,Z359,Z359⟩,⟨(R u26 Z1409 26),Z5486,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2537 113),(R (R Z7048 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3546,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z579,(R Z4924 u76 76),Z579,Z579⟩,⟨Z1831,(R Z5797 u102 102),Z1831,Z1831⟩,⟨(R Z2775 u22 22),(R Z7154 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3829,(R Z7738 u116 116),Z3829,Z3829⟩⟩,⟨⟨Z940,(R Z5071 u78 78),Z940,Z940⟩,⟨(R u48 Z2038 48),Z6762,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3016 u90 90) u126 126),Z7264,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩,⟨(R Z4100 u76 76),(R Z7852 u116 116),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4164 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z978,(R Z5124 u78 78),Z978,Z978⟩,⟨Z2112,Z6816,Z2112,Z2112⟩,⟨Z3086,Z7292,Z3086,Z3086⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4619 u102 102) u126 126),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1204 u22 22) u32 32),Z5270,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2347,(R (R Z6966 u44 44) u108 108),Z2347,Z2347⟩,⟨Z3353,(R (R Z7481 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4840 u93 93) u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5623 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2593 u116 116),Z7081,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3639,(R (R Z7615 u104 104) u116 116),Z3639,Z3639⟩⟩,⟨⟨Z693,(R Z4988 u76 76),Z693,Z693⟩,⟨(R Z1920 u102 102),Z5866,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2852 127),(R (R Z7183 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3882,(R Z7769 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4222,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,(R (R Z5157 u78 78) u102 102),Z1004,Z1004⟩,⟨Z2144,(R Z6865 u104 104),Z2144,Z2144⟩,⟨(R u63 Z3127 63),(R Z7340 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4738 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1298 26),Z5296,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z6999,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3445,(R (R Z7509 u88 88) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z455,Z4876,Z455,Z455⟩,⟨(R Z1761 u102 102),(R (R (R Z5679 u93 93) u102 102) u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2665,Z7099,Z2665,Z2665⟩,⟨Z3697,(R Z7649 u116 116),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5021 u76 76) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1938,(R (R Z6684 u44 44) u108 108),Z1938,Z1938⟩,⟨(R u49 Z2920 49),(R (R Z7208 u88 88) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z4012,(R Z7801 u104 104),Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4424 u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R Z5178 u78 78),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2182,(R (R Z6896 u44 44) u108 108),Z2182,Z2182⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7379 u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4760 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1388 u95 95),(R Z5451 u93 93),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2525 113),Z7032,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3500,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4908 u76 76) u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1813,(R Z5767 u126 126),Z1813,Z1813⟩,⟨(R u113 Z2732 113),(R Z7134 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3793,(R Z7672 u104 104),Z3793,Z3793⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5055 u76 76) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),Z6746,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2977,(R Z7235 u116 116),Z2977,Z2977⟩,⟨(R Z4054 u76 76),(R (R (R Z7834 u44 44) u108 108) u116 116),(R Z4054 u76 76),(R Z4054 u76 76)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4510 u93 93) u126 126),Z160,Z160⟩,⟨Z1153,Z5220,Z1153,Z1153⟩,⟨(R Z2237 u108 108),(R Z6929 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3295 127),Z7422,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z366,(R Z4783 u126 126),Z366,Z366⟩,⟨(R u96 Z1427 96),(R Z5498 u126 126),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2541,(R Z7054 u88 88),Z2541,Z2541⟩,⟨Z3572,(R (R Z7561 u88 88) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z589 u44 44),(R Z4930 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1848,(R Z5804 u102 102),Z1848,Z1848⟩,⟨(R Z2779 u22 22),(R (R Z7158 u44 44) u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3854,(R Z7745 u116 116),Z3854,Z3854⟩⟩,⟨⟨Z950,(R Z5092 u78 78),Z950,Z950⟩,⟨Z2042,(R Z6772 u104 104),Z2042,Z2042⟩,⟨(R u63 Z3024 63),Z7270,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4116 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4124 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z966,(R Z5097 u78 78),Z966,Z966⟩,⟨(R u48 Z2048 48),(R Z6793 u88 88),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 Z3045 127),(R Z7276 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z166,Z4564,Z166,Z166⟩,⟨Z1171,Z5244,Z1171,Z1171⟩,⟨Z2300,(R Z6946 u88 88),Z2300,Z2300⟩,⟨Z3319,(R Z7450 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z375,Z4806,Z375,Z375⟩,⟨(R Z1470 u30 30),(R (R Z5589 u93 93) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2547 49),(R (R Z7063 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3589,(R Z7571 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4954 u76 76) u93 93),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z5815 u102 102) u126 126),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2814 63),(R (R Z7166 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3863,(R Z7752 u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4180 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z983,(R (R Z5131 u78 78) u93 93),Z983,Z983⟩,⟨Z2121,(R Z6826 u116 116),Z2121,Z2121⟩,⟨(R Z3097 u44 44),(R Z7310 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z201 1),Z4662,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1277,(R Z5277 u102 102),Z1277,Z1277⟩,⟨(R u48 Z2352 48),(R Z6975 u104 104),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3378,(R Z7489 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4848 u93 93) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5640,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),(R Z7087 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3649,(R (R Z7625 u44 44) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4994 u76 76) u93 93),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1927,(R (R Z6152 u44 44) u108 108),Z1927,Z1927⟩,⟨Z2875,Z7192,Z2875,Z2875⟩,⟨(R Z3927 u93 93),(R Z7780 u104 104),(R Z3927 u93 93),(R Z3927 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4246,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5163 u78 78) u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2155,(R (R Z6876 u44 44) u108 108),Z2155,Z2155⟩,⟨(R (R Z3175 u93 93) u126 126),Z7356,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨Z262,(R Z4744 u76 76),Z262,Z262⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z5311 u126 126),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),(R Z7013 u116 116),(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨Z3458,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u26 Z473 26),Z4887,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1771,(R Z5705 u93 93),Z1771,Z1771⟩,⟨Z2671,Z7105,Z2671,Z2671⟩,⟨Z3756,Z7659,Z3756,Z3756⟩⟩,⟨⟨Z758,(R Z5033 u76 76),Z758,Z758⟩,⟨Z1943,Z6723,Z1943,Z1943⟩,⟨(R u113 Z2946 113),(R Z7214 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z4026,(R Z7815 u116 116),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4464,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1112 86),(R (R Z5186 u78 78) u126 126),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2187,Z6905,Z2187,Z2187⟩,⟨(R u127 Z3253 127),(R (R (R Z7389 u44 44) u108 108) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4767 u78 78) u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,Z5471,Z1394,Z1394⟩,⟨(R u113 Z2530 113),(R Z7039 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4914 u76 76) u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1819,Z5786,Z1819,Z1819⟩,⟨(R u113 Z2744 113),(R Z7142 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3810,(R (R Z7680 u44 44) u108 108),Z3810,Z3810⟩⟩,⟨⟨Z864,(R Z5063 u78 78),Z864,Z864⟩,⟨Z2031,Z6752,Z2031,Z2031⟩,⟨Z2986,Z7253,Z2986,Z2986⟩,⟨(R Z4084 u76 76),(R (R Z7844 u44 44) u108 108),(R Z4084 u76 76),(R Z4084 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4142 u78 78) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R (R Z5115 u78 78) u93 93),Z971,Z971⟩,⟨Z2083,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R (R (R Z7284 u44 44) u108 108) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z177,(R Z4588 u126 126),Z177,Z177⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5249 u93 93) u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2339,(R (R Z6952 u88 88) u104 104),Z2339,Z2339⟩,⟨Z3325,Z7466,Z3325,Z3325⟩⟩,⟨⟨Z379,Z4828,Z379,Z379⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5608 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z7068 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3595,(R Z7594 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z643,(R Z4963 u76 76),Z643,Z643⟩,⟨Z1894,(R Z5836 u126 126),Z1894,Z1894⟩,⟨(R u127 Z2837 127),(R Z7171 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3874,(R (R Z7761 u44 44) u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4188 u78 78) u126 126),Z35,Z35⟩,⟨Z987,(R (R Z5148 u78 78) u102 102),Z987,Z987⟩,⟨Z2130,(R (R Z6843 u44 44) u108 108),Z2130,Z2130⟩,⟨(R Z3119 u116 116),(R (R Z7317 u88 88) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4692 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1286 u90 90) u93 93),(R Z5283 u102 102),(R (R Z1286 u90 90) u93 93),(R (R Z1286 u90 90) u93 93)⟩,⟨(R u48 Z2361 48),Z6980,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3394,(R (R Z7498 u88 88) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u65 Z440 65),Z4866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1735,(R (R Z5663 u93 93) u102 102),Z1735,Z1735⟩,⟨(R u113 Z2636 113),(R Z7091 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3668,(R Z7631 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5000 u76 76) u93 93),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1931,(R (R Z6473 u44 44) u108 108),Z1931,Z1931⟩,⟨Z2884,(R Z7199 u116 116),Z2884,Z2884⟩,⟨(R Z3980 u78 78),(R (R Z7789 u44 44) u108 108),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4318,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,(R Z5170 u78 78),Z1038,Z1038⟩,⟨Z2169,(R Z6882 u116 116),Z2169,Z2169⟩,⟨(R Z3200 u30 30),Z7361,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4750 u76 76) u126 126),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1364,Z5436,Z1364,Z1364⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R (R Z7019 u104 104) u116 116),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨Z3465,(R Z7530 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4893 u126 126),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1789,(R Z5754 u102 102),Z1789,Z1789⟩,⟨(R u49 Z2706 49),Z7114,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3761,(R Z7664 u116 116),Z3761,Z3761⟩⟩,⟨⟨(R u15 Z763 15),(R Z5039 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1989,Z6731,Z1989,Z1989⟩,⟨(R u113 Z2955 113),(R Z7220 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z4040,(R (R (R Z7825 u44 44) u104 104) u108 108),Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4482 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),Z5209,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2204,(R (R Z6912 u44 44) u108 108),Z2204,Z2204⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7396 u116 116),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z353,(R Z4775 u102 102),Z353,Z353⟩,⟨Z1402,(R Z5478 u102 102),Z1402,Z1402⟩,⟨(R u113 Z2534 113),Z7045,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3540,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4919 u76 76) u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1825,(R Z5793 u102 102),Z1825,Z1825⟩,⟨Z2755,Z7150,Z2755,Z2755⟩,⟨Z3817,(R Z7686 u116 116),Z3817,Z3817⟩⟩,⟨⟨(R Z914 u90 90),(R Z5067 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u48 Z2035 48),(R (R Z6759 u44 44) u108 108),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z7258 u104 104),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,⟨(R Z4095 u76 76),(R (R Z7848 u44 44) u108 108),(R Z4095 u76 76),(R Z4095 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4156 u78 78) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z975,(R Z5120 u78 78),Z975,Z975⟩,⟨Z2107,(R Z6805 u88 88),Z2107,Z2107⟩,⟨(R u127 Z3063 127),Z7288,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z186,(R Z4610 u102 102),Z186,Z186⟩,⟨Z1192,(R (R Z5257 u93 93) u126 126),Z1192,Z1192⟩,⟨Z2343,(R Z6957 u88 88),Z2343,Z2343⟩,⟨Z3333,(R Z7472 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z401 u104 104),Z4836,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1659,(R Z5618 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2575 113),(R (R Z7077 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3632,Z7604,Z3632,Z3632⟩⟩,⟨⟨Z676,(R Z4981 u76 76),Z676,Z676⟩,⟨Z1917,(R Z5851 u126 126),Z1917,Z1917⟩,⟨(R u127 Z2847 127),Z7176,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3879,(R Z7766 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4208 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z996,(R Z5154 u78 78),Z996,Z996⟩,⟨Z2136,(R Z6853 u116 116),Z2136,Z2136⟩,⟨(R (R Z3123 u108 108) u116 116),Z7333,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4733 u76 76) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1292 26),(R Z5291 u126 126),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2367,(R (R Z6996 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3434,(R Z7503 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z449 65),(R Z4873 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1753,(R (R Z5673 u93 93) u102 102),Z1753,Z1753⟩,⟨Z2661,Z7095,Z2661,Z2661⟩,⟨Z3690,(R Z7645 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z743 79),(R Z5018 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1935,(R (R Z6676 u44 44) u108 108),Z1935,Z1935⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7205 u88 88),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z4000,(R (R (R Z7798 u44 44) u104 104) u108 108),Z4000,Z4000⟩⟩⟩,⟨⟨⟨Z87,Z4358,Z87,Z87⟩,⟨(R u86 Z1052 86),(R Z5175 u78 78),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2179,Z6888,Z2179,Z2179⟩,⟨(R u63 Z3237 63),(R Z7370 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4756 u78 78) u93 93),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1371,(R (R Z5445 u93 93) u102 102),Z1371,Z1371⟩,⟨(R u49 Z2515 49),(R (R (R Z7028 u44 44) u108 108) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,(R Z7537 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4903 u126 126),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1799,(R (R Z5760 u102 102) u126 126),Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R Z7130 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3765,(R Z7669 u104 104),Z3765,Z3765⟩⟩,⟨⟨Z811,(R Z5048 u76 76),Z811,Z811⟩,⟨Z2015,Z6739,Z2015,Z2015⟩,⟨Z2965,Z7228,Z2965,Z2965⟩,⟨(R Z4048 u126 126),(R (R Z7830 u104 104) u116 116),(R Z4048 u126 126),(R Z4048 u126 126)⟩⟩⟩,⟨⟨⟨Z146,(R Z4503 u93 93),Z146,Z146⟩,⟨Z1132,Z5215,Z1132,Z1132⟩,⟨Z2230,Z6922,Z2230,Z2230⟩,⟨(R u63 Z3269 63),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z360,Z4779,Z360,Z360⟩,⟨(R u26 Z1410 26),Z5492,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2538 113),(R Z7050 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3547,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z586,(R (R Z4925 u76 76) u93 93),Z586,Z586⟩,⟨Z1834,(R Z5799 u102 102),Z1834,Z1834⟩,⟨(R Z2776 u22 22),(R (R Z7155 u104 104) u116 116),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3830,(R Z7741 u104 104),Z3830,Z3830⟩⟩,⟨⟨Z941,(R (R Z5072 u78 78) u126 126),Z941,Z941⟩,⟨(R u48 Z2039 48),Z6763,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3017 u90 90) u126 126),(R Z7265 u104 104),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩,(R Z4109 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4166 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,(R Z5125 u78 78),Z979,Z979⟩,⟨Z2113,Z6817,Z2113,Z2113⟩,⟨(R Z3092 u44 44),(R (R Z7302 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z4620 u102 102) u126 126),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1205 u22 22),Z5271,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2348,(R Z6968 u116 116),Z2348,Z2348⟩,⟨Z3357,(R (R Z7482 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z406,(R Z4842 u93 93),Z406,Z406⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5624 u102 102) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z7082 u88 88),Z2594,Z2594⟩,⟨Z3641,(R Z7616 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R Z694 u30 30),(R Z4989 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1922 u102 102),(R Z5867 u126 126),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2855,(R Z7185 u116 116),Z2855,Z2855⟩,⟨Z3883,(R (R Z7771 u44 44) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4224,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1010,(R (R Z5158 u78 78) u102 102),Z1010,Z1010⟩,⟨Z2145,(R (R Z6866 u104 104) u116 116),Z2145,Z2145⟩,⟨(R u63 Z3128 63),Z7341,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z244,(R (R Z4739 u76 76) u93 93),Z244,Z244⟩,⟨(R u26 Z1302 26),(R Z5297 u126 126),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R (R (R Z2400 u78 78) u102 102) u112 112) u126 126),(R (R Z7004 u44 44) u108 108),(R (R (R (R Z2400 u78 78) u102 102) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u102 102) u112 112) u126 126)⟩,⟨Z3451,(R Z7510 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z459,Z4880,Z459,Z459⟩,⟨Z1762,(R Z5684 u93 93),Z1762,Z1762⟩,⟨Z2666,(R Z7100 u104 104),Z2666,Z2666⟩,⟨Z3706,Z7650,Z3706,Z3706⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5022 u76 76) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1939,Z6713,Z1939,Z1939⟩,⟨(R u49 Z2921 49),(R (R (R Z7210 u44 44) u88 88) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R Z4016 u102 102),(R (R Z7808 u44 44) u108 108),(R Z4016 u102 102),(R Z4016 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4432,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1108 86),(R Z5180 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2183 u108 108),(R Z6898 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3248 127),(R (R Z7380 u104 104) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4761 u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1389 u95 95),(R Z5452 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2526 113),(R Z7034 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3501,(R Z7542 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4909 u76 76) u78 78) u93 93),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1814,Z5772,Z1814,Z1814⟩,⟨(R u113 Z2733 113),Z7135,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3794,(R (R Z7673 u44 44) u108 108),Z3794,Z3794⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5056 u76 76) u126 126),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2025 u104 104),Z6747,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u26 Z2978 26),Z7236,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨(R Z4062 u76 76),(R (R Z7836 u44 44) u108 108),(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4512 u93 93) u126 126),Z161,Z161⟩,⟨Z1154,(R Z5221 u126 126),Z1154,Z1154⟩,⟨(R Z2238 u108 108),Z6930,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7429 u44 44) u108 108),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z368,(R Z4801 u93 93),Z368,Z368⟩,⟨Z1429,Z5506,Z1429,Z1429⟩,⟨(R u49 Z2542 49),Z7055,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3574,(R Z7562 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R Z590 u44 44),(R Z4934 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z5806 u102 102) u126 126),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u86 Z2783 86),Z7162,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3858,Z7746,Z3858,Z3858⟩⟩,⟨⟨Z951,(R (R Z5093 u78 78) u102 102),Z951,Z951⟩,⟨(R u48 Z2044 48),(R (R Z6774 u44 44) u108 108),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u63 Z3025 63),Z7271,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4117 u76 76) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4130 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z967,(R Z5099 u78 78),Z967,Z967⟩,⟨Z2049,(R Z6794 u88 88),Z2049,Z2049⟩,⟨(R u127 Z3049 127),(R Z7277 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z167,Z4577,Z167,Z167⟩,⟨Z1174,Z5245,Z1174,Z1174⟩,⟨Z2326,(R Z6947 u88 88),Z2326,Z2326⟩,⟨Z3320,Z7453,Z3320,Z3320⟩⟩,⟨⟨Z376,Z4810,Z376,Z376⟩,⟨(R Z1471 u30 30),(R Z5591 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2548 49),(R Z7065 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3591,(R (R Z7573 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z621 15),(R Z4956 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z5816 u102 102) u126 126),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2815 63),Z7168,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3866,(R (R Z7754 u44 44) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4182 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,(R (R Z5135 u78 78) u93 93),Z984,Z984⟩,⟨Z2122,Z6828,Z2122,Z2122⟩,⟨Z3101,(R (R Z7313 u88 88) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z212 1),Z4668,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5278 u102 102),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2358,(R (R Z6977 u44 44) u108 108),Z2358,Z2358⟩,⟨Z3380,(R Z7491 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z424 1),(R Z4859 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1712,Z5650,Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R (R Z7088 u88 88) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3658,(R (R Z7626 u44 44) u108 108),Z3658,Z3658⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4995 u76 76) u93 93),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1928,(R Z6177 u88 88),Z1928,Z1928⟩,⟨Z2878,Z7194,Z2878,Z2878⟩,⟨(R Z3974 u76 76),(R Z7781 u104 104),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4248,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R (R Z5164 u78 78) u102 102) u126 126),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2156,(R (R Z6877 u44 44) u108 108),Z2156,Z2156⟩,⟨Z3194,(R (R Z7357 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R Z270 u22 22),(R Z4745 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1341,(R Z5312 u126 126),Z1341,Z1341⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),Z7014,(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨Z3460,(R Z7527 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u26 Z475 26),(R Z4888 u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1772,(R (R Z5706 u93 93) u126 126),Z1772,Z1772⟩,⟨Z2672,Z7106,Z2672,Z2672⟩,⟨Z3758,(R Z7660 u104 104),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z759 15),(R Z5034 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1944,(R (R Z6726 u44 44) u108 108),Z1944,Z1944⟩,⟨(R u113 Z2947 113),Z7217,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z4028,(R (R (R Z7818 u44 44) u104 104) u108 108),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4468 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R Z5190 u78 78),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R Z2188 u108 108),Z6907,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3254 127),(R (R Z7390 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4771,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1396 26),(R Z5472 u126 126),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2531 113),Z7040,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3524,(R (R Z7548 u88 88) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4915 u76 76) u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1821,(R Z5787 u126 126),Z1821,Z1821⟩,⟨(R u113 Z2745 113),Z7143,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3811,(R (R Z7681 u44 44) u108 108),Z3811,Z3811⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5064 u78 78) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u48 Z2032 48),Z6754,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2994,(R Z7254 u116 116),Z2994,Z2994⟩,⟨(R Z4092 u76 76),(R (R Z7845 u44 44) u108 108),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4144 u78 78) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z972,(R Z5117 u78 78),Z972,Z972⟩,⟨Z2089,(R Z6802 u88 88),Z2089,Z2089⟩,⟨(R u127 Z3057 127),(R (R Z7285 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z179,(R Z4590 u102 102),Z179,Z179⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5251 u93 93),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2340,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2340,Z2340⟩,⟨Z3326,(R (R (R Z7469 u44 44) u104 104) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z380,(R Z4829 u102 102),Z380,Z380⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5614,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u113 Z2572 113),Z7069,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3596,Z7595,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z657 79),(R Z4964 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1896,(R Z5837 u126 126),Z1896,Z1896⟩,⟨(R u127 Z2840 127),Z7172,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3875,(R (R Z7762 u44 44) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4194,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z988,(R Z5149 u78 78),Z988,Z988⟩,⟨Z2133,(R Z6845 u116 116),Z2133,Z2133⟩,⟨(R Z3120 u108 108),(R Z7318 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4726 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1287 u93 93),(R (R Z5284 u102 102) u126 126),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u48 Z2362 48),Z6981,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3395,(R Z7499 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z441 65),(R Z4867 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1736,(R Z5669 u93 93),Z1736,Z1736⟩,⟨(R Z2645 u116 116),(R (R Z7092 u88 88) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3680,Z7632,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5001 u76 76) u93 93) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1932,(R (R Z6476 u44 44) u108 108),Z1932,Z1932⟩,⟨(R (R Z2907 u88 88) u116 116),Z7201,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3982,(R (R Z7790 u44 44) u108 108),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4322 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1044 u22 22),(R (R Z5171 u78 78) u126 126),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2170,Z6883,Z2170,Z2170⟩,⟨(R Z3201 u30 30),Z7362,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4751 u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1366,Z5441,Z1366,Z1366⟩,⟨(R u49 Z2509 49),(R Z7020 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,(R Z7531 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4897 u126 126),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1796,(R Z5755 u102 102),Z1796,Z1796⟩,⟨(R u49 Z2707 49),Z7116,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3762,Z7665,Z3762,Z3762⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5040 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1990,(R Z6734 u88 88),Z1990,Z1990⟩,⟨(R u113 Z2956 113),(R (R Z7222 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z4042,(R (R (R Z7826 u44 44) u104 104) u108 108),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4488 u93 93),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u86 Z1125 86) u88 88),(R Z5210 u93 93),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6914 u116 116),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u63 Z3265 63),Z7397,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z354,Z4776,Z354,Z354⟩,⟨Z1404,(R Z5479 u102 102),Z1404,Z1404⟩,⟨(R u113 Z2535 113),(R Z7046 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3542,(R Z7553 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1828,(R Z5794 u102 102),Z1828,Z1828⟩,⟨Z2767,Z7151,Z2767,Z2767⟩,⟨Z3823,(R Z7734 u104 104),Z3823,Z3823⟩⟩,⟨⟨Z917,(R Z5068 u78 78),Z917,Z917⟩,⟨Z2036,Z6760,Z2036,Z2036⟩,⟨(R (R Z3014 u90 90) u126 126),(R (R Z7260 u44 44) u108 108),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩,⟨(R Z4096 u76 76),(R Z7849 u116 116),(R Z4096 u76 76),(R Z4096 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4158 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R Z5121 u78 78),Z976,Z976⟩,⟨Z2108,Z6806,Z2108,Z2108⟩,⟨Z3068,(R Z7290 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R Z188 u76 76),(R Z4612 u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1201,(R Z5268 u102 102),Z1201,Z1201⟩,⟨Z2344,(R Z6958 u88 88),Z2344,Z2344⟩,⟨Z3341,(R Z7476 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4837 u126 126),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5619 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2576 113),(R Z7079 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3633,(R (R (R Z7613 u44 44) u104 104) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z682,(R (R Z4982 u76 76) u102 102),Z682,Z682⟩,⟨(R Z1918 u102 102),(R Z5852 u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),Z7178,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3880,(R Z7767 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4216,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,(R Z5155 u78 78),Z998,Z998⟩,⟨Z2141,(R (R Z6858 u44 44) u108 108),Z2141,Z2141⟩,⟨Z3124,(R Z7336 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z237 65),(R Z4734 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1296 26),Z5292,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2368,Z6997,Z2368,Z2368⟩,⟨Z3437,(R (R Z7505 u88 88) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z450 65),(R Z4874 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1759 u102 102),(R (R Z5677 u93 93) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2662,Z7097,Z2662,Z2662⟩,⟨Z3691,(R (R Z7647 u44 44) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z744 79),(R Z5019 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1936,(R (R (R Z6677 u44 44) u108 108) u116 116),Z1936,Z1936⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z7206 u88 88),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨(R Z4002 u93 93),(R Z7799 u104 104),(R Z4002 u93 93),(R Z4002 u93 93)⟩⟩⟩,⟨⟨⟨Z88,Z4362,Z88,Z88⟩,⟨(R u86 Z1053 86),(R Z5176 u78 78),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2180,Z6891,Z2180,Z2180⟩,⟨(R u63 Z3238 63),Z7375,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4758 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,(R Z5447 u93 93),Z1375,Z1375⟩,⟨(R u49 Z2518 49),(R (R Z7029 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3496,(R Z7538 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4904 u76 76) u78 78),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1800,Z5765,Z1800,Z1800⟩,⟨(R u113 Z2727 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3773,(R (R Z7670 u104 104) u116 116),Z3773,Z3773⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5050 u76 76) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,(R (R Z6743 u44 44) u108 108),Z2016,Z2016⟩,⟨Z2966,(R Z7231 u104 104),Z2966,Z2966⟩,⟨(R (R Z4050 u76 76) u78 78),(R (R Z7831 u104 104) u116 116),(R (R Z4050 u76 76) u78 78),(R (R Z4050 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨Z158,(R Z4506 u93 93),Z158,Z158⟩,⟨Z1133,Z5216,Z1133,Z1133⟩,⟨Z2235,(R Z6925 u104 104),Z2235,Z2235⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7408 u88 88) u116 116),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z364,Z4781,Z364,Z364⟩,⟨Z1414,(R Z5493 u126 126),Z1414,Z1414⟩,⟨(R u113 Z2539 113),Z7051,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3551,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3551,Z3551⟩⟩,⟨⟨(R Z587 u44 44),(R Z4927 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1837,(R Z5800 u102 102),Z1837,Z1837⟩,⟨(R Z2777 u22 22),(R Z7156 u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3831,(R (R Z7743 u44 44) u108 108),Z3831,Z3831⟩⟩,⟨⟨Z948,(R Z5089 u78 78),Z948,Z948⟩,⟨Z2040,Z6766,Z2040,Z2040⟩,⟨Z3018,Z7268,Z3018,Z3018⟩,(R Z4110 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4168 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R (R Z5126 u78 78) u126 126),Z980,Z980⟩,⟨Z2115,Z6819,Z2115,Z2115⟩,⟨(R Z3094 u44 44),(R Z7304 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z193 u76 76),Z4644,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5274,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u48 Z2349 48),Z6969,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3359,(R Z7486 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z408 1),(R Z4843 u93 93),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5629,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R Z7083 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3642,(R Z7617 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4990 u76 76) u126 126),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1923,(R Z5868 u126 126),Z1923,Z1923⟩,⟨Z2859,Z7186,Z2859,Z2859⟩,⟨Z3885,Z7774,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4228,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5159 u78 78) u102 102),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2146,(R Z6867 u104 104),Z2146,Z2146⟩,⟨(R u63 Z3140 63),Z7342,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z247,(R Z4741 u76 76),Z247,Z247⟩,⟨(R u26 Z1303 26),Z5300,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7009 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,(R Z7511 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u26 Z465 26),Z4881,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1763 u102 102),(R Z5690 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2667,Z7101,Z2667,Z2667⟩,⟨Z3716,(R Z7653 u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5026 u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1940,Z6714,Z1940,Z1940⟩,⟨(R u49 Z2932 49),(R Z7211 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z4018,(R (R (R Z7809 u44 44) u108 108) u116 116),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4440,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1109 86),(R Z5181 u78 78),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R Z2184 u108 108),Z6899,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3249 127),(R Z7381 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4763 u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1390 u95 95),(R (R Z5453 u93 93) u126 126),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2527 113),(R Z7035 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3505,(R (R Z7543 u88 88) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4911 u76 76) u78 78),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1815,(R Z5773 u126 126),Z1815,Z1815⟩,⟨(R u113 Z2738 113),Z7136,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3795,(R Z7675 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5058 u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2027 u104 104),Z6748,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u26 Z2980 26),Z7249,(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨(R Z4072 u76 76),(R Z7837 u116 116),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R Z4554 u102 102),Z163,Z163⟩,⟨Z1155,(R Z5235 u93 93),Z1155,Z1155⟩,⟨(R Z2240 u108 108),Z6936,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7433,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z369,Z4803,Z369,Z369⟩,⟨(R u96 Z1438 96),(R Z5507 u126 126),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u49 Z2544 49),Z7058,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3575,(R (R Z7564 u88 88) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R Z591 u44 44),(R Z4935 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5808 u102 102),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u86 Z2792 86),(R (R Z7163 u44 44) u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3859,(R (R (R Z7749 u44 44) u104 104) u108 108),Z3859,Z3859⟩⟩,⟨⟨Z960,(R Z5094 u78 78),Z960,Z960⟩,⟨(R u48 Z2045 48),(R Z6776 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u63 Z3031 63),(R (R (R Z7273 u44 44) u104 104) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R (R Z4119 u76 76) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29397 ok29397)
