import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s34798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 7748299118475156291592) (lf 57349)) (node (lf 1319057) (lf 1008926176385433690) (lf 8117540260117842952228) (lf 1319057)) (node (lf 1564859) (lf 11677466670) (lf 1564859) (lf 1564859)) (node (lf 106390194929471083827036192) (lf 860277698713649172) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 1188972292462395396) (lf 3195211) (lf 765702099425329164) (lf 1188972292462395396)) (node (lf 101166412513444) (lf 981863889644290064) (lf 7453313365971596410930) (lf 101166412513444)) (node (lf 100949364644900102929465358) (lf 123157785346106) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13282196226605860044840) (lf 860285396503117862) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5570207763) (lf 3309941) (lf 6567779561946705330196) (lf 5570207763)) (node (lf 7583834159) (lf 1134992876326354972) (lf 7969903270327254335548) (lf 7583834159)) (node (lf 5704933445) (lf 136355548954736) (lf 5704933445) (lf 5704933445)) (node (lf 991347) (lf 1004413779926663224) (lf 991347) (lf 991347))) (node (node (lf 6107389979) (lf 1008901980485607470) (lf 6789149506826970382372) (lf 6107389979)) (node (lf 8120639543) (lf 8265105207707556298792) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 1004406080123928584) (lf 67626206978123) (lf 67626206978123)) (node (lf 140754468946140) (lf 972888576562495562) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 1204359) (lf 3490079) (lf 7969741112153366380552) (lf 1204359)) (node (lf 774711505958748292) (lf 702640711002193936) (lf 7453313359374526644262) (lf 774711505958748292)) (node (lf 1459212463387459588) (lf 9150512897748741242926) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 942115) (lf 1004418175557320724) (lf 942115) (lf 942115))) (node (node (lf 11476885643) (lf 3408215) (lf 91266444738572) (lf 11476885643)) (node (lf 8633859947400709554314) (lf 9298086833846011674640) (lf 7231970454783723536440) (lf 8633859947400709554314)) (node (lf 53331750412305) (lf 16912449600) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727060930605) (lf 122606687420454) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182981046450943836164) (lf 123158389325859) (lf 7969741118750436147220) (lf 10182981046450943836164)) (node (lf 1466419) (lf 8265105201110486532124) (lf 7674737355146901635140) (lf 1466419)) (node (lf 121510330785941) (lf 8265105231896812109908) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130743) (lf 909830485197799484) (lf 16712130743) (lf 16712130743))) (node (node (lf 85835946946058649289785356) (lf 1116999922454822970) (lf 6936777502612443775012) (lf 85835946946058649289785356)) (node (lf 94902964506261946789871642) (lf 9297942734051098345516) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057755) (lf 74773770788872) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 1004423677142073424) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 7969840191345168711688) (lf 4630618117)) (node (lf 127005875364007) (lf 9297915697060171284496) (lf 7969876236634862157862) (lf 127005875364007)) (node (lf 127008023109831) (lf 9298167915131978907694) (lf 127008023109831) (lf 127008023109831)) (node (lf 8929278100447367282850) (lf 1004396186398179364) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3154239499) (lf 3318163) (lf 972878680487821324) (lf 3154239499)) (node (lf 7315365933) (lf 9150593946049359642640) (lf 7674755362948341383224) (lf 7315365933)) (node (lf 50033618231379) (lf 1135026961187029056) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 972882534281707562) (lf 16040911055) (lf 16040911055))) (node (node (lf 1761431) (lf 13087506460) (lf 7748461254658811691028) (lf 1761431)) (node (lf 3422855189) (lf 7895990182247599030312) (lf 7969903275824812474438) (lf 3422855189)) (node (lf 65426781003847) (lf 8855446079352376918102) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445145505848) (lf 945863686705791044) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 990895282651873428) (lf 14228676692) (lf 828752498369429540) (lf 990895282651873428)) (node (lf 1548349) (lf 136350985551916) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 105015306240012) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034801) (lf 990910678095855704) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 8117513223126915891208) (lf 4764917767)) (node (lf 57727112241161) (lf 7822239221555506102288) (lf 7453313361573549899818) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 138550679928886) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986815079) (lf 1004417077119418404) (lf 7986815079) (lf 7986815079))) (node (node (lf 1140957193) (lf 3228009) (lf 108858631045132) (lf 1140957193)) (node (lf 96218744414351) (lf 9297933718055750565916) (lf 972878681830260792) (lf 96218744414351)) (node (lf 133605361377491) (lf 123159530176596) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175186128) (lf 909824987639660594) (lf 16175186128) (lf 16175186128))) (node (node (lf 14563844233) (lf 11544059948) (lf 8117450179329202356244) (lf 14563844233)) (node (lf 93696104730989123407855638) (lf 981877083783823400) (lf 8117540285406610391122) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 105014501302310) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980598971) (lf 936857580520210502) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826971) (lf 1135020368882270286) (lf 7969885242734605287460) (lf 1826971)) (node (lf 8389107741) (lf 9298276000423524368428) (lf 8389107741) (lf 8389107741)) (node (lf 9298167940976811344028) (lf 122609103093772) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3219847) (lf 14966161512) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548869) (lf 3227925) (lf 6567779555349635563528) (lf 548869)) (node (lf 319523) (lf 1080987068958376032) (lf 90167202086948) (lf 319523)) (node (lf 96718788228421268288241696) (lf 1008901980485582894) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9445746397716005191888) (lf 1004393986301149204) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11342520455) (lf 3342667) (lf 891802890870751244) (lf 11342520455)) (node (lf 1400875) (lf 1134986279256588304) (lf 828760194950823986) (lf 1400875)) (node (lf 131405666967755) (lf 9298113878533520130106) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315742795) (lf 860290894061338662) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403094675) (lf 3187075) (lf 7674584206371291693076) (lf 10403094675)) (node (lf 7583670313) (lf 119857237147676) (lf 7969930291925018607676) (lf 7583670313)) (node (lf 6241853525) (lf 8043735292514105196622) (lf 6241853525) (lf 6241853525)) (node (lf 991333) (lf 1004421476508172344) (lf 991333) (lf 991333))) (node (node (lf 14698127515) (lf 1135014320159031342) (lf 7453232293481722200100) (lf 14698127515)) (node (lf 4362543145) (lf 8855419032465845207080) (lf 4362543145) (lf 4362543145)) (node (lf 121510733439179) (lf 891817738707189768) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104999932092) (lf 111063493050442) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1335435) (lf 3227941) (lf 7674611221371986198536) (lf 1335435)) (node (lf 1026915284114751620) (lf 8855139796094808195088) (lf 828753597881057318) (lf 1026915284114751620)) (node (lf 15369674949) (lf 8855392014166615818286) (lf 15369674949) (lf 15369674949)) (node (lf 1990885) (lf 990896931314827284) (lf 1990885) (lf 1990885))) (node (node (lf 15944059559947) (lf 3277145) (lf 936842186350477324) (lf 15944059559947)) (node (lf 3020251173) (lf 9150539902853831098384) (lf 8117414170323392626744) (lf 3020251173)) (node (lf 1513262256791076880) (lf 1008919572671742016) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13429788193594314407980) (lf 1004400584847409194) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14295474325) (lf 13087408144) (lf 765693307493105684) (lf 14295474325)) (node (lf 133603213631667) (lf 9298239962830412316700) (lf 936856481612562500) (lf 133603213631667)) (node (lf 119311307415701) (lf 8855419056655101018196) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 972882535489667132) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736230924) (lf 116553870213155) (lf 7969795170742057713700) (lf 85837127663781805736230924)) (node (lf 103916399648939) (lf 8855274919476792344620) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 122604674187272) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 114362027966544) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 7748515291257270468616) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 8855211853688846254096) (lf 909818391173873702) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 837769590544482358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 1004403882979688484) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731956875) (lf 3473761) (lf 882808885621522444) (lf 9731956875)) (node (lf 59926403915789) (lf 6715371533333206204444) (lf 909828286778523704) (lf 59926403915789)) (node (lf 50033618214931) (lf 1117024657037197376) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974385) (lf 105014769811498) (lf 1974385) (lf 1974385))) (node (node (lf 14429642887) (lf 981891931620196380) (lf 828743702544842772) (lf 14429642887)) (node (lf 3825508373) (lf 819747495453573160) (lf 936859780147445834) (lf 3825508373)) (node (lf 103367511432038939215052822) (lf 8855446081551400173658) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905708208312) (lf 1004421477313478724) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 270351) (lf 14631329882) (lf 7674692301558441803812) (lf 270351)) (node (lf 68723839311931) (lf 9150539918246993887276) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353243) (lf 101161445556236) (lf 16980353243) (lf 16980353243)) (node (lf 8657969217) (lf 118754235899992) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 74774039298056) (lf 11208302727)) (node (lf 31338833158153) (lf 9150404794865009737744) (lf 8117396148228301717546) (lf 31338833158153)) (node (lf 14832771269) (lf 9298140897932261146678) (lf 14832771269) (lf 14832771269)) (node (lf 16040911047) (lf 972867685841567780) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957257) (lf 3178861) (lf 990906273405468684) (lf 5435957257)) (node (lf 1071961176664260774) (lf 8855220867485170778140) (lf 7305793462074738245692) (lf 1071961176664260774)) (node (lf 8043744303020015894674) (lf 119861129461846) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1990771) (lf 972882534818578482) (lf 1990771) (lf 1990771))) (node (node (lf 14564139169) (lf 1008913530458210348) (lf 8117504222524730900500) (lf 14564139169)) (node (lf 135802102669491) (lf 113260972589096) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549304248486510676) (lf 105012487356424) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16846119099) (lf 1004423676470984774) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564815) (lf 1008922877850550356) (lf 7748542328248197529636) (lf 1564815)) (node (lf 139100905906333) (lf 7896026214343152943150) (lf 139100905906333) (lf 139100905906333)) (node (lf 778327) (lf 122609640030220) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 828737101985054728) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286739) (lf 3375389) (lf 8117306057544056471560) (lf 286739)) (node (lf 1368227) (lf 1117024657037197347) (lf 7674611237864660615206) (lf 1368227)) (node (lf 614467) (lf 113261375242286) (lf 614467) (lf 614467)) (node (lf 9445746397715736690848) (lf 882810540257738772) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 11342585993) (lf 3178833) (lf 90166933094412) (lf 11342585993)) (node (lf 96218878664843) (lf 119856431841296) (lf 846774593460338738) (lf 96218878664843)) (node (lf 113813078204559) (lf 9298167921729048674362) (lf 113813078204559) (lf 113813078204559)) (node (lf 7181262891) (lf 1004413778718703654) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161207443) (lf 3506557) (lf 738671709728833556) (lf 14161207443)) (node (lf 4362412049) (lf 138548935098396) (lf 7969939299124273365052) (lf 4362412049)) (node (lf 6241820741) (lf 9150548944137946316878) (lf 6241820741) (lf 6241820741)) (node (lf 13724936103172049240148) (lf 122607895380024) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 14698111115) (lf 963877534855512118) (lf 8117315080136474017828) (lf 14698111115)) (node (lf 12416639145) (lf 9150666016837537234984) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 1004413776705437704) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007679) (lf 111057922941002) (lf 1007679) (lf 1007679)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 801715507442368520) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 6420223621556246741008) (lf 7674692302657953431590) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 81370840555540) (lf 1990887) (lf 1990887))) (node (node (lf 9887580933094851559428) (lf 3391835) (lf 828760191729549324) (lf 9887580933094851559428)) (node (lf 24741897609229) (lf 8855401004873196158992) (lf 7674728341350577111096) (lf 24741897609229)) (node (lf 14027448465) (lf 1117009263874179136) (lf 14027448465) (lf 14027448465)) (node (lf 7584211023) (lf 882798991828877354) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 1008913528579162128) (lf 7674647256766074994708) (lf 1237015)) (node (lf 1089973376620322978) (lf 6862963506918730334248) (lf 945863680867319876) (lf 1089973376620322978)) (node (lf 972894631594852500) (lf 9150593983432754987092) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147497) (lf 122608163848252) (lf 8121147497) (lf 8121147497))) (node (node (lf 103914654638229) (lf 117660831105088) (lf 6936804524210208047140) (lf 103914654638229)) (node (lf 138001394393243) (lf 1080958476085624876) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556701) (lf 105014366601228) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 972892974609006674) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 882780301003620360) (lf 13221666949)) (node (lf 31338833174565) (lf 7822203192758487072784) (lf 936839988938145830) (lf 31338833174565)) (node (lf 12175328519692063694914) (lf 963870381587300406) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315693605) (lf 1004410480049553444) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745222795) (lf 3162467) (lf 972880879511109644) (lf 11745222795)) (node (lf 11611226276) (lf 7822176177757792567324) (lf 8117504242315940200504) (lf 11611226276)) (node (lf 102158438002440724053245970) (lf 117661569302606) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084186217) (lf 860288695843356722) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14563860629) (lf 878297596123529256) (lf 7674692292762348781588) (lf 14563860629)) (node (lf 499749) (lf 9150404808059149271080) (lf 8117513262709334491216) (lf 499749)) (node (lf 9076798002144061571270) (lf 9298276025712291807322) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615707) (lf 107759119622212) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319067) (lf 16107724912) (lf 846766897147379748) (lf 1319067)) (node (lf 68723570860061) (lf 8855401020266358947884) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890928797) (lf 107764957872140) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050849) (lf 122610042896472) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 846758097832804364) (lf 11208417415)) (node (lf 7046897705) (lf 7896044212248988041232) (lf 882798992701292586) (lf 7046897705)) (node (lf 14765605060) (lf 12482773050) (lf 14765605060) (lf 14765605060)) (node (lf 15503777959) (lf 105014367158308) (lf 15503777959) (lf 15503777959))) (node (node (lf 87970662170760) (lf 3309933) (lf 115455700910092) (lf 87970662170760)) (node (lf 3154485289) (lf 102265050841116) (lf 882808888037507132) (lf 3154485289)) (node (lf 1744981) (lf 138552827412566) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 105015306682418) (lf 7718199347) (lf 7718199347))) (node (node (lf 972878685320429716) (lf 837765199141748782) (lf 8117513229723985657876) (lf 972878685320429716)) (node (lf 7010591510958326464662) (lf 131952670539816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885015) (lf 860277697908342792) (lf 16711885015) (lf 16711885015)) (node (lf 8658067549) (lf 108864469827654) (lf 8658067549) (lf 8658067549))) (node (node (lf 4362346525) (lf 1135023667417153620) (lf 7969930278730879074340) (lf 4362346525)) (node (lf 1135011022429847708) (lf 9297978763947629002798) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1827031) (lf 120952655151116) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 74773770108936) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 6789149491433807593480) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 6198808649475800924176) (lf 7231925408891845099558) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 131953073193006) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 909808494965243924) (lf 942183) (lf 942183))) (node (node (lf 5033271307) (lf 3195219) (lf 882796790993436684) (lf 5033271307)) (node (lf 102816082649227) (lf 138548129792016) (lf 936846586007912498) (lf 102816082649227)) (node (lf 8781650092566125265038) (lf 14630469696) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250155) (lf 990896932522786854) (lf 16846250155) (lf 16846250155))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 6936723450620822208532) (lf 7748434236364146507923)) (node (lf 11216124835161132335144) (lf 8855392004271011168284) (lf 972880880853516348) (lf 11216124835161132335144)) (node (lf 121510599237843) (lf 9150593980134220103758) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986667575) (lf 882808887433527356) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537050976269) (lf 107214866481210) (lf 7305676355290286866468) (lf 33537050976269)) (node (lf 136351858475176) (lf 783720897457799212) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029609626) (lf 1004418174752014344) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 972891881539829840) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 7969822176946659196936) (lf 2483101701)) (node (lf 96218610196615) (lf 7822176171160722800656) (lf 846767996659007526) (lf 96218610196615)) (node (lf 12027664488512300269574) (lf 8265123225404600696878) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925315) (lf 122605479493652) (lf 1925315) (lf 1925315))) (node (node (lf 9887652997286160605188) (lf 3244381) (lf 891813885987192844) (lf 9887652997286160605188)) (node (lf 4094009381) (lf 8855419019271705673744) (lf 882806689014251576) (lf 4094009381)) (node (lf 15101206673) (lf 1080981565829988416) (lf 15101206673) (lf 15101206673)) (node (lf 16175194319) (lf 1004413778987139114) (lf 16175194319) (lf 16175194319))) (node (node (lf 5838921751) (lf 878294296783290396) (lf 6936804515414115024916) (lf 5838921751)) (node (lf 3825623077) (lf 9150359772062875484200) (lf 972885278900027460) (lf 3825623077)) (node (lf 48934106587207) (lf 9298276022413756923988) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121032761) (lf 909834883244310596) (lf 8121032761) (lf 8121032761))) (node (node (lf 846764701413228692) (lf 136352529055808) (lf 7674674287159932289060) (lf 846764701413228692)) (node (lf 9224227824150620029098) (lf 117659287601196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492372788973043740) (lf 91265840758796) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067577) (lf 115455701016658) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 8117504215927661133832) (lf 1006706695)) (node (lf 2751782921) (lf 9150368766067990708240) (lf 990883184466690086) (lf 2751782921)) (node (lf 14698537163) (lf 1135007169977516086) (lf 14698537163) (lf 14698537163)) (node (lf 15369543845) (lf 909832139095752740) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892968591) (lf 3309923) (lf 936856480001851404) (lf 13892968591)) (node (lf 1433647) (lf 8855193845887406506012) (lf 8117513249515194957880) (lf 1433647)) (node (lf 118211795902611) (lf 136353267253326) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584161873) (lf 1004410480989077554) (lf 7584161873) (lf 7584161873))) (node (node (lf 10805747849) (lf 13087604776) (lf 846758100785922068) (lf 10805747849)) (node (lf 1499191) (lf 8855274917277769089064) (lf 972891875969794128) (lf 1499191)) (node (lf 9076798001593970114710) (lf 9298276037806919712880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 122608700719172) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826977) (lf 16913031292) (lf 7969876235535350530084) (lf 1826977)) (node (lf 35738221912093) (lf 9298140892434703007788) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980353237) (lf 108858027065356) (lf 16980353237) (lf 16980353237)) (node (lf 1157563659344281824) (lf 120953527591004) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1122313) (lf 3211591) (lf 990873288056143884) (lf 1122313)) (node (lf 92919941079177) (lf 9297996761853464100880) (lf 972870985248866346) (lf 92919941079177)) (node (lf 61028331806795) (lf 1008908577555349562) (lf 61028331806795) (lf 61028331806795)) (node (lf 13282196226605860044900) (lf 90167202013220) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 936836693155233928) (lf 3482023) (lf 120953259130892) (lf 936836693155233928)) (node (lf 4362461225) (lf 927827290380304412) (lf 7969885255928744820796) (lf 4362461225)) (node (lf 48933972369429) (lf 138553095848026) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315699) (lf 860290895269298232) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 107214061174830) (lf 990873288862040084) (lf 1269787)) (node (lf 9076653868811560468630) (lf 8265096200508301541416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 1004396184519131144) (lf 16711950553) (lf 16711950553)) (node (lf 68726792364093) (lf 1004417079669555274) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6510092321) (lf 1080981571400237142) (lf 7969939285930133831716) (lf 6510092321)) (node (lf 532543) (lf 8264979110216524578862) (lf 532543) (lf 532543)) (node (lf 106390194929471084095537232) (lf 14966128652) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3178765) (lf 6567707497755597504520) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90117) (lf 3326221) (lf 8117233999950018412552) (lf 90117)) (node (lf 1843361) (lf 1117012562409111587) (lf 972867686445547556) (lf 1843361)) (node (lf 1564855) (lf 927837185984954414) (lf 1564855) (lf 1564855)) (node (lf 123709890961617) (lf 738671709124853780) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1188972292932182022) (lf 3244363) (lf 801730896981164044) (lf 1188972292932182022)) (node (lf 92919873962120) (lf 1008885487811166224) (lf 7674674294856513683506) (lf 92919873962120)) (node (lf 100949364644900102929432590) (lf 131953878499386) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13282196226605860028456) (lf 1004400584578973734) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5570224147) (lf 3252619) (lf 6789140490831622602772) (lf 5570224147)) (node (lf 7583686673) (lf 113260167282716) (lf 8117477222917199183932) (lf 7583686673)) (node (lf 46734814781461) (lf 138554572243056) (lf 46734814781461) (lf 46734814781461)) (node (lf 942165) (lf 1004417078461595704) (lf 942165) (lf 942165))) (node (node (lf 10537361555) (lf 1008913530592428078) (lf 6936723459416915230756) (lf 10537361555)) (node (lf 35737953558569) (lf 8855401018067335692328) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626072694859) (lf 882810539452432392) (lf 67626072694859) (lf 67626072694859)) (node (lf 140754468946108) (lf 1004421477716131914) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 1335431) (lf 3522847) (lf 8117315064743311228936) (lf 1335431)) (node (lf 1026915284316102818) (lf 85771570872336) (lf 7674674288259443916838) (lf 1026915284316102818)) (node (lf 1459221259480481796) (lf 7896161322331974303790) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 106994141370981130044981282) (lf 972882532805312532) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624369291) (lf 3424599) (lf 91266713174028) (lf 13624369291)) (node (lf 8633913990596238000266) (lf 8043735258429244735504) (lf 7453331383668640809016) (lf 8633913990596238000266)) (node (lf 62127843434513) (lf 954876376337989696) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788193594314408036) (lf 105014501408806) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537312403) (lf 878294295977984016) (lf 747678908983590932) (lf 10537312403)) (node (lf 3959873587) (lf 8265123215508996046876) (lf 7969885260326791331908) (lf 3959873587)) (node (lf 117112149942421) (lf 9150548947436481200212) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 1004413780195098684) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280084) (lf 1135014320964337722) (lf 7305712384087305895972) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665770) (lf 8855256905078282829868) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555816989) (lf 122604674154504) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 114362027933776) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483200005) (lf 3211569) (lf 846751503716155400) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 6420241635954756255760) (lf 882796793409601574) (lf 6715398561535624495238)) (node (lf 1035945575865442498) (lf 9150666020136072118318) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876069) (lf 860285396368900132) (lf 1876069) (lf 1876069))) (node (node (lf 5301723147) (lf 3375457) (lf 990893079265738764) (lf 5301723147)) (node (lf 7315234829) (lf 9298167898639304491024) (lf 7748542339243313807416) (lf 7315234829)) (node (lf 47834460741651) (lf 1080987063388209216) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040911023) (lf 1004421475568648234) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159251) (lf 927848736091652124) (lf 7969822183543728963604) (lf 12282159251)) (node (lf 417829) (lf 8264925063722461151272) (lf 8117504250012521594950) (lf 417829)) (node (lf 47834326425623) (lf 9150593984532266614870) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754200477912) (lf 945863680263340100) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 990895282853224596) (lf 14362001443) (lf 828752498637864996) (lf 990895282853224596)) (node (lf 4362575931) (lf 138550008840236) (lf 4362575931) (lf 4362575931)) (node (lf 14832853205) (lf 97862910623756) (lf 14832853205) (lf 14832853205)) (node (lf 8658034785) (lf 990910671653404760) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 972852293282758664) (lf 4765048839)) (node (lf 3825541157) (lf 7896026197850478526480) (lf 7674674290458467172394) (lf 3825541157)) (node (lf 14027415749) (lf 9150539923744552026166) (lf 14027415749) (lf 14027415749)) (node (lf 7047274567) (lf 945846088077295652) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361882121) (lf 3260777) (lf 972888576092618764) (lf 44531361882121)) (node (lf 131403384971431) (lf 6862972507520915324956) (lf 990893080071340088) (lf 131403384971431)) (node (lf 120410953375891) (lf 131955623329876) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541456) (lf 1004413779524010034) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14564139157) (lf 13087637548) (lf 882786897804951572) (lf 14564139157)) (node (lf 93696104730988573316399126) (lf 1080956277062369320) (lf 990907373722501202) (lf 93696104730988573316399126)) (node (lf 66526963769429) (lf 122608834625599) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846315739) (lf 1004418178912763974) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237135) (lf 963886881576763476) (lf 8117459195324550135844) (lf 1237135)) (node (lf 103916399599773) (lf 6863008546213539004462) (lf 103916399599773) (lf 103916399599773)) (node (lf 1826911) (lf 114355585286156) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 666607512983797768) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 6789140484234552836104) (lf 90119)) (node (lf 352291) (lf 1117015865977405536) (lf 6789167522324991524902) (lf 352291)) (node (lf 1597507) (lf 1080959575597252654) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 1004396185324437524) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9731907717) (lf 3359055) (lf 936838887815544844) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 113259361976336) (lf 828760195219259442) (lf 90068884478223274941366282)) (node (lf 131405666967751) (lf 9150566947541339553850) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315742763) (lf 1004406082137194534) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 3219847) (lf 7748371182666264117268) (lf 12013707411)) (node (lf 4362444817) (lf 123155772080156) (lf 8117504244514963456060) (lf 4362444817)) (node (lf 5973385285) (lf 8265096221399022469198) (lf 5973385285) (lf 5973385285)) (node (lf 991317) (lf 1004423675531460664) (lf 991317) (lf 991317))) (node (node (lf 12550627475) (lf 13087719478) (lf 7674593222366639472676) (lf 12550627475)) (node (lf 8120705081) (lf 9298140890235679752232) (lf 8120705081) (lf 8120705081)) (node (lf 138003542139091) (lf 1004411577682149384) (lf 138003542139091) (lf 138003542139091)) (node (lf 140754468700348) (lf 111057654505546) (lf 140754468700348) (lf 140754468700348)))) (node (node (node (lf 1597579) (lf 3260709) (lf 7969759126551875895304) (lf 1597579)) (node (lf 1368103) (lf 9150287701274697891856) (lf 828753598149492774) (lf 1368103)) (node (lf 14295801989) (lf 9150539919346505515054) (lf 14295801989) (lf 14295801989)) (node (lf 1876163) (lf 990873288258060308) (lf 1876163) (lf 1876163))) (node (node (lf 15944059559941) (lf 3293529) (lf 972870983906312204) (lf 15944059559941)) (node (lf 4094009387) (lf 9298113855443775946768) (lf 846777891995222072) (lf 4094009387)) (node (lf 1513271052884099088) (lf 1117005965339246656) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13429788191944845590572) (lf 1004403883382341674) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14295408773) (lf 954870333050617872) (lf 6789203541226405904404) (lf 14295408773)) (node (lf 133602945163411) (lf 9298275991627431346204) (lf 936856481880997956) (lf 133602945163411)) (node (lf 121510330671253) (lf 9150566961834990714964) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 972880879981101116) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914386186389) (lf 116553870237760) (lf 8117369123332002562084) (lf 103914386186389)) (node (lf 103916399648923) (lf 11543248940) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057749) (lf 105013292728332) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023647) (lf 114356457824336) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 7969876220142187741192) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 9150359758868735950864) (lf 7748569350945473429542) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 12214337590) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258149) (lf 1004406082002976804) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956871) (lf 3490145) (lf 891816085010481164) (lf 9731956871)) (node (lf 59927477723149) (lf 6862945485923151052828) (lf 909828287046959160) (lf 59927477723149)) (node (lf 63228026183699) (lf 1135039055815114816) (lf 63228026183699) (lf 63228026183699)) (node (lf 62129856946281) (lf 122606955855914) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429905047) (lf 1008913529384468508) (lf 7231970434992514236436) (lf 14429905047)) (node (lf 466981) (lf 100066832859176) (lf 972888577166475338) (lf 466981)) (node (lf 119311441748167) (lf 9150593986731289870426) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315055288) (lf 990899676537126980) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 221207) (lf 15033172003) (lf 7969840206738331500580) (lf 221207)) (node (lf 4094124061) (lf 9298113870836938735660) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 122607894986764) (lf 14832853149) (lf 14832853149)) (node (lf 8657838145) (lf 122610042863704) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 738671705165299724) (lf 13355786375)) (node (lf 57728185999397) (lf 9297978747454954586128) (lf 828755796904312874) (lf 57728185999397)) (node (lf 120960239354052) (lf 8855446061760190873654) (lf 120960239354052) (lf 120960239354052)) (node (lf 16040911015) (lf 1004421475165995044) (lf 16040911015) (lf 16040911015))) (node (node (lf 82209907356971112272592904) (lf 3195245) (lf 114356189265932) (lf 82209907356971112272592904)) (node (lf 1071961176664260750) (lf 9150368772665060474908) (lf 7674728343549600366652) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 123159664394326) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 942163) (lf 990896933328093234) (lf 942163) (lf 942163))) (node (node (lf 14564139145) (lf 1080958476085461027) (lf 936830093333495828) (lf 14564139145)) (node (lf 135802102669479) (lf 116559507521576) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043093) (lf 74773166129160) (lf 136903762043093) (lf 136903762043093)) (node (lf 9298289549712696230074) (lf 108864469794886) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826959) (lf 1080980466318344227) (lf 7969903257133114802212) (lf 1826959)) (node (lf 103916332482716) (lf 8264961095818015064110) (lf 103916332482716) (lf 103916332482716)) (node (lf 778319) (lf 118760074313740) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 846751500762972168) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 738665112659066888) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 1117024662070427760) (lf 7969759143044550311974) (lf 1400995)) (node (lf 680003) (lf 116559910174766) (lf 680003) (lf 680003)) (node (lf 843877) (lf 882786897200971796) (lf 843877) (lf 843877))) (node (node (lf 756683911430455428) (lf 3211601) (lf 90167201529868) (lf 756683911430455428)) (node (lf 129204361732267) (lf 123154966773776) (lf 882803390479368242) (lf 129204361732267)) (node (lf 8781650092566125297862) (lf 13825065024) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 1004417077253636134) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013756563) (lf 3359103) (lf 738671709997269012) (lf 12013756563)) (node (lf 7583834153) (lf 7896134290838605381660) (lf 945859283089244220) (lf 7583834153)) (node (lf 51132995510293) (lf 9298122896727891165262) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 105015709368376) (lf 2023543) (lf 2023543))) (node (node (lf 14698373275) (lf 981891933365026870) (lf 747687705076613156) (lf 14698373275)) (node (lf 136901614297257) (lf 9298275998224501112872) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029675210) (lf 936853734980976648) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 909375) (lf 122609103372362) (lf 909375) (lf 909375)))) (node (node (node (lf 1089541) (lf 3211559) (lf 6936804508817045258248) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 6862945479326081286160) (lf 7969840207837843128358) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 8855401021365870575662) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892547) (lf 122605479460884) (lf 1892547) (lf 1892547))) (node (node (lf 9887652990688889487364) (lf 3490139) (lf 97863514603532) (lf 9887652990688889487364)) (node (lf 59926403964965) (lf 9150548910053085855760) (lf 7748515317645549535288) (lf 59926403964965)) (node (lf 132506252353743) (lf 1135023662652096576) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 1004410480452206634) (lf 7449731119) (lf 7449731119))) (node (node (lf 5838659603) (lf 1080971122617221136) (lf 7969795161945964691476) (lf 5838659603)) (node (lf 1089971177395601554) (lf 774711499179786280) (lf 945863681135755332) (lf 1089971177395601554)) (node (lf 990909030104334484) (lf 9298167936022699835476) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8658034793) (lf 891820484734795844) (lf 8658034793) (lf 8658034793))) (node (node (lf 121506840682645) (lf 119859854393408) (lf 7231952429390097743908) (lf 121506840682645)) (node (lf 102816351084699) (lf 1116987273641459756) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492374438441861204) (lf 90166329114636) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1827007) (lf 1004421478253002834) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 7969885227341442498568) (lf 13221798021)) (node (lf 22542605918217) (lf 7895990169053459496976) (lf 936839989206581286) (lf 22542605918217)) (node (lf 12175256455500754599946) (lf 1008906378532094006) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 827461) (lf 891817740586237988) (lf 827461) (lf 827461))) (node (node (lf 13892706443) (lf 3195235) (lf 990895278289027084) (lf 13892706443)) (node (lf 12617883818) (lf 7895963154052764991516) (lf 936849884542795832) (lf 12617883818)) (node (lf 102158438020455122562727954) (lf 119860592590926) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722695761) (lf 1004403883919212594) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416376969) (lf 878301994170105896) (lf 7748479269057321205780) (lf 12416376969)) (node (lf 499733) (lf 837761893963087912) (lf 945870277937086544) (lf 499733)) (node (lf 8191327264458147414166) (lf 9150666047623862812768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615675) (lf 122608700686404) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319063) (lf 16643981347) (lf 7305793448880598712356) (lf 1319063)) (node (lf 4362575917) (lf 8265123224305089069100) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 107758515421196) (lf 16980386013) (lf 16980386013)) (node (lf 17249018097) (lf 120959097700444) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 936830091722391564) (lf 13355901063)) (node (lf 7046766601) (lf 8264979093723850162192) (lf 7969930282029413957674) (lf 7046766601)) (node (lf 14765654212) (lf 927843783054721082) (lf 14765654212) (lf 14765654212)) (node (lf 66528037642343) (lf 90166933577764) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 936836693155233928) (lf 3342701) (lf 990910671452045324) (lf 936836693155233928)) (node (lf 4362461229) (lf 8855274910680699322396) (lf 7453376421863937851452) (lf 4362461229)) (node (lf 51133264076883) (lf 123159932829786) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880275) (lf 122607492726834) (lf 16577880275) (lf 16577880275))) (node (node (lf 972878684649324680) (lf 878304193596047406) (lf 945837292588253204) (lf 972878684649324680)) (node (lf 9076653869361651925158) (lf 136350717116456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 1004392885984198664) (lf 136904298930389) (lf 136904298930389)) (node (lf 8389501021) (lf 108858899685446) (lf 8389501021) (lf 8389501021))) (node (node (lf 6509830173) (lf 981902379597906006) (lf 8117504231320823922724) (lf 6509830173)) (node (lf 1135011022429847708) (lf 837765192497971246) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1827023) (lf 122610311200780) (lf 1827023) (lf 1827023)) (node (lf 3227913) (lf 74774038544392) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 6936723444023752441864) (lf 1335429)) (node (lf 95119098552453) (lf 6420169578360718196752) (lf 801732000116785190) (lf 95119098552453)) (node (lf 1728707) (lf 136351119769646) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 1004413777510744084) (lf 942187) (lf 942187))) (node (node (lf 5033517067) (lf 3227987) (lf 891803990382395404) (lf 5033517067)) (node (lf 129205167055019) (lf 7896134284241535614992) (lf 936846586276347954) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 15033172032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15772246187) (lf 990883183862710310) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 3506559) (lf 7231871355800711905300) (lf 1220629)) (node (lf 11216124825265393434640) (lf 9150539909450900865052) (lf 990895279094595644) (lf 11216124825265393434640)) (node (lf 119311307530437) (lf 9298167932724164952142) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130803) (lf 1004410481660166204) (lf 16712130803) (lf 16712130803))) (node (node (lf 51129237020685) (lf 13087752250) (lf 7748398213060121411620) (lf 51129237020685)) (node (lf 1531963) (lf 95669054717996) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 990866691188293640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 972891875097378896) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 828737105206640648) (lf 4630585349)) (node (lf 127005338443943) (lf 8043537100045640073232) (lf 7305793449980110340134) (lf 127005338443943)) (node (lf 12027736546106338197510) (lf 9298140893534214635566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925283) (lf 860278799299035172) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3277149) (lf 909828284765110284) (lf 1171471)) (node (lf 3020201997) (lf 9150566924451595370512) (lf 882806689282687032) (lf 3020201997)) (node (lf 16174948497) (lf 1117010363385823296) (lf 16174948497) (lf 16174948497)) (node (lf 16175194287) (lf 936842187357421610) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237139) (lf 878296495806578716) (lf 7231952420594004721684) (lf 1237139)) (node (lf 466995) (lf 783718698434543656) (lf 990899677141106756) (lf 466995)) (node (lf 65426915254355) (lf 8265123247394833252438) (lf 65426915254355) (lf 65426915254355)) (node (lf 8120901689) (lf 1004413780731969604) (lf 8120901689) (lf 8120901689))) (node (node (lf 990879889489084564) (lf 138551552344128) (lf 7748461263454904713252) (lf 990879889489084564)) (node (lf 9224227824150620029082) (lf 119858310889516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441811996) (lf 122606686879756) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658067569) (lf 122609640210514) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1543577607) (lf 3522875) (lf 936823496263729160) (lf 1543577607)) (node (lf 7046766631) (lf 9297942718657935556624) (lf 91266713714726) (lf 7046766631)) (node (lf 15772278987) (lf 116560447045686) (lf 15772278987) (lf 15772278987)) (node (lf 15369535652) (lf 909817291058266148) (lf 15369535652) (lf 15369535652))) (node (node (lf 7600842263877932630150) (lf 3342691) (lf 972885277557686284) (lf 7600842263877932630150)) (node (lf 3154468903) (lf 94568469331996) (lf 945857084065988664) (lf 3154468903)) (node (lf 133605361361107) (lf 138552290541646) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991999184976) (lf 891817741525762098) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12416458901) (lf 963877533915988008) (lf 846758101054357524) (lf 12416458901)) (node (lf 31339772796967) (lf 11274813480) (lf 990906274210873424) (lf 31339772796967)) (node (lf 1777753) (lf 122605479125012) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 909835989198389318) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269911) (lf 954876383787122766) (lf 882795693897973796) (lf 1269911)) (node (lf 68723839311901) (lf 8855446056262632734764) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832803997) (lf 122608834625548) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 122610311331932) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061023700435124228) (lf 3260743) (lf 81370839941132) (lf 9740061023700435124228)) (node (lf 101716168335497) (lf 9664200720) (lf 6936804531906789441586) (lf 101716168335497)) (node (lf 44535523139599) (lf 1080966172667019322) (lf 44535523139599) (lf 44535523139599)) (node (lf 108807751488355205487820840) (lf 122606553235492) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 114359947894920) (lf 3178869) (lf 120953527566348) (lf 114359947894920)) (node (lf 3154452497) (lf 981870486714056732) (lf 8117459208518689669180) (lf 3154452497)) (node (lf 51132995625029) (lf 131956428636256) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 1004406083345154104) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946378259) (lf 13087653934) (lf 990873289130475540) (lf 1946378259)) (node (lf 1515577) (lf 8855392010868080934952) (lf 1515577) (lf 1515577)) (node (lf 1117015867454570708) (lf 860285394489851912) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 114852675792889672121417788) (lf 945866978798223434) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319069) (lf 1117010363385823267) (lf 8117513238520078680100) (lf 1319069)) (node (lf 516155) (lf 8855274920576303972398) (lf 516155) (lf 516155)) (node (lf 106389051217826615441096736) (lf 12818677772) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195149) (lf 6789068426640514777096) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 666607518621007880) (lf 155653)) (node (lf 15100813457) (lf 1117012567442522202) (lf 972867686713983012) (lf 15100813457)) (node (lf 1564847) (lf 954858784151830574) (lf 1564847) (lf 1564847)) (node (lf 141302345441489) (lf 1004392886789505044) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1188972292932182020) (lf 3260747) (lf 828752495148040204) (lf 1188972292932182020)) (node (lf 101166412513416) (lf 1080943082922835984) (lf 7748461271151486107698) (lf 101166412513416)) (node (lf 100949364644899552838074382) (lf 136351925076026) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1925227) (lf 860288695038050342) (lf 1925227) (lf 1925227))) (node (node (lf 5570256915) (lf 3424633) (lf 6936714443421567451156) (lf 5570256915)) (node (lf 4362444841) (lf 116558702215196) (lf 909830485801779260) (lf 4362444841)) (node (lf 5704933397) (lf 138555109113976) (lf 5704933397) (lf 5704933397)) (node (lf 8389599317) (lf 1004418177973239864) (lf 8389599317) (lf 8389599317))) (node (node (lf 10537361547) (lf 1080971124630487086) (lf 7231871364596804927524) (lf 10537361547)) (node (lf 66524816023607) (lf 9150548923247225389096) (lf 66524816023607) (lf 66524816023607)) (node (lf 50033349713947) (lf 882780300131205128) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606779068) (lf 990902975072010314) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1597575) (lf 3178789) (lf 747672311913824264) (lf 1597575)) (node (lf 8412490009117514285188) (lf 7895909104260166680592) (lf 7969822193439333613606) (lf 8412490009117514285188)) (node (lf 11953940565910645915652) (lf 8043735274921919152174) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892581) (lf 972858889748545556) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 3490135) (lf 828755793682972684) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 8265096187314162008080) (lf 7674692312553558081592) (lf 8633913991695749628042)) (node (lf 62128917192721) (lf 963883575726948416) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016824881924623630630956) (lf 122606687453222) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14295408787) (lf 878297594512916496) (lf 747678909252026388) (lf 14295408787)) (node (lf 63225878470707) (lf 9298140883638609985564) (lf 891820485607211076) (lf 63225878470707)) (node (lf 121510599237829) (lf 9298122900026426048596) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577880247) (lf 936852082962071612) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280076) (lf 1597504) (lf 7674647265562168016932) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 9150404810258172526636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 105012488142856) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056415) (lf 114356189388880) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630683653) (lf 3244337) (lf 846751503984590856) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 774698305040252944) (lf 882796793678037030) (lf 8486322024707362447522)) (node (lf 963883583311200390) (lf 9298239972726016966702) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315726437) (lf 1004400584444756004) (lf 7315726437) (lf 7315726437))) (node (node (lf 5301723143) (lf 3408225) (lf 101162049536012) (lf 5301723143)) (node (lf 33538124849165) (lf 9150666003643397701648) (lf 7969903268128231079992) (lf 33538124849165)) (node (lf 63228026200147) (lf 1117015860944044096) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040714415) (lf 990885382885965866) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429642899) (lf 954870333855924252) (lf 8117396136133673811988) (lf 14429642899)) (node (lf 417813) (lf 8855220874082240544808) (lf 972886378143219782) (lf 417813)) (node (lf 103367511432038939215151174) (lf 9298167937122211463254) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754200477880) (lf 1004418178778546244) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 270363) (lf 14362632278) (lf 7231970443788607258660) (lf 270363)) (node (lf 35738222026797) (lf 8265096202707324796972) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766869) (lf 122607492284428) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034753) (lf 1004423677678944344) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 972852293551194120) (lf 9597689991)) (node (lf 2751766537) (lf 8264961079325340647440) (lf 7748461266753439596586) (lf 2751766537)) (node (lf 14832771275) (lf 9298113876334496874550) (lf 14832771275) (lf 14832771275)) (node (lf 7047274535) (lf 1004418176631062564) (lf 7047274535) (lf 7047274535))) (node (node (lf 2214731789) (lf 3309929) (lf 111057654333452) (lf 2214731789)) (node (lf 131403384971407) (lf 783712101364776988) (lf 990893080339775544) (lf 131403384971407)) (node (lf 133605092909203) (lf 136353669906516) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541456) (lf 936853737799548978) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12416458889) (lf 981891932693938220) (lf 882786898073387028) (lf 12416458889)) (node (lf 101717107957927) (lf 1116985074618204200) (lf 118754504409176) (lf 101717107957927)) (node (lf 12691900407449987498068) (lf 122610042732607) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16846315707) (lf 1004421477447696454) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564823) (lf 981901280086278228) (lf 891802893152731172) (lf 1564823)) (node (lf 139100906021037) (lf 819750793988456494) (lf 139100906021037) (lf 139100906021037)) (node (lf 794719) (lf 122609505796108) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 738665108095467528) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 7674584199774221926408) (lf 155655)) (node (lf 417827) (lf 1135030262339436640) (lf 7231889380094826070054) (lf 417827)) (node (lf 565315) (lf 1116988373153087534) (lf 565315) (lf 565315)) (node (lf 9445746397716005191840) (lf 1004400583371014164) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 92918464454789) (lf 3457359) (lf 945846087204503564) (lf 92918464454789)) (node (lf 90068884532266470469812234) (lf 116557896908816) (lf 7674692309255023198258) (lf 90068884532266470469812234)) (node (lf 131405666967695) (lf 9298140900131284402234) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960523) (lf 1004410480183771174) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161191059) (lf 3391869) (lf 7969732111551181389844) (lf 14161191059)) (node (lf 7583834157) (lf 131951865233436) (lf 936852083566051388) (lf 7583834157)) (node (lf 48933972254741) (lf 9298113889528636407886) (lf 48933972254741) (lf 48933972254741)) (node (lf 1024101) (lf 105015709335608) (lf 1024101) (lf 1024101))) (node (node (lf 14698111123) (lf 927848737836482614) (lf 7748380198661611896868) (lf 14698111123)) (node (lf 8120639529) (lf 9150593959243499175976) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439131) (lf 909832137216704520) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007735) (lf 122609103339594) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335443) (lf 3309861) (lf 765686710423339016) (lf 1335443)) (node (lf 56628003266567) (lf 9297861653864642740240) (lf 7231970444888118886438) (lf 56628003266567)) (node (lf 15369543813) (lf 9298113871936450363438) (lf 15369543813) (lf 15369543813)) (node (lf 1876131) (lf 1004423673115541524) (lf 1876131) (lf 1876131))) (node (node (lf 24740957921293) (lf 3342681) (lf 93465468026892) (lf 24740957921293)) (node (lf 3020251149) (lf 8043744265628499492880) (lf 846777892263657528) (lf 3020251149)) (node (lf 15101206735) (lf 963886874261880896) (lf 15101206735) (lf 15101206735)) (node (lf 13429788193594314358828) (lf 1004406082405629994) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 117108525670533) (lf 963877532305375248) (lf 6936777493816350752788) (lf 117108525670533)) (node (lf 133603213598867) (lf 6420241649148895789096) (lf 7969939303522319876164) (lf 133603213598867)) (node (lf 990910679573217476) (lf 9298140914424935563348) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9150697582724241866934) (lf 990895278490615868) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506572230805) (lf 117653516058659) (lf 801730900605157412) (lf 121506572230805)) (node (lf 103916399583387) (lf 954857684640202796) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767837) (lf 81370235961356) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023615) (lf 122609506025552) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 8117450172732132589576) (lf 13221568645)) (node (lf 1384489) (lf 783705504295010320) (lf 7969930279830390702118) (lf 1384489)) (node (lf 1663051) (lf 927841584031465526) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 882810541331480612) (lf 893029) (lf 893029))) (node (node (lf 11745239183) (lf 3514795) (lf 936852081955274764) (lf 11745239183)) (node (lf 103915460059301) (lf 756690503600504860) (lf 7748569360841078079544) (lf 103915460059301)) (node (lf 102158438020456222141603906) (lf 1135043453861691456) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129856913489) (lf 105014769844266) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659209) (lf 1116999920441557020) (lf 7305757411287486660628) (lf 10134659209)) (node (lf 466965) (lf 7822239234749645635624) (lf 972888577434910794) (lf 466965)) (node (lf 135804250415315) (lf 9298167939321234718810) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754200232120) (lf 1004423676336767044) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 188431) (lf 15033720928) (lf 8117414159328276348964) (lf 188431)) (node (lf 8389107771) (lf 8043744281021662281772) (lf 8389107771) (lf 8389107771)) (node (lf 15101305045) (lf 103360468844556) (lf 15101305045) (lf 15101305045)) (node (lf 17249050873) (lf 118760074477656) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 747678904554258444) (lf 11208351879)) (node (lf 57727112224777) (lf 837748699823554576) (lf 846770195682263082) (lf 57727112224777)) (node (lf 13960298692) (lf 9150593966940080570422) (lf 13960298692) (lf 13960298692)) (node (lf 16577781959) (lf 990882084351082532) (lf 16577781959) (lf 16577781959))) (node (node (lf 114908697059465) (lf 3244397) (lf 114356457701388) (lf 114908697059465)) (node (lf 1071961176664227982) (lf 9297942725255005323292) (lf 7748515319844572790844) (lf 1071961176664227982)) (node (lf 8929206032956583854226) (lf 131955757547606) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 942131) (lf 990889780932476978) (lf 942131) (lf 942131))) (node (node (lf 828750302433935496) (lf 1116999921515298860) (lf 936830093601931284) (lf 828750302433935496)) (node (lf 100617327796375) (lf 117659019165736) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384981) (lf 122604673400840) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 108858631249990) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627507527822) (lf 1080980471888609364) (lf 909817291662245924) (lf 8191210140627507527822)) (node (lf 138551150198956) (lf 8855256906177794457646) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843423) (lf 118753631862796) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 972852292208394248) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 6272640657369000624136) (lf 1106053)) (node (lf 1466531) (lf 1135043453861691459) (lf 765703203097755686) (lf 1466531)) (node (lf 1614019) (lf 117659421818926) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 1004410478975811604) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3244369) (lf 828753594659684364) (lf 1138699)) (node (lf 102815948431499) (lf 131951059927056) (lf 882803390747803698) (lf 102815948431499)) (node (lf 8191291231262545068174) (lf 14227767360) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943787) (lf 1004418176765280294) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161240211) (lf 3383707) (lf 6272640663966070390804) (lf 14161240211)) (node (lf 7583637521) (lf 8043735265026314502172) (lf 8117540273311982485564) (lf 7583637521)) (node (lf 6241820693) (lf 8265123242996786741326) (lf 6241820693) (lf 6241820693)) (node (lf 8121147479) (lf 122607895412792) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618171440365453450) (lf 1116999922186387510) (lf 747687705345048612) (lf 8043618171440365453450)) (node (lf 16711622839) (lf 6715398563727063498796) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 936823495659749384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138689183988937637950) (lf 945870277333106768) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 872488965) (lf 3227943) (lf 7231952413996934955016) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 756683906530738192) (lf 8117414160427787976742) (lf 88859811120685952352403462)) (node (lf 47834057990151) (lf 9150548926545760272430) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892515) (lf 105013293449236) (lf 1892515) (lf 1892515))) (node (node (lf 9887652997286160605194) (lf 3539291) (lf 846777889042399244) (lf 9887652997286160605194)) (node (lf 59927477723179) (lf 9298122862643030704144) (lf 7969876246530466807864) (lf 59927477723179)) (node (lf 132505178595473) (lf 981902372551442496) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194347) (lf 891817740988891178) (lf 16175194347) (lf 16175194347))) (node (node (lf 3691175943) (lf 1116999919636250640) (lf 801722104512135188) (lf 3691175943)) (node (lf 1089973376418857106) (lf 94569274638376) (lf 8117540277710028996676) (lf 1089973376418857106)) (node (lf 990910679573102740) (lf 9150666041026793046100) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8658034777) (lf 1004411581708681284) (lf 8658034777) (lf 8658034777))) (node (node (lf 121508719763613) (lf 123158389325888) (lf 7305739405685070168100) (lf 121508719763613)) (node (lf 138001260109979) (lf 113261241024556) (lf 138001260109979) (lf 138001260109979)) (node (lf 12839366271999406669852) (lf 122606552645644) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445859000902036996286) (lf 990907373118521426) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 882795696851320965) (lf 3391803) (lf 7969903241739952013320) (lf 882795696851320965)) (node (lf 57727112241189) (lf 8264925050528321617936) (lf 972868785957175334) (lf 57727112241189)) (node (lf 12175328513094792527882) (lf 1080963973643763766) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 827429) (lf 891802892548751396) (lf 827429) (lf 827429))) (node (node (lf 11745222791) (lf 3228003) (lf 103361072824332) (lf 11745222791)) (node (lf 103365704237220) (lf 8043537106642709839900) (lf 936849884811231288) (lf 103365704237220)) (node (lf 120410953392339) (lf 123159127523406) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584194665) (lf 1004406082942500914) (lf 7584194665) (lf 7584194665))) (node (node (lf 14563860617) (lf 107213658521640) (lf 7969840197942238478356) (lf 14563860617)) (node (lf 303125) (lf 102265856147496) (lf 8117540284307098763344) (lf 303125)) (node (lf 9076798002144061571222) (lf 9298240000213807661152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255332443) (lf 107764958199876) (lf 8255332443) (lf 8255332443))) (node (node (lf 1319055) (lf 16644333688) (lf 7674728330355460833316) (lf 1319055)) (node (lf 4362575901) (lf 8855419034664868462636) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 122608700391436) (lf 15101304989) (lf 15101304989)) (node (lf 17249018081) (lf 120953259155548) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 945837291111350284) (lf 13356032135)) (node (lf 57728185999369) (lf 8855274904083629555728) (lf 8117504234619358806058) (lf 57728185999369)) (node (lf 1695823) (lf 954865381221597242) (lf 1695823) (lf 1695823)) (node (lf 62129454243881) (lf 122606553202724) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 114358941237384) (lf 3285391) (lf 118754235842572) (lf 114358941237384)) (node (lf 3154485265) (lf 9297996768450533867548) (lf 7674737350748855124028) (lf 3154485265)) (node (lf 48933972369477) (lf 131956025983066) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880243) (lf 105015306715186) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878685320429704) (lf 95661806960675) (lf 8117540251321749930004) (lf 972878685320429704)) (node (lf 9076653869361651925142) (lf 138549740404776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272277) (lf 860278797419986952) (lf 15101272277) (lf 15101272277)) (node (lf 8389500989) (lf 122608834936902) (lf 8389500989) (lf 8389500989))) (node (node (lf 4362346513) (lf 1008923977362178134) (lf 936838889426518052) (lf 4362346513)) (node (lf 138551150084252) (lf 7822257252446690033710) (lf 138551150084252) (lf 138551150084252)) (node (lf 1843297) (lf 12818645004) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 6051198663690790535176) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 7231871349203642138632) (lf 1597573)) (node (lf 125905692598437) (lf 6715317483540607893520) (lf 6936804525309719674918) (lf 125905692598437)) (node (lf 1613893) (lf 138550143057966) (lf 1613893) (lf 1613893)) (node (lf 876611) (lf 936830092729516052) (lf 876611) (lf 876611))) (node (node (lf 11476787339) (lf 3277139) (lf 936839987327189004) (lf 11476787339)) (node (lf 6862972516324592599178) (lf 8265069165716397735952) (lf 8117540267814424346674) (lf 6862972516324592599178)) (node (lf 1712209) (lf 16107044928) (lf 1712209) (lf 1712209)) (node (lf 1126030764498567338) (lf 1004423674323501094) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1946329107) (lf 3539327) (lf 7305658332095684329492) (lf 1946329107)) (node (lf 11216124835161132302352) (lf 9298113862040845713436) (lf 990895279363031100) (lf 11216124835161132302352)) (node (lf 119311307530389) (lf 9150666037728258162766) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130791) (lf 891816085010505788) (lf 16712130791) (lf 16712130791))) (node (node (lf 51131384569877) (lf 963877535123947578) (lf 765702103854563364) (lf 51131384569877)) (node (lf 33539064487979) (lf 7822203208151649861676) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 1004423672310235144) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 1004421478118785104) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 7231970428395444469768) (lf 1409392645)) (node (lf 100616656707719) (lf 8855193839290336739344) (lf 7674728331454972461094) (lf 100616656707719)) (node (lf 12027736550504384708614) (lf 8855446057362144362542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990851) (lf 1004393987374891044) (lf 1990851) (lf 1990851))) (node (node (lf 3154255887) (lf 3293533) (lf 936849882931986444) (lf 3154255887)) (node (lf 7315234853) (lf 9298140877041540218896) (lf 7453376419664914595896) (lf 7315234853)) (node (lf 1080987069898670224) (lf 1080983764853276736) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040943823) (lf 1004417077522071594) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237127) (lf 878297595318222876) (lf 7453313349478921994260) (lf 1237127)) (node (lf 4094058533) (lf 95668786282536) (lf 990899677409542212) (lf 4094058533)) (node (lf 48934106587159) (lf 9150566962934502342742) (lf 48934106587159) (lf 48934106587159)) (node (lf 70926621024345) (lf 936856481008582724) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 8117414157133615939732) (lf 13826023502) (lf 7969822192339821985828) (lf 8117414157133615939732)) (node (lf 9224227824150619963546) (lf 123156845821996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890978005) (lf 105014769303564) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067553) (lf 115455969452114) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 936823496532164616) (lf 2617319431)) (node (lf 31338833174537) (lf 819734301314039824) (lf 6936804527508742930474) (lf 31338833174537)) (node (lf 14698504331) (lf 131953610063926) (lf 14698504331) (lf 14698504331)) (node (lf 1892455) (lf 1004413778584485924) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3178857) (lf 107759387836428) (lf 1187857)) (node (lf 3154468879) (lf 8043555121041219354652) (lf 8117540271112959230008) (lf 3154468879)) (node (lf 120410819158163) (lf 117661971955796) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663541456) (lf 1004411580500721714) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14563942549) (lf 1080971124227833896) (lf 7748515297854340235284) (lf 14563942549)) (node (lf 93694038668630720082395158) (lf 954855485616947240) (lf 990906274479308880) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 122606552866852) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599019) (lf 909835982755938374) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269903) (lf 963883583041880142) (lf 882795694166409252) (lf 1269903)) (node (lf 4094009373) (lf 9298167914032467279916) (lf 4094009373) (lf 4094009373)) (node (lf 139103053717661) (lf 111063492804620) (lf 139103053717661) (lf 139103053717661)) (node (lf 3187075) (lf 12818677864) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188959098322862084) (lf 3293511) (lf 81371108376588) (lf 1188959098322862084)) (node (lf 101716168319113) (lf 954842291477413904) (lf 7231952437086679138354) (lf 101716168319113)) (node (lf 61028331806791) (lf 1116994970222854202) (lf 61028331806791) (lf 61028331806791)) (node (lf 13282160193960349040680) (lf 860280998456541222) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1204243) (lf 3228021) (lf 7248609292) (lf 1204243)) (node (lf 7583686697) (lf 1080949679992602652) (lf 891816087292264508) (lf 7583686697)) (node (lf 6241820755) (lf 136354475212896) (lf 6241820755) (lf 6241820755)) (node (lf 1126035163082014898) (lf 1004410481391730744) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3959660571) (lf 963877534318641198) (lf 81371109064724) (lf 3959660571)) (node (lf 4362543159) (lf 9150539916047970631720) (lf 4362543159) (lf 4362543159)) (node (lf 1794139) (lf 1004400582565707784) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 1004418179181199434) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10805813393) (lf 1117010368419266646) (lf 945846088681275428) (lf 10805813393)) (node (lf 516151) (lf 9150422825756193669166) (lf 516151) (lf 516151)) (node (lf 106390194929471084095537184) (lf 7248535564) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3244301) (lf 6936642379230459625480) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 6125057697579801018376) (lf 286725)) (node (lf 303139) (lf 1135026965952036954) (lf 990882084955062308) (lf 303139)) (node (lf 4362575929) (lf 963865983540789294) (lf 4362575929) (lf 4362575929)) (node (lf 123709622460577) (lf 860278798225293332) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9731907719) (lf 3293515) (lf 846766893925957644) (lf 9731907719)) (node (lf 101166412497032) (lf 1116971880478670864) (lf 7969822200036403380274) (lf 101166412497032)) (node (lf 114912858300615) (lf 138550948364346) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449976939) (lf 1004403883113906214) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3449251) (lf 7305649324896429572116) (lf 10134659219)) (node (lf 3020234769) (lf 117658213859356) (lf 7748569363040101335100) (lf 3020234769)) (node (lf 51133264076869) (lf 7896161339924160348238) (lf 51133264076869) (lf 51133264076869)) (node (lf 1024121) (lf 972882535221231672) (lf 1024121) (lf 1024121))) (node (node (lf 12550643867) (lf 1116999921649516590) (lf 7305658340891777351716) (lf 12550643867)) (node (lf 66524279136297) (lf 8265123222106065813544) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357961242) (lf 1004410478170505224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606779068) (lf 1004423676739420234) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1204363) (lf 3195173) (lf 747672312182259720) (lf 1204363)) (node (lf 1026913085091496068) (lf 8264843985735028801552) (lf 8117396146029278461990) (lf 1026913085091496068)) (node (lf 11953940565910645915652) (lf 8265096203806836424750) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925349) (lf 1004421474092253204) (lf 1925349) (lf 1925349))) (node (node (lf 909820593553129611) (lf 3211609) (lf 846770192460890124) (lf 909820593553129611)) (node (lf 1417261) (lf 8855391997673941401616) (lf 7969840217733447778360) (lf 1417261)) (node (lf 1513271053890756686) (lf 981897974504865856) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13429734148749317144620) (lf 860285396771553322) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10537312389) (lf 878304191582781456) (lf 6936741465019331723284) (lf 10537312389)) (node (lf 102816619585683) (lf 9298167905236374257692) (lf 909834884116725828) (lf 102816619585683)) (node (lf 121510599237781) (lf 8265123246295321624660) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781975) (lf 1004418178241675324) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663780156267462668) (lf 113262784528448) (lf 7748434241857140441124) (lf 85837127663780156267462668)) (node (lf 94905178124558541550600218) (lf 102266124582956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 74774039224328) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 122609505992784) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630814725) (lf 3326257) (lf 7674728314962298044424) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 94567664025616) (lf 891803992664358950) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 9298276001523035996206) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 860261) (lf 860288694903832612) (lf 860261) (lf 860261))) (node (node (lf 5301985295) (lf 3440993) (lf 101162317971468) (lf 5301985295)) (node (lf 59927477723173) (lf 9298275985030361579536) (lf 8117477220718175928376) (lf 59927477723173)) (node (lf 63228026216531) (lf 1135030259721961536) (lf 63228026216531) (lf 63228026216531)) (node (lf 8855513644349823500462) (lf 1004423674591936554) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282159239) (lf 963877533110681628) (lf 828743702276407316) (lf 12282159239)) (node (lf 499769) (lf 9150368779262130241576) (lf 972886378411655238) (lf 499769)) (node (lf 103367511432038939215151126) (lf 9150666042126304673878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315055288) (lf 972885278027612228) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 270359) (lf 14362894422) (lf 7305757420083579682852) (lf 270359)) (node (lf 35738222026781) (lf 8855392013067104190508) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733455517) (lf 105015708942348) (lf 121510733455517) (lf 121510733455517)) (node (lf 8657969249) (lf 118760074444888) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 990866691792273416) (lf 10134560903)) (node (lf 7046766629) (lf 8855256889685120040976) (lf 7969822195638356869162) (lf 7046766629)) (node (lf 14832722117) (lf 8855401025763917086774) (lf 14832722117) (lf 14832722117)) (node (lf 6912794663) (lf 972882533879054372) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435957261) (lf 3342697) (lf 972891874627551244) (lf 5435957261)) (node (lf 855780147877691534) (lf 8264925057125391384604) (lf 101162318364728) (lf 855780147877691534)) (node (lf 8929206034056162730178) (lf 138552693194836) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17181843664) (lf 936846585403932722) (lf 17181843664) (lf 17181843664))) (node (node (lf 14563942537) (lf 1008900885470511148) (lf 891794097059708948) (lf 14563942537)) (node (lf 101717107957911) (lf 1134999473396121640) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549291054346977364) (lf 14966128703) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16846250203) (lf 990900776048754758) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826967) (lf 1008922875703066708) (lf 7674755351953225105444) (lf 1826967)) (node (lf 139100906021021) (lf 7822239238048180518958) (lf 139100906021021) (lf 139100906021021)) (node (lf 778331) (lf 115455096930316) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 747672307484426248) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 7969732104954111623176) (lf 155659)) (node (lf 1351843) (lf 1135030264486920288) (lf 7305676356389798494246) (lf 1351843)) (node (lf 581699) (lf 1135002771931004974) (lf 581699) (lf 581699)) (node (lf 9445746397716005126304) (lf 1004403881905946644) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 11342520453) (lf 3490127) (lf 972867685371379724) (lf 11342520453)) (node (lf 102816082665643) (lf 117657408552976) (lf 7969840214434912895026) (lf 102816082665643)) (node (lf 131405532717255) (lf 8855446063959214129210) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255266891) (lf 1004411579695415334) (lf 8255266891) (lf 8255266891))) (node (node (lf 12013723795) (lf 3416479) (lf 8117306064141126238228) (lf 12013723795)) (node (lf 7583670289) (lf 136349911810076) (lf 936852083834486844) (lf 7583670289)) (node (lf 5973385237) (lf 8265105228598277226574) (lf 5973385237) (lf 5973385237)) (node (lf 1024085) (lf 101162049855544) (lf 1024085) (lf 1024085))) (node (node (lf 12550627467) (lf 954870335600754742) (lf 7969741127546529169444) (lf 12550627467)) (node (lf 66524816023593) (lf 9298167911833444024360) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733373595) (lf 909801897895477256) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 111063493083210) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597587) (lf 3326245) (lf 8117369107938839773192) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 6346436645261274316816) (lf 7305757421183091310630) (lf 88859811120685952419553314)) (node (lf 1026937276495052932) (lf 8043744282121173909550) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925351) (lf 105013293416468) (lf 1925351) (lf 1925351))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 93465736462348) (lf 80999653353768227677749252)) (node (lf 7315234859) (lf 8265105194513416765456) (lf 7305793459875714990136) (lf 7315234859)) (node (lf 16174948559) (lf 1080980466318344256) (lf 16174948559) (lf 16174948559)) (node (lf 1957999) (lf 882810541734133802) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 981891930814890000) (lf 7305712375291212873748) (lf 954848892909928580)) (node (lf 837769598262853778) (lf 6715389554328785485864) (lf 8117513256112264724548) (lf 837769598262853778)) (node (lf 990910679573217428) (lf 8855446078252865290324) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2039929) (lf 122608163815484) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730843) (lf 117653516083264) (lf 801730900873592868) (lf 121508719730843)) (node (lf 138001394393259) (lf 981879282807078956) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057693) (lf 122605478772748) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 972892981051457618) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 882780300735184904) (lf 11074183301)) (node (lf 2751782949) (lf 95667175669776) (lf 8117504232420335550502) (lf 2751782949)) (node (lf 58829979639883) (lf 954863182198341686) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693637) (lf 882795693293994020) (lf 7315693637) (lf 7315693637))) (node (node (lf 13892722831) (lf 3539297) (lf 945859281344233484) (lf 13892722831)) (node (lf 103365704237220) (lf 92369446043676) (lf 7969930289725995352120) (lf 103365704237220)) (node (lf 102157552558725185994768402) (lf 116562057658446) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584211049) (lf 122606955888682) (lf 7584211049) (lf 7584211049))) (node (node (lf 12416376981) (lf 1135014318951071772) (lf 7453331363877431509012) (lf 12416376981)) (node (lf 4093943829) (lf 8264961092519480180776) (lf 7969939310119389642832) (lf 4093943829)) (node (lf 135804116164807) (lf 9298239996915272777818) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 107764958167108) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614215221262) (lf 15033983072) (lf 846766896878944292) (lf 86441664369572614215221262)) (node (lf 33539064438813) (lf 8265105209906579554348) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218709) (lf 122608163454988) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050865) (lf 118754504335448) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 828743699054886924) (lf 13355835527)) (node (lf 3825541129) (lf 102264245534736) (lf 7969876238833885413418) (lf 3825541129)) (node (lf 14765654218) (lf 9150666024534118629430) (lf 14765654218) (lf 14765654218)) (node (lf 16577781927) (lf 1004423674189283364) (lf 16577781927) (lf 16577781927))) (node (node (lf 114909770817673) (lf 3260781) (lf 990907372917112844) (lf 114909770817673)) (node (lf 8781505959233624260750) (lf 819740898383806492) (lf 7969876248729490063420) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 136353804124246) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896979) (lf 1004423675128807474) (lf 7986896979) (lf 7986896979))) (node (node (lf 972865490509791368) (lf 1135014320024813612) (lf 7969939277134040809492) (lf 972865490509791368)) (node (lf 135801968418983) (lf 123156577386536) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272279) (lf 1004384089891045384) (lf 15101272279) (lf 15101272279)) (node (lf 8389615709) (lf 122608834904134) (lf 8389615709) (lf 8389615709))) (node (node (lf 2214830097) (lf 1117009263874179107) (lf 7748569349845961801764) (lf 2214830097)) (node (lf 138551150198940) (lf 9150404811357684154414) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827035) (lf 122610042732556) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 990866690986311688) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 6567788562548890320904) (lf 1138821)) (node (lf 1351717) (lf 1135043458626453624) (lf 765703203366191142) (lf 1351717)) (node (lf 1630403) (lf 123156980039726) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 1004411578487455764) (lf 876647) (lf 876647))) (node (node (lf 2885787659) (lf 3162451) (lf 846767993437601804) (lf 2885787659)) (node (lf 129205167038635) (lf 136349106503696) (lf 8117459203021131530290) (lf 129205167038635)) (node (lf 8781650092566125297806) (lf 14362001472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250187) (lf 1004421475300212774) (lf 16846250187) (lf 16846250187))) (node (node (lf 14161436819) (lf 3408255) (lf 6789149498030877360148) (lf 14161436819)) (node (lf 7583834129) (lf 8265096193911231774748) (lf 972880880585080892) (lf 7583834129)) (node (lf 5704818709) (lf 9298140911126400680014) (lf 5704818709) (lf 5704818709)) (node (lf 8121147447) (lf 882810542942093372) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 102258876825635) (lf 6936741473815424745508) (lf 1286173)) (node (lf 16711622825) (lf 6862972516317008347180) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 1004417075240370184) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 1004418179583852624) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 7674674271766769500168) (lf 1409359877)) (node (lf 100617059377319) (lf 92368640737296) (lf 846767996390572070) (lf 100617059377319)) (node (lf 12027736550504854511682) (lf 9298122879135705120814) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990891) (lf 81371108990996) (lf 1990891) (lf 1990891))) (node (node (lf 9887652997285959254020) (lf 3178845) (lf 882806686598234124) (lf 9887652997285959254020)) (node (lf 59926403964941) (lf 8265123208911926280208) (lf 8117450199120411656248) (lf 59926403964941)) (node (lf 16175079633) (lf 1008923970718318656) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 909820589593149482) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838659591) (lf 1135014318145765392) (lf 801722104780570644) (lf 5838659591)) (node (lf 8929061901273685835922) (lf 8855211866882985787432) (lf 972885278631592004) (lf 8929061901273685835922)) (node (lf 1761367) (lf 9298239993616737894484) (lf 1761367) (lf 1761367)) (node (lf 8121032793) (lf 909834889686761540) (lf 8121032793) (lf 8121032793))) (node (node (lf 121508719730837) (lf 131954482479168) (lf 7453313358275015016484) (lf 121508719730837)) (node (lf 7010609527555859234970) (lf 116559775957036) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492374438441861148) (lf 105014500835340) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105473) (lf 1004423677276291154) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3440955) (lf 7969930263337716285448) (lf 1105927)) (node (lf 3825541159) (lf 8855220860888101011472) (lf 972868786225610790) (lf 3825541159)) (node (lf 12175328519691862294538) (lf 1116992771199598646) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 6778560549) (lf 1004411579561197604) (lf 6778560549) (lf 6778560549))) (node (node (lf 13892706439) (lf 3260771) (lf 103361341259788) (lf 13892706439)) (node (lf 12617883812) (lf 8264898035527627112476) (lf 7969939296925250109496) (lf 12617883812)) (node (lf 133605092925651) (lf 131955220676686) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584194641) (lf 882810542271004722) (lf 7584194641) (lf 7584194641))) (node (node (lf 14564139159) (lf 11275624488) (lf 8117414150532183326740) (lf 14564139159)) (node (lf 11363464596172407341076) (lf 8264979106917989695528) (lf 972891875701358672) (lf 11363464596172407341076)) (node (lf 9076798002144061472918) (lf 9298276029010826690656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255266875) (lf 107759388057668) (lf 8255266875) (lf 8255266875))) (node (node (lf 1564833) (lf 16644595832) (lf 7748515306650433257508) (lf 1564833)) (node (lf 8389140541) (lf 9150566939844758159404) (lf 8389140541) (lf 8389140541)) (node (lf 139103322218653) (lf 108864469516300) (lf 139103322218653) (lf 139103322218653)) (node (lf 17248952545) (lf 122610311299164) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 972858889278226444) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 9150422809263519252496) (lf 936842187961401386) (lf 101716168335525)) (node (lf 44535523139655) (lf 963872580610555962) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528037642281) (lf 105014367191076) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 114359947894926) (lf 3457393) (lf 118754504278028) (lf 114359947894926)) (node (lf 7583686701) (lf 10469507100) (lf 7748524327043827548220) (lf 7583686701)) (node (lf 5973385299) (lf 136354072559706) (lf 5973385299) (lf 5973385299)) (node (lf 16846315731) (lf 122607492759602) (lf 16846315731) (lf 16846315731))) (node (node (lf 972878685320413320) (lf 95662008434734) (lf 972858890352525332) (lf 972878685320413320)) (node (lf 9076653869361651826838) (lf 7896161319033439420456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 1004393985495842824) (lf 16711885013) (lf 16711885013)) (node (lf 8389369917) (lf 936859779543466058) (lf 8389369917) (lf 8389369917))) (node (node (lf 6509830161) (lf 1080981565829988387) (lf 936838889694953508) (lf 6509830161)) (node (lf 1564735) (lf 7896044228741662457902) (lf 1564735) (lf 1564735)) (node (lf 53332555800657) (lf 6980100108) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326217) (lf 6124985639985762959368) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 7674593206973476683784) (lf 1138823)) (node (lf 125905424130181) (lf 6862891436130552741904) (lf 7231952430489609371686) (lf 125905424130181)) (node (lf 1459221260487139394) (lf 8265069182209072152622) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 942147) (lf 1004417076045676564) (lf 942147) (lf 942147))) (node (node (lf 13624270987) (lf 3293523) (lf 972868784883023884) (lf 13624270987)) (node (lf 8633913991695816810658) (lf 9150512881256066826256) (lf 990889781536456754) (lf 8633913991695816810658)) (node (lf 62128917192783) (lf 16643981376) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930667) (lf 105014501376038) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5704491029) (lf 1597475) (lf 7748380189865518874644) (lf 5704491029)) (node (lf 11216124835160998084624) (lf 8043744272225569259548) (lf 103361341620284) (lf 11216124835160998084624)) (node (lf 121510330785989) (lf 8043744303011894837332) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130775) (lf 1004411581171810364) (lf 16712130775) (lf 16712130775))) (node (node (lf 51131384569869) (lf 1080971125435793466) (lf 6789203550022498926628) (lf 51131384569869)) (node (lf 67623924949019) (lf 8855220876281263800364) (lf 67623924949019) (lf 67623924949019)) (node (lf 53332555817045) (lf 105012488110088) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105535) (lf 990906273606893648) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483134469) (lf 3326251) (lf 7674692286165279014920) (lf 2483134469)) (node (lf 100617059360903) (lf 9150341744470226436112) (lf 7748515307749944885286) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 9150593962542034059310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990819) (lf 860280998322323492) (lf 1990819) (lf 1990819))) (node (node (lf 5301739535) (lf 3342685) (lf 945857082320945164) (lf 5301739535)) (node (lf 4094009357) (lf 8855446040869469945872) (lf 7969885253729721565240) (lf 4094009357)) (node (lf 1728595) (lf 1117012562409111616) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 1004418177033715754) (lf 16040943791) (lf 16040943791))) (node (node (lf 1499287) (lf 878304192388087836) (lf 7674674278363839266836) (lf 1499287)) (node (lf 499763) (lf 7822203205952626606120) (lf 107759388131396) (lf 499763)) (node (lf 48934106488855) (lf 9298140915524447191126) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 1004417079266902084) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 990895282853224602) (lf 14228414548) (lf 8117396144929766834212) (lf 990895282853224602)) (node (lf 9224227823600260169882) (lf 131952938975276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 122606955347980) (lf 15101305051) (lf 15101305051)) (node (lf 8658067521) (lf 122609640243282) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 7969939270536971042824) (lf 4764803079)) (node (lf 57728185999399) (lf 100065222246416) (lf 7305739408983605051434) (lf 57728185999399)) (node (lf 129207314800843) (lf 136351656640566) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449944167) (lf 936838888822538276) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140973581) (lf 3211625) (lf 972886377069330444) (lf 1140973581)) (node (lf 91277957943849737030778894) (lf 8264916049926136627228) (lf 972878681561825336) (lf 91277957943849737030778894)) (node (lf 133604958691475) (lf 119860995244116) (lf 133604958691475) (lf 133604958691475)) (node (lf 17181843694) (lf 909832140035276850) (lf 17181843694) (lf 17181843694))) (node (node (lf 12416360585) (lf 878304193461829676) (lf 7969876226739257507860) (lf 12416360585)) (node (lf 93696104730989123407855654) (lf 963862685005905960) (lf 114356457898064) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 122606687084582) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599003) (lf 1004413780866187334) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564827) (lf 1008919579315667022) (lf 7453376408669798318116) (lf 1564827)) (node (lf 8389107757) (lf 9298239971626505338924) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 111057050353676) (lf 16980353181) (lf 16980353181)) (node (lf 3195139) (lf 7248609375) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740061023700435124228) (lf 3162443) (lf 747687700647411724) (lf 9740061023700435124228)) (node (lf 828755251310133384) (lf 963849490866372624) (lf 7305739413381651562546) (lf 828755251310133384)) (node (lf 43435743043599) (lf 116560715481146) (lf 43435743043599) (lf 43435743043599)) (node (lf 13282196222757368004648) (lf 1004396186532397094) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3422724115) (lf 3277173) (lf 6125057704176870785044) (lf 3422724115)) (node (lf 4362461201) (lf 1116978477548437532) (lf 7748542341442337062972) (lf 4362461201)) (node (lf 51132995624981) (lf 138553498501216) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389599347) (lf 1004411580903374904) (lf 8389599347) (lf 8389599347))) (node (node (lf 6107144219) (lf 1008901980485435427) (lf 6567788577942053109796) (lf 6107144219)) (node (lf 3825655849) (lf 9298113868637915480104) (lf 3825655849) (lf 3825655849)) (node (lf 51133398278219) (lf 860288693024784392) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224522429) (lf 972888583004946506) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15100813469) (lf 1135024766928781398) (lf 945846088949710884) (lf 15100813469)) (node (lf 516143) (lf 9297996778346138517550) (lf 516143) (lf 516143)) (node (lf 106390194929471084095471648) (lf 14966161420) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3260685) (lf 7231790284410349322248) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p34798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f9e315862909e214049f7487f90fe4b829efc26705524dba43fc2190c86505c8de8659256a1fac43587dd10fe4b1405292672182010415b93e68fd710343f5842290ff1a2410c9417237a196495a840d012a009c00f864310fe234422a8475283e4afc331862327be507495387750d560b2c860541f8c561894223541d8416083493393f3250d4f7e2068095004e190c315862911d223b43ee87e510fe21bc22b841f0afa13c428093dea82f086410b865b27ba505aa0dc623283323a448488d0a7bb1a249ee5417842e196c9f190c1007e00a441c87dd104a0564a0ac343250d00a610c92c5014a499c34582170cb64f8c1038095051a0e6c01454138dd61bb496b8117250d504613391bca81f0b24a06c6d310631a243534219906246f410c804906aa450a10cc831237a0864316862b00620d541a1940f228520c610c862d0c56012c970803110621b5432c92b525c2190ca0690c0a81f042c943540d854e0104a06886f0fca23b435486a70eea1a2c9ebd2a7059a499a418c2190c5a18ac025803121824f5c418540d881a4f4c21391430a02043496b53fd8d160adc35348df8eea1aa2418c659256a0104206804b0c8618b446f9143021a4b5c2808427106221b246fc659256a4b8420686430c5a4f4c436886f0fc21f9446f88ed27fa093413c92250cca0b0c33d87070d514ff60258220a7af1b54970480b83f605c23f3c8710fce202c09048318fc2237c110824d04f219f43329224843308644188219237a00fc86048318cb24ad43f5c0412181086686093d724ce1fac034922527fa4ad410c91bd25c201ac95f8663081e015c01080150c86108c43587dd10ee10ec23a82c30c864b84211886f0fca23b445c82090c56189ca058689258a11842be8831254e1dd435486d3259e119496e8511033e16e2418c86b0fba20c4104862d0c4e0b3415082d904620934110540b8c86108c43587dd11a24b8431194090dda1dd494393f3254d502621186ab280f21bca01c90311d94f5e3f58069244a4ff495a92e10d1601ac95f8209081e190c15790c1012e108c43587dd10724f5a10cc069244a082401086430c5a18a412a821906a20d0c9539287066a0ea41549266a7fb0824321862d0c4e19648de92e104aa086415382b3058e0d0c9fe92668fd701ac95f805700421fac95a9403280b19648de47eb905a1fac43988250fba21dc331840f0c8618ac314843d084a14dc278850109d64b5aa01d2e100d2489412a8643104e1f8446f806b257e500633193ff8daa19f29f4d3e910714ff615192a707524a1a9fdc26726dd4fe623a8487257e198c02f843a82b34b7c321862d0c5618a43128f071e120d549b79143049a09b412a835100a2042c81c9225066a0ccc953806906da091c1d5803101a205640f653f586420834321862d0c56189478386ed0cb6188c3318665257e489403a844b27ea09249fbc72b02960dd29fac2792072038416180b2a7e718b431483a906694fc615b92e0a7df4b5c9f6c58909d94fae43f93e9921221aa9f3d2e10d16196495a840d25be108c9f2c86f0fca23b49ed53e1a57e121c22340298c5200a40138659237a0d0c19a9286a7bb4b8432c91bd27c64b7c3218625012a10449ee92cf0da64f84353939b08a94f8e16490c0a7c300ac00f847508ee111c95f53dda5c21a242088659237a190c31480950056009c1aa914321820b249ee846925ba1dcc9de88e90fba21fc22b857d0afe4f7e27692d6a7bb4b8434484110c8614ac29192dd25ae1dcc2bf93bd2736115a9edc6d50d4d4f6643f890910494f5e16d828aa7ab05640a681eca7a7194c0228517084d4f4637c876906694f3e395814b0aa94f360f981cf0bfa206c48a88c2a79715f42c492d708261bac08084d2a79311a496753c7816e4f1643f89090ff14f0e0cd80b8a7831aec17646ad8ebe165a308c5ed0c211aa635686150d514efe0ad86e7829e07b2370c6e10f361b9a9dec6890d554eee084810703d94ee633f93afa75e20c224bc6c5092d4ede20282ea8f1717cc362849a8f131e243cb878aa743002400193a0a76b17cc24b487d918221f29d9c90910fd4ec63ee8876a75f242446e53ad921220e2440c87911014eae3ba86aaa75305040f6489d8fce22729d3c0090002198c21d53a58fc2237a43cc7e110f14e8e32c8228a7431a2422a539f910e20f29cec6ab273721fc48488e89067242c41942e7880a0b9a443c7eb110d4e66419890b10754e5e2949392a72b24244185393882a10ba114c20f04514e46332867ea71f043428e812e900b232447c8804a71b05140a48030a717051c0a18030a71304f409d8030a70f01d41244b5182160cca5a4cb4907160df41c48b5096932d2462b837f16c92d261c0838d16914e1615e82bb055242ba9c1d2050586423a9c0c2c3055a49b29bfc6d90dae4b9a9bec1d303b606fa9bdc1fb027e05d29bcc6470e721c429bac1d503ba06fa9b9c351237d4dbe1038218930b4dbc4c29372a6df0d1c9ba498586760d2c8d04933a6de261417f8932a6e74dd49b95377821600c431e8334a6eb0cfc1a8919ea6e746c41a1927aa6e31b5c36c931ea6df0c0418b8924a6db1e7c3ce936b80da01c40f6536986020c5c52c4fe584ee0b5a7f1cfe51fc600d401c906a9fc73f947fa803f1fc53f9601b803d00863f929b3c1f90811) (ReplayFast.packedGroup 6 0x4f3e2f893ce838708540e153f788064fdaa61c0f900da091a175c243049219ac17554c1821a04ba40ec81d039d52fe0d581eca97b011421248a5919a2292426c907109952ee35d86dea9730a3c1db54b7830e06e2a5ac243048a00543128226a96701b4a588246889701d4338844aa96303540688030884b103421254af88061c8409f8374a95b17943e585fca9570c1c1848a84a2bf457c8b7c4f70a1e142c8ae515fa2de1414280915ea2df45bc28b932c89d7106c2755121a956490428b9120a957143c285911aa23f52ac88f8517247d52ae2828501223552a620280cd2781529e0f883c702fa068aa52c505265d528e28b8505266150a60c880c903d9071e3e185e9293a130445788b1122a243c46188a12852071c2a354a18f86158c2d6948f293f07cc46781a3103321a440c549d83021d642608586a93708040b643b98ec20ee2300c5e50c0152662b1855f170110be026842ea92f17c42f6857aa92b44849198199213d524e35b86b50c815246201813f06e124164838904a91f17940f985ad0bf932f66578cb9098232f2a46c7990f421e02275c6fb09d5522e20d84150a6152260c281b8a90f1f3c3c154858be24e1ca3987270aad13ae08b84eaa907106434d8640877710041dd548183a2076c0b6547f8d16025c311828b11b620fe42e883ea8fb07640f3816ca8f704342765479a8de51ca279d47909f613cc8ec5479a3f2141c8eb54779cde39942798e6aa8eb1e6c3c3547380d20922a38c5ef0be2139aa37c66f0cd61ed2a36c28f077151ae0fd816ca8d30c0c60654678836043427554658ec20eea43fc7cf10fd518e20d84eaa8c3198c02f945f8cfe0204a2ec8e50feb23043fa545b840205d2a2cc13f06ed515e0fe83e70bbe514a1dec4010779515620087610779514e0c381bea8a31a6c05282a2a15f07f407b42ed880a0bb2155c2ab214e0abc86b42ab85820aac8575381857e4e02a27c6490cfd51365188a35060228f2a25c68b0d224c9aa24c2e9288f1b0c35f86408ad314e42b44421881a1082a22c20b012e0a32a18c2b72861510e3248424a883306c64f82ff152d50fe07380e91fd150f61398259214150ee813825b20d150e60a08554a86f0104213543583a2076c0b754338416026c14644278c9e109aa18c64f0d161034105809700820a349f4842690e72304439542f83a2076c0ba50618cb2014c113480d91822032407c85d101d41368308501209950b628a850520c14e1e3389386a857047c0d154298ac617f2a13c0cd01ed50963df8408a84710343278422a843025c0ac53ab8c9a4eaaa0ec75b0f9a1ed2a0cc4170be617c422540fb81360a2a07ac0fb03aa03d2a0bc20f009e089a8eec2fd062629320bbc64d23b905ce0b981d302ed504e08b84ee86c30ff41b054058c4221b29fcc03b08454fd61b29386a7e300c49c5832b06e9210648a8840a7db23149f3c90f10254f8e0a081748eb71d743ad8640844b083c11242478422091a9c3c211270d125e2f980d9092d4f863b184db0b2d4f2643288cb919a232a476c75903020e9243fc6b50f6921de2f685d10c191fc61138053009e14d20e1c6fb022e0cca0e0c1c103a2070a3f5c62328321aaa3f2c66700c610f23eed36f0e9b01fc371c8270c43242c3f845b98d761b8a014d2df005240e43a691bd04da18842dc92c50c864b8434482bd26de20a43f288ed0fba1b5435247e180be02023eec02920721d348de826d0c42190c3ee92e1057a4dbc41487e50ffa16e496290c10ee64b7404c80b301c64f223eec65b0e9b00a481c8659256a18842dc92c50822190c970842310de1f9447686890daa1a9c16190c08e931d343cc87488c4300ec01c9405256916e601490390c8616e420686208b7300a481c86430b72188695a8659237a4b84136846708c64b7486092cf0ee60b24369936f0d52187ea0188288b73187c01490390c56189c20e862110d61f7443b887f0b7211849fc84728b7321fc3f5862110de1f9445c87e1228615f496e92e10ee616e40cd90c0a7971d7c3c047e18afa1fac30f862110da1f843f8886b0fba225c20e93cb0cb64f8407e9413021a134c96b53e1805240e4316862b009e00c49eec05701014f2e014928784e640e243fc7eb0c4221b43f0889310d61f7444b841d10fe15f42c493cb25ae450c37584d301fa170c2e5865b009e04ba43fc61f005240e4315862708c2119423a92e1259e430407186d309551fae28b85110a02450c96e92d7021a4f9a310c6430845187e321861f256a1fac31092e0907309b49b7462190de1f943fe886b0fba234443b8839005240e430f92b5081a430401a80a524ce4fc41058095004e1a2c0ac8621259e4a1c9fc93f48c3f00a481c90c1006a029493393f104160254013801f0c8618ac3128659237a4b84136868b26de209441487dd0fca23443fe88ed02b24b3c10c92dd0c3e4b5c20986eb0c46198c9f0461f8c5618a428f93ec84331dcc3554159806a038c059402990fe1bb4943861f256a19648de92e127c60864860803f02b220943ee88390051086610c861f256a4f74970540b8fca23b435353efa76221aa30fc61f2181188631686292815187e43f86ed250e188430f861b0c32086404a80270c8618b431487eb25c221ac3ee883927de499c15b940b851a0e6c19a53ef8082502c9f982cb254d)) (q (ReplayFast.packedGroup 6 0x554e24e86e0aaa30124a218030a9cf1d7ca73554f90ba05fc3a881cf0a7a161aaa6c13f02e1552e1108223002e189c1505541852a550280fd05b201a095480f554991622312aa3c1a52a8b205c43255438f4653daaa0c327006154fe1479454874f05f41d3553d8306061401843a787a20e9aa9dc087006154e60c39454aa6f1aaca9ac80311e554ce3e786deaa631c8c3da552f825206e2359c6b309011bd637a87b4aa5b013c114552ba74a209aa94d4c508e1549e43288cb0c0154760c3951caa4b221c4105523851e53dc0ee9454aa4316bc3de85feaa3f0a3c3cb879b077a0774a7b551d851e53dc3d183bc874f1d4c1d353a98be24ea2a8dc7d728fd546609381230061545e46c88a30a915456a5893b6825b04b40dd5513a74a23aaa68c7d10ba65342a88c4bb0dc11afe17382ed0d7e0a8aa87c0910402540ca86c1e302d916e625b85b8aa17080c306538ba7160ddaa84c0c70905541e3b4859a82f705ec0d154f5a9ea1562a82c0cd2a070244a80c20101e153fe09f8374a9fb12dc37054fb8eca062c19683bea9f30334a7bc28f276d53d60e183be830306043ac83a6a9e70c9c1b854f1854a0b42a77c1d503c605baa76c20101ed53ae0348246a9d3174c307547f83fe51faa73c4590b31539630f86aaa9c707ec09481baa9b3536424054e183261da42cc54df8f1e0e9aa6ec0cd276d536e0258226a9b3113423854d7819a532aa6ac13f0731534e9e485fea9a3081425c860ea99f510c04954cd82fe1d442608586a9971aec9db54c98d8a4edaa63c5750c1952e612d9012a967227443854ab8ea2161aa4ec0bf0fd923fe47f8912a90b078c0ba547f8baa183aa3cc873104151b641f8822a8b3235c46154498fda230aa21c06500ce07b2a14c7e9104150960258220a8431aec174540990b6233a9fcc1170df60cd29f8c20b28fd4f7e20193f0a79b17949e653c3881a5022175c21105d5071e38a81c6a6ef100ca2c5367880a51228eec21128f11fc610787f0923b0844a59491b8422521248cc03d278508663268218922f08549bb4915880252e2487c305295524362f794289217179ca4e49098076510a43fc75d10fd241e202946c92070c548ee48f987f25092213c40d084d233620693f881f71a4407d48c1856e5082459c64b27bd0a36105828c8517082c14545ff8bca17fa21bc40f086d10f6207843c84670824119422f841208ba118c209046108d6104823488ab104422a436387fa0d8a1afc3fd06bd0d761fe835c87470fec1d142df87fe0b7a434c3f926cd10261fc840888471034211441f881a107a268c41309a110e620784388877103c21d443f881e10fa266c4130999133e20984ce890317ac240481f90d2207a433c86910cd216e434885a90a321a442841cf919a073a40bc8cd102d223e466888e90bb2334459401390ba004a423c85d108d20be42e882e9007217440147f790ba1fda3f4c8c10fd122f646088bc9157230445548019182200244fc8c1113d23de47c88f6911b23e44464849920e2122451c907114523fe487890c9163243c4584855921e215246bc91511ad1fb648a87ec915f2454457488b922a222a429c91510a5212e48a884a91eb23d447f48bb91ea22ea454c8f5115122e648188b8912b240c44a48839206220a422c90310891ff648187fc914f242c45348939216224a421c90b1085234648488d08fb724243ed48979212225a3cac91d0f29244e48b879491b7246c3ca48d992321e5246bc9130f29188e46b862291ab235431148d391a6188a468c8d10c45208e46d86229043236431141cf9042073a40fc823039d206e40f81ce8fdb206c0e740138fda004a3f4c7e900251f8e3f180128fbf1f7c00947db8fb6004a409c1f30bca17fc462890f102605f40d1875311862454429834507495316230848708e50e861fd83a0874b0fec1d243a787f60e9a2c3c5e70b0d15162f485448a8f17a42a345498bd21522242c5eb0909120e2f5848288a7104422944578822115a228c41108a1134e20984d28bfb17942fe45f98bca17e22fdc5e50bf552b60fc94ac877310041dc442f882a10ba356c5ef0d5951d63d19474a8e70844a3954398be250e2a41c213290551962009464a8f7106ca3d53f58ce24fd2a19c6912865504e37d9412a7a710349e9487783fe21daa0fc06b283d4f4610a93d091db0fec47647e5881e1f929f0c5ef27c14f0620293c085d3101417442ef880a0bba113c20f044d088610782208447083c111449b8be6126a14ec21305390a8610982a0853f084c14f45938bde164a230c41908c12d4610a8b50892b17cc24a44938be6124a24cc5f309310dce201837286ef100c1bb437988060de2273c41b09cd0efe20083be876f10041db424984220922122c2110489092e108824a8547084c151432f842a0cba199c215066513be20d84ee89d3106c27442438422090a224c417089115662f885588aaf17c42ab45558be215521b8c40306e10dd62018374866f085419b4331842a0cc219ac21506690a9610982a4888f105c2234443882e110a222c417088913b620d84ec8aa317c42a845538be2154a306c5ed0c19166e2f7859a8b2f17bc2cb45958bde16522ccc5ef0b31182e2f6860a8c1317b4304460f8bda183a225c417089552be1ca94aea8e3106ca38545184265142830c20f20c1) (q (ReplayFast.packedGroup 6 0x21b49d2867d0daa39dab29c2dd054e59241548eccaca338fcb198e58ac9f03846d85619ac324dbaa36c69128da50ca53ac401080629d41918a66ac9b4eb4146564bac763bc2b24c4010806101474fc29f1d3e0a72b23d6471e9e193c7ee56478c8a19247aa564584f257fab21d6430c96192472656439e9e195c7385641965a0bfc599563f8802100c0858336ac7b0c5c1818c0487070e0c631563581c201fab17c27b2bfd5816b1d9601080610141a180471db63bd4b028243049a58bcb13c2bd26dd09162008403080a090c12280212c4d58be12686632c5d5816b02862f008e1004202801f00d20a946bd8ea704da58d4159936eac0b011c2008403080a0914125824d003e01a46bd963526de0a9c1599604ac771004201840506620cbc3188021049558e604b80b2ac6f580420184050cba198c12580691b1158d64168873119958ce20084052c631a6c05282a4ac5f209c9d293fe91a7234c33f562d8d162342b15c277282d58a612596278c620cdab10c43d09a2227443d46e38dc64dbab02c29d1d4d580620184051d4719c403a824a9d3f18bc00f824a9cfb026473e44378cc610da74cc6d30d4d3a262a58e8580d6112204dc09b0d22115a740c099016d39f64168801016d38ee20084031c0f045c37d83369b6f500c3554d7580a6358632c939287ef014c9c942dd8802100cb0096051c760b746db8035007a35d4703827d2b1a3a1419d8e8085bb3a6470382dd06a63a2216ece992c423a8c70396051c7658043d881e90f3e075c6db82c3069a3a1413e8d7501e23a7c36f80e10daa292416683e91cfa36dc7518e072c0a38ecb008d6103ca10043d881e90f3e0fdc0eb8403080a0d34742827d1aea03c474f86df01c21b5453a8a8514ae28a4533817d05ba047c0f883232b462a9c558856d02dd588675196051c7610041f783ed032e0a9c1668e7d1b6e1a2cb0e880311e63a7cb0fc64527b53a66751840308025634740961f0c9a3a6420184012b1a3a04b028e3b2c020fbc1f5876d054e588473e8db70d16025c35588f1100202cc0708d7504fa0cec742562591d21a9274cc4030802563474087a70f3e3a64b0f81b70f020fb274ccea308061004ac68e812c4239f415381970d16587c0db8db71d32025cb11c2192a6a02dab10d6051c760b34b0fc33f1d11587604b80b6ac3703840595605ac0a0d0c7405619905a21cc2114325864a2342b0bc827274a20a4a01864b057a1b5435386170cf55856331944eac27152ca3356118f3e1eb43a556058802100cac683551c0d5806b0296011c0d583e200840306620cbcb06c6290032089ab00d601068a3a02b02c40108065634740833b1d0a58141cc560b80a24e4ab04c55b02dd581e3cf87ad0e8958163cf87ad2c071d140b18742ac0310042018331065e563431480191c0e089c1aa8e3aabff100c20295e980d2090a259c4b32bd157f61eb88f8abf707540ee81b8abf30f341eb8c70abef0f2409c871906460df41b088f92beb212c42f55f3abe657d466a84a3152557d6252849f151557ce54a8cd7094233ea272c631088e1392af8c21304220ba2272c4e50ab11be63e986de8deb1be437a55ef8e2e0c8c1c0835eabdb44fc1aa91b8aad300c4a589568abd74edc176829304761902af4c7d70c21579e0ed859a8d67031c35955e5828205baaf1c7992bc31ea436f55df83ee02fcac98600abbb017401d8081280a1082aedc1930ed2165aaecc7cd0e8d575e3ea8746abab03240658030aba706140c1953b811654eaa74c2030fa253a2ae8c17d0ea60e92ae7c3e528a91e1e2e987d107ca1e1aae6c7bd0b4217faae5c1ff0c1957263ea85cd0c194db63cd936d05d9215e4268856ab8f215448955c58b5e2dfaae1c65708495706ae0827304ca4702ae0d03b04ce402aadfc5a90b4e34caadec49f161941de16182bd21092f6686382bb23852b860ce819f20ed2b7656e8bd90b462b8256ec5a10b5e2b729c1d383057a0aec87b55bb82961562adcc1830371044608a811103d956de200818703d956d60c383bcab6715d49c955b1825205ba68ed5b11aa62b142508d1cab6356c425284a31a3156c6560849f153d56be36280d9093155ee09c957aab5b56344c255ab90aa2182a9cc3e72a71336654b84a119b156a61be8a68ab4f05fc2d3942aab4b1184238553f830e54faad1c1390e32073c4278360ab43035411f82ecab3f04940958030ab3b13542aa5595ab2a0634197423380ba08caabec6c52af956560e195950661566e3a8877aab3355ac0d155978e1e32c2acac6f90b2d564e240888d911a2322ac8c3e328a5563e19188ecab1b042c197558b8296155aac4c1410aad21de2ba8876ab0f21443ca5585817e02f46105583a9620bb2ac0c1e3276d55fe09481c0aafb0364176557b8e320d82abcc49728a25322abbc8c30bfd117622e81910b3155c622c9570aaeb06340f655738ada155aab8c7970f361664ab7c1dd2769322e3a98751191555b63cc879b2ac155ae40b8858a98f1734a6348138b5e204aab4c291276d559e1fd88530fda0e94098832106e955960ee859891a74e94469555f846e0ba417387a92abd558e232859aaac308dc176955f83c60ddaaaec67100ea1122aadc28f29930364a6455598166555e401887482f71fa441e411d823a05ea3f1c45711061f8aaaad3a510d9) (ReplayFast.packedGroup 6 0x3f4e3d486dc9f531344006843c9f47506c74c4f8f8ebe164a71fc6451c7e3e26a95936e9ee30fa416b4f6b81c602e27adc09901653bd604c8ef49e27198c02f843a9deb1a2422a4ee58d160adca224edf86ca0922119c66504653b6e41987de9d9b0d941994ec98d1250a275ac72b2b753a9e04c8689273a115273bc295031e0eda71ac231063637ee42288349b3f091412a825302be367a6fac0472b85371e75782db048936f6181823099231a2c3554c8d991a32442d18af49b6323d44774dab8afe134a6b4ce351b621a046b4834d1b5535a63408dab0802100c19783310c6e101401382a50dd2583c6fd96471ba2145c20682450412371c6de827d0d1635a46fa89090cca51e2721d395046138d634083551b55377634586a69b83065c0904da5884a35c6a0386a68d031004201958c85bb0b6c18c42a98a061092122c2dd2c760aa46b88681048a192c16e96051dad22ce164936e85531a0445980391c860aa46b882450c96118c2348ecd1dea370476f8eeb05921a2404c936f104a20b441493b31002500c6ee4d7f8d160862459c2dd2c7622ca6bdc0990afe115a459cd7b1c8635c434082450c9636946bf8ed7084621d4417936f11660af47644d7f9b4a35c472182a90d0209143258d7f08c64dbc77a8edf10521b54344940a9b4b35c4340803f1b810aa616e8da5054e59246b88ea71b4a0aa43404da59ae20b7473b8681048a192c76d8da500724dbc412882d104e4ec43fa93a51dc9369675a86811e26010c6b882dd0806101477a8da51c6a01a4b1f863104953c4e1228edb0d02192c9b78827274a375a76dcd7105ba580476d4ee58cc6017c33e807f094610ea6bdcd7105ba100420184050c5e18dc125802100d20cdc6bd4ecdac760b72764cd7105ba100420184051dea3b346d282a500d2009cb144eb59ae21a0416e8e431d9258cc15e8eb51dca1a2c7534ee5848a35c416e96012c9e3b6a753d63b1d4d3b266b882dd2c023b2476dd63b1db5187e30f86a69d9335c412282dd1d6a3b24b2786892c763b7a764c2bd0d013ad616e8d711cef58ec7724e43848a099c3404e3f8cc63806369867c9bbb115c05b85a92779375e3318d8c9b2701fca2e867c9b1b1b6433e4d7f8d020af4b294d7186861a02122c2dd048a58bc78686810672592a122cfdd1bea1a046cf80390ca20b246b88d7f1f1202641228825105a20a49d9880110e6500c22b80b702b21aac2d48fa31fa611a42118f4e848b1a04164865105ba00e49b7824d048a0d0c7784d7f8d0237d416486511b3e00e4b198ec91afe3626132936e9aff025c41688012c3535c634586891d9258cc7c4468185ba1a046b88e711bea591401a8d9e9ae335fc16e8d712c8a362434586892ca1362616e8d712c8a100c2028069049618c43408db1007a3804b1f8e431afe01e4b1b86450012001ca8988e91b071bb44684d718d02360c6b880351b61360e3408d831afe0b74b0086591b1200dc01a8dab1bae58ac3318dc704ea3ad447094032a261a2c3448d929b130b743408d831ad258046c4841d1afe1ec40f4879f03ae03c436f965b0daa3d6c47094032a261a246c694b4910311dc9d08881274d35fe3408e7705ba59146bf4d839b0600ec01a8dd09b07360c0208d689aff37ec01a8da494eb0bd41858c0a8d03513412693dd05ba58043d881e90f3e075c71f964501e21b7c3408f4f1ed6367c7ee8df500be03841618a750dae3e8c2318f89013202cc3fd862100fd1a063d8879f05ba1b7c0f481d72c8a03c413b824d0d0235fc34586891b261b546c64d939b7a58cc6ee4d8d85ba591453a80e101ce360c6c984631b1929d613b8403150a299cb1d8a7506fa3b42340c7b10f3e1b7c0f481d701e20b74b0084051eaa3dc46d28f131bf6198c02f80e100fe1fcc3fb87fd11ce1a0436c8fa908c63e3c04c80b305ee293a340c4030d022a141c28a669aff35fca89c64505ba1b5435382a7055e0b0cb248dbca8031b5416186a69eb7198c75ac64527fd35fe16e9645049a580447888eb10024e94a008d7f0c8a1b541618e5305ba58046c48eb501c258cc05980991eb5500632294011bad394e331867c9aff23ac9d288f1100223a49d682dd012e0adc14580b30c8a09dcb22824d08061b5417f80e118aa58dc6bf83810cf538fe3d8879f080a39c46d88e770c8a394c71f868b056e0b4436f86d5173e2ec435382ff1cb3590c4784e539ce21b54a26824d1ce20b74b008e532c920a9cb198e590d1219143319512acab4e9433e564f8c8a198c36995138cfa544c3535643900258e2a26c2dd296a57fc6b88e710f6207a43cf81d72c9e03c436f944ca96b0b741088405080652d2a26c40504e651329eec41d05ba100c20293dd2bfe01a4b22824d0496590c738865d2caa108a9eec41d05ba595cb2393dd1b3e58dc211886d274a596c33e86d51b494f76b2b82dd0422100c20296592cae597420e9647119a21b49d288750fee598c9ee56658d124f6a9eec2dd08061014b32867d0cba4f74125566585ba580436a8f70acc7595cb2e841d2c8e233443693a510ea1fdc202805f0cc601fc33e966186060c5c600565d85ba1074b2388cd10ea1fdcb008f6b00be597403f80e11be9597e18186a6acbb0b74b2dc21108061014b2cc24d2969595e20e82dd2c02590c7388e531ae2198c13988cd2cab)))) (q (q (ReplayFast.packedGroup 6 0x1324090858508aa16742088d670bda14c42ad85772b8e368c58e8f6f0a86017c23f80131396274c3e193cc963b17c42f9844b088a3a8402b82090025131e2f885ef08362c72062c8091f1a3f843448d291ea63cbc43593b308ae1f9c3278411153614842938fbb1f9613242638539018a3dbc003803b11a2368c32e8fa780d65062797c7e709e23f846948f530c9e107a6a8c86b083d1f9e7f088091f1a34a47a98689153617b42f78df9013201046a885e1032e1f9c28b8e332b8606dc7dd8f2f09820b2c9e384568fcf17b42f78d510bc2065c6948f531bf201044048f8d01323f842f8842710ea203c40180b705963cbc0db8e330fce04847dd80fd09d135466948f531bf201044048f8d1fc2193c344876d1aa2109c437940305861aaa6a8c5170a02591c7194d29acb611a43d7879d0dba3e9cb2b8fbb153634a42608d5110123e340f585ed03b217ccb2e8d0b1a5e11dc2518f6f2cc62a92b2ec7af0f3a1b747d396571f762a6c69484c11aa220247c681eb03b2597423b849f09423dbc5539663ac9e03cab2ec5f3199d34a6b2d8d512cae3eec3ce87ab1a52141427b8e33292e3f2a694c4690be617bc68485ed1a4e1ebc3ce8fa70dba34a2b2dcd512cae3eec7f088091f1a1e943ce85ef1fae1e0427e857f2cb31dcc6964d51acb6595c7dd8fe110123e3454d87a50f3a17b43d585ef1f961d0cb2c852b1fae1e042bf87731aa215846a6565bacae3eec4048f8d1fc21e943ce85ef0a4a3f5c3c0857f0ee633e2b2cd6571f762a6c0f381d91f9605bc29c964f1edd595e20a85f10bde504c7658ef3068a38cab29c4e928e200643149392ac9f17c42f9952a9a53127c694549782c61d14a4b40c58be617c454d85391ede112c750820910123e3420880c4ab8f05acae34ecb8a46570a616c51b085d2026a228ecb10123eec6168e332b86148c27885211ea63f5c3298df90082109443794031fc235fe15b8d7eac5f18dc2774c2d8be217bc20c88091f762c76a0983451de520264048df8960317b42f78b1d1a5a168c6994809a88a2a6c3d781eb0f3a17bc4048e331fc258bc7eb964f16024edc36f8773185a13046608d4f060230ea616ccb31a6e0c046165651821632361df83ee96033b2c3d285ed03c217bc09496511e5e0ef43bc819f191a0f0c580565182520adc345821911d24eb4772839b07dd593eb17964b8f4a1e743c0562f901238cc7f094451d960adc3458413153658bc0db964b0eda193423386ab1ea623c42808873286d592ea228ecb0d16104c10585ed0be217bc2f985e109e214ac2938f531f96193ca1b85390dd621ac7b788d10cba110ab17cfe1288a3b2c15b868b1e5e58bcb2584f10a563d4ca1b94072755592ea228ecb056e025c34585ed0bde178423381971ea6010405b880311e64eaab17c7a50f3a1e0aa22c5ef0be63c46052869b08c120267f0803d0202046c78887e71ea6141409088091172119c3d7879d03b207842f98fd703761dcc2dd84631f4e4e7636e94448fcf00f408084130a061f9ca1b4f1195363c44b178fca9e230664797819b1fae119c2328f531f4e4f4c1a68355068a21d47888e751de6200c0b58da311823b2c166939cac8f570c7dd40c58fb6015c22240c3818603143ed564591ea1c42b1dc9050e8158be29c962eac6f17c42f795baac5f3dbcaeec5f10bde17cc22184450c5e007c2304b5f87520faa58fc2532bb92a6e54d96371ea637e458f84f11fc258ec2328f8d155e1034a1b8875100601042f685f32c5e2d7a590c19b1bf12a6e58f8a9b164238ccae3c34d1e212c867eb85f10bde04a45909587960e168c6744b2182523f5c3d2879d0bda17c42f78d3b164216a43c08d44963f1ebc3ce85ed0be217bcac396451fae2c7c69d96472b863eec2bf84fb1f1a3d4c23195c6ac8f14547194b1f8be23f5c2cf85ef0b5a2c7c0ec81e10376570c27e8fbaac8b58dc7a995870a2e38ccae18fbb09ea3f2cb1d8aaf02c2590e0f585ed03b217ccb1fc0f1097958ee3d7879d2b8d58de3d7879d08d2571e7d386dd2c6e58eaac3c5f119b92d7e1618f5a95372abc54d48a7914e21b2557c7af0f3a1b7a556c7fd0fe52a6e2f88b5f19da359c2f88a9b155a0c4c5b64aad8be2325a54dcaaf0f8e1ebc0f585f10bc617bc2f983970722540c54d8303062e301c6528cb51976314417694f70d621c5c115958718ed2a6e2f88a9b060229fa54dc7af03d617c42f185ef0be62a6c5568a5314c62acc35882ed29ee1c5c1158a712b0f57bc3ac9586955f07ac2f685f1196e0c4c18b8b812a062aba5e8c7592b8e563a5afc5f116be2f446fc82c31fc12d7eb1f8309061a0bdc3d781eb0be22d7c60382ed04ee3f8415e8e74ac7f17c45dc563b8bda17c467556378be217ccb1b85f119d958de24f8cd0ac5f037425e562985b608c2b02c5f10bde1ba43758de92c03043427755cb91ea238aae1c5f10bde56f608684e8ab77106ca094dbd8cfa36f403f55559bb6112c6dd552b80d61112a8dc6490be217ccb0a8ddb08964e446dd45d78fa2175cae55513963a2c562d08b14a96b1a246d2c64f1b49513625b951aa88b56f4581474b8fa61d2aa05c39106ed4f76aaa867ca74f1cfc12f867ea01309cc9ff4ff980c608c27facff906860d147fa4ff99ff20d5480453a18c36134a9cec3a928a13f761d48365065d) (ReplayFast.packedGroup 6 0x108c7a28d670dd61b549ed88e92766234422b89eb098227da589c689013228462f685ef10ea21bc4018b128c3b031400280f309e214ac293861d0586284230ec6450c2e18743448f3b1f061b54a1b873713a7274c4364a11800a03cc29584f1018a191437f8a111efa3cec20986d51ae250da508c7ab0f3a001407985270e8614ac27887af0dbe031437f84111b0619147a28d671e921bac39b93db0daa23a450888d09b071b54a5a4d5b882220944168873084a3d146b38d2b8dd62342452c8e927663bd20acc0c50c8a1ebc3ce8e610dba50340ac88a511d24ecc77a84772c9e395a669c5ed0bde20b441488011627500c05b86ab032e1db42f04ab98cca0174130823094072a9c55c84c11561056604c8645281a54d40ac48a58c8a17b42f88d911b32365c04c86890da6503447488f12766200477a84571eb6128469784c11a8120e632588388fcf192c9b7473390e222a42b4473182c6392237fc5212b85160633286630a8b38f42258e568877555c21140f3800a386c079843b1c2a01040628649084621bca018e390d125002265c20d1b0510ee234843a898b23a447593b1274a10f42b08678887703143d7879d0be6387c23b8e390dba1b4c66b40f39c3600140628e1701e610ec70a8e390be617c42258e092c9e35bc02e8261006a1f9c71082090132104478586450d12131446e8e0108d2387a262c7db09962342227cf0b0a4a389c375873711a510ee0028e1b01e617cc2f88e17089638241048411018a3c2c3248041089e108c4398e390d12208437494711c42131421d444f9c3613c46698e390877386c06285f30be2385c2258e0904123c2c0208649084a21cc208882110de500c43693a50daa1a8c37f867881e7031470b80992c9e35bc01a80f31c2a1924211886b2766113a079c46901e5001606281d903c200147168e1b0376280c6958e2d1c2a14443238041084a21ac9d9809903b207840dd855b0876113e669845688773c2c28886470082109443888f510d64ec42088d5b0be2178c2f7857f0b02388420d94131c1a08343768ef30e621ccc468868d089e236c4528b130a8a151c030843a962717b42f885f31a1e168c5894f0b8be217cc33286631c12112c70b4ef38dda1c443b98e389a5738b470a8511018a1e742f687ab0bde389c3a185350e6e3bcc6954a03818a1e742f687ab1406389c3a187371acb39d46b24ef39a62168c58d4e75961e168c67e4d658bde33da501c6471406388437584fd1cea385c3318d649ceb17c42f984430cba35960088cd38d1238e2079c1eb03b217bc70f8cd31c2e593c6b780f31ebd334e2f785f308ee334a501c5f10bde146cb29476f80324e4a002c00508e239d47798df91d9603143ce87ab0e861dbc50187a50f3a17b42f785091a5634c42d087811a71280e2788e328edf178c2f78d651f6615fc5018f2f0edd3bce00284711cea3b2c0628ef31e16191c39b8fb30dd613c40628f531536199479a4f5f81c62a427a9c6631e6b0044797c6891fa13c2e06287a50f3a17bc39b8fb309fa15fc3c096591fa13c0639c87371e113bce39785ed0be214a42bd4e75818a3bcc73a87390e6e3c040b18f829de71e743d596029ceb3b2c7be84fd1c6717b42f78cf719fa33942d18129161d37e62948d289b6f17c42f986650cc63a442258f5e9b47186c30b8fa8802315fc2088d7b110a221c44e88210022134a6b3c5f10be6199433187719d1a112c79a476f89fa15fc3758647082235ec442888711ea22744108711099a134c32f86610cc61dbc3b881332a2d2a6e2f885f31d2e112c7b249ef808219242f685ef0c32199433189ef0a2214b42128d2b1a6221c42d0964493df01042f885f32b8613c4212887111ea1c443b987f19d4a112c7ba44c98be217bcb004005818a17c42f7864716421324278800513de3d34212886d274a2a6c7db841b2826131c0868eef1f8a13bc39b944f0c5209341a187f11cdd2a6e26480c5000a27bc25f852d1e9a191c278842510da4e9454d873902c63c2a54dc0c51642191c33f816104e636724f7c0c50c8e1e743d58ecb0a523edc3a18fc50e6e2c842f885f313de14e47b4844b2c9e3a746ce805d04c2517a4f7c5f119dd00162788b210002001402080351e9a367476585292c9e3edc7e28f690dd614e4b1044c9899200cc020803f1e9a358473744c9ab863edc37580c51642191c7c3809908221e742f887ab0bde3f6c3448d290e863f1427b87371a4634ac4f784c90a72208c54d80129a531e743d59496964317c42f986650cc62c7674e844b1ed12a6e7b480570be217cc22249d3a74a19e24e5c10b066923f613e94da9013012c11447e78be217bc28f84e928e2008431894188b0b1c443458db711f9150e15b961c8a27228c40d44c78a3a570a062c8091f1a3f843448d291ea603147eb84c71f7615fc27d85130dd6134c007800508ae4fac21345138d12226c44e888310e2115c0018426898f03147eb8fe11a523d4c2f885ef0836504c77984c71c66011428980ff084e21d44078b210241131e2f885ef0836504c77980c51fae3f846948f530c9e20247c686892b86049427884ef0c521dcc20f886f28061aac1a182a72a5a39d2062c8091f1a031404c8df8818b3cbc43a880f1a523d4c0628e33008a1f9c2788a9b10123e347f0868910d64ecc22b84c71f76)) (q (ReplayFast.packedGroup 6 0x119c7288041084621bca0184651d323982263c0c511021914002944519a6131c37f8a11142a0314002888119a6131c50884fb0dfe5114365869f09ea3afa34fc6450082108c43693a510e223d439b87110da2185c34f86788da31914020842310de500c43693a5009e511439b84651d7a1b4c74c8683054e093411046cb818a22043228041000a334c26384fb084621bca018875100621ac9d6840d1422156c2ce879d0bc61eac2f7820b012e0adc3458d1d1dca02cc9e1961d0d4e23443a183fb0736322c0be83d103de1b2c3688661034620643ca4a118dfe186c69a86eb0c8a0104211886f2806511475f82b71d3211947cb44fb8dfe511427d8d350dd63afc5088fb29a6b1bfc3758f4489f71bfc322944509f628567598d671e8a082c15b868b08263e8c2328f3e89f7511450a8ec31ab213ea50ac40d0dfe1914105868b14223ecc280943710d6234433286631535284602086450a4e27be21185078d160adc04b8041142113ee3228ec30a4e1bfc75f840d0bda17bc280943710e223d4388876d0eea17840db8eac898f334c0628645288a34d44f78ec71d6610342838ec3098e3afc27d943710e223d43758b208a0f3acc0208ec70c8a141c211887111ea2854590c7730e21285637484c90dd63afa4f7ccd3018a27bc37484c91a8127be6c88d3519a6031432287a50f3a1eac3c08743142a36344f78b209b1b1034345820b1b1a23447e2886b0a1650da50ac68b056e082c3228d671e9a1dcc50a87ea9b6f191402093e50845364666980c5098e35026c6c041081a1a2c15b820b11aa23443f587fd10d658742d894369b07065c0974d418d16082c3228d41081a34a45908fb70a0235c63759479286d350634582b7041619147a28d671ae23d3269accd3018a1914a228d35098e35047598f451ace3d3410582b70d1635c620987731ab71bac3f54d41a88a35046acc73902c63aaa6a0c2b70082131c6948fb70dd6347269ad445018a1cdc7618f491f8a34a620685111afe501ca1b4d1d8d16082c322840d084621ac43788d1280619cc3534cd38f561e7466985290e861e942958781288a03142f68d1d1d8e3b0c3b987371aae118c2fb8ebc9a3b334c29585290cb23b2c0628d1d0e6e34a47d94d1d8f561e7429487430f4a14ac3c080c50f5e1b7c23181eb0bda07642f980f71a3a3e843b986d51ab134a637584130d160adc10586450e6e3c047e2962b0ee63a5c33287ea99a7196402793929103031432380c510e60014a228ecf000e39ec4408001008200d47ac8da908c63eb4830824d04f23a9415680e70db227de16d8e34910303140028e39000e39ec3d7879d1102108c7ac84630dba118c7d6944520c209344fb88e510021964767804f0bda17cc11482a72c720374af948819cf621b49d2888108c63eb44fb8b13849a41824fbc8731b19220643693a51c7239ec4398f59110219fc4fb87391fa2058c78a488190d622047df8413288a3b3c10588730bde17cc375850111a21a14230801f10d6225c9d8804f049a089c31294191eea368c29c8fd102c2058c6d482751e29220602788731d96131c2648f591fa218a43248041084621b439b93a50cfe093411348738be217cc33286630fe103ce2d18d5480130b241588ece800f03140ac882928060aec3258005288a001c70580091c71001ea22821705a21ebc3ce86df018a05644149403105a21cc40082bb007e192c00388811fb63b3cb1c80e701c23eb46d4846302c203cc7e88507084922062f685ef0daa4f6c3548bdb17aa1a2c2d08ec681e73d6475980098d164f6a003c7af0f3a1b7c0628159105a21cc133803f0c961bfc00384f10a56149c2128f591e921cdcb0b400788ce05644168873007e192c232842300123d12002c0c5000a03cc003864b007e0aec0ac882d100221cc4408f93013202cc0738fad08d2108c7ac4881818a081c325803f057605645898827274a099c36a88811b6e19ec39b8d291f052c4e416887309e214ac2128f3b1eb2220634480990dfe334c278852b1ab513164178159807e192c15d93fa800f0014079800702b100260f581d91e7e03dc36c8d34800f03143d7879d0dbe35c401a804100661bfc58980071efa3d146cc964f08d23d8c4408f96800f07ac0ec80070a56131423480f71b063e72003c645008200240038f3b1ace1a2416193db1a5623a2262c645006a00042f685f10a56350472e8d730d121b54161964f27b6395c33184c49a8300cc6b044c58a7213146a04d838da634d60738a038be217bc5014b139cf63d642958d6082b3001407986ff018a1ebc3ce87ab02b21b7c7c98fbf1cf62c4c6b88fd10e861cdc27b8d831eb214ac2348d350db23eb26c1c7370132191c212887510da200c9d280b313ee0c4464f4d718a4e34a2589c04f0dfe3efc37586470bda17bc15382bf1e6206dc11482210cb209347ac8501084a21c443688f5274a27dc7e8852702c6178478a876d26f127de2f885f30e6e513cb0a86650fe11876aab80b682b31ebc3ce86df018a191400280f30dfe187416181591efa36dc72e84130dd61b544fb84691e7614045e3842513d621ac43788d128061a2c3548eb90eea0b3479149f783d617c40ec85ef1ef203dc0738a0282b3031432286ff162627dc02886ff08d235840ac49f78d12026420887af0f3a1b7c06286450be2) (q (ReplayFast.packedGroup 6 0x16c32483f7084a21d4407886b276201642f685f10bde28446748ceb087a168c0068120942327ec02d864907ee109443a880f0be217bc29c8e950836504c74180ff1b76066c09049fb808a011c0798e3c93df0d1474148a58ab60fdc08d879d0bda17c40ec81e10f5617bc4528e9d1b7606ec0cd8b0716162c242b087431ce9229602d855b0f3a17c43d5874311023394677851f0a723a52440c7371d2d21ce1b28edf0c6227ea3b7c28f2b9d0fde1aa83f70a0a1dbc28b8e508edf1dbc28b84f10be217bc7468f4504ee13a4b069470900f18a4113476f89e2046c0f385f10f5617bc28b8e8d1e8a106ca09947128fa0dd431889ee87ef13c41fb86290cb251c4439805b07ee13c43149471100e119c23485050c9637a47be8f971f7e11dc452940e87ef13c42f885ef07ee1dbc1aa88738a0a3992403c5150a0a3eda3b7c76f09d11fc6789851390fa20b21fbc4f107ed016e02d86450fe1016e6458c63197a2a6c28d8a150a4a105443984f10a2625ac508854501e600dc08d906100b609dca3e405b80b63a3c74e88812bba201c74888971b5532f6508854501e6144c08d81e703b25822440c05b0242066c4404c638ee2103464584f118c5322e508854501e6322c6ba85170ee1322e50885451aea1dc42068c638a2625ac484886d274a016480487f08a8b17c42f985449423144c4b580590fe200e43259009057a239c41788388fe317c42f987f08f0b0f9c3c247718be217cc3b84a03821604ba460c445002a4e4a02dc10101fe230450a86fb00b527ee19883a905d523062f885ef01fa04042778a148a27593c28948738be217bc37586ed142a504c02d45139406144c1aa8e568a273a3c28986250b0309e4a6d45139f4e144c02d8d171182160472b8675869a03ca2c0cfa71d1e19d450145139f4e3a3c03481e70f560c8428988c106ea092413c83391cad144e1a28cbc80b31974332866300b225ac7d38a110cca198c02c896b0cba3a3c33a858104f2536c314834d06a60d14460851300b519d61a0834900b6334c460454983ce07642a480f28cc30084199405980b2156c03c81e703b228442a4c11b02dd144e3d781eb1d1e3c7c1b28333066200841d493b7049501663318665153627ec68e86630cca27ec54d8c631ace00ec69186610c26186432e86170bc6145c1aa8345084a1604435887510de225c40787f72806016cb1b8a150202134409084d302fe016412686750a26005411082a70d4e21ca289d4191dbe3a3a02dc5f10be6322a02cc085010207bc02d80590a2615224fdca1100f227ea631c07918c6347432e88fb0cc619941aa85811d1e34d613b90609a4717c42f98d630896357a68ec163000d345eb278e8f19a709ec0348ede997b057c0034c8b9dba112c7414c6393f6284250ac5f10be63a542258f62942319943318a03800a22024fdc11b28f927be13c947292d717c42f98d8b089635da47dc5f10be6110a460c5f10be63bfc2258e86910317c42f9955490334e543f746d184aa09b46bb45818be217cc2c0469f85b208ba283cd090b56345a27dc04708450d6e3258047084621d441782672c4d03ce0798005018a1e743d58daf1bfe191427d8ddb2c0a0d6c29387431bde1cdc36a850686b7031427d8ddb06b61bfc6f4879d0be21eac0b187431bde1cdc29c84f71a4513ee1ad8dff018a17cc2f8844b1b761b4432286ff1bd2104c02796050d3e13ec47d88190e221cdc0b18dee903317b42f7876d0eea17840db8dce8da3191437f8de9082613c42958dd52c0a354427dc66504121914368435b818a37fc32286ff1bd2104c0f3879d0f56372c27d83771b760824332825f0e8a1ce4b02835b0a563754a8d88dd0da3234426586890d9736fca228de086b71bfc6f4804f0d3e318c1ad8dc5021604bc0db83471b9d1a7e2808d611ba9141e33186ff1bd2104c2f884f10a4e37bc29c867913f623749d888971b46234227dc5f30be2112c6ed8dcb1bfe03143d7879d0f5609c436f86d509f609e43a28739172113ee36a86630c8a1bfc6f4841303d617c40ec85ef1ada03c402f900911ba4ec421e853909f637bc26585271b7e32f45019445080e0c2c6f08dcf0d120b344b588d089f71bfc3758de88997082c322962c81e71e943ce8781000a03cc6f987731bfd131e19983be81e7001c00280c50f5e1e7436f84c701e637ca263c5ef098e353a079c4c70bda3554079859f025234da263c6d51bfd03ce0798b28889f3e4c2bf8fbe800f36bc002c005288a03144408645098e3c2c705820b0d16113c7138007099613c428c85251c4238542098d7089975114705864508ce385402089ee800f131c2278e27000e381400294451c1622040628e2d099634a46bf8e1511e21964231842f1002387c4608d6e899738b478586450d160adc1058d290ee6385428d8e210826356a227c007098e38144408005018a1e742f681d903c21eac2ad87430e6e113c71681bb1ac9113e2ad94451c161a2c1058f0b0c8a106427d84cb0a3e38842098b13089d132e27885f10bde3854298840d286e504c43584cb1c1913eea228e0b0c8a119c70a80410a0e142c21244c79102001c0029445018a131c72084fb1cde34a47288ecb1cca1a7c73594770c8a1cdc3758d7f1b622c8234fc0c5288a390427d8e6f1a5237e472844fba88a390434582b70c8a) (ReplayFast.packedGroup 6 0xeac19a4f01a7e23ea49e493e50c4e189478090092a0a4f929f8cfa9279203d49f24a7594ea2a141798a56a7cb2a541858c9ca01340247c153df860a0bc46054f839f06243c51e53dd8daa4caa8b6c11f02fe52828b5d16d22d54f6e9ab86d526b14f267d493c905ee0c3c1868a7b2a0a30028b6c6d90dae45f28b5d16d0daa45aa9e4c309061e0c348048a34a78f039c84753c3a406096c8c74fa99f522efa9d0c33b23494e669cc823090fb20dc43e87e49d330b6c74c5379a7421b5c9bc53a1a4121b648fb4fa99a863ea475f539d83f23f2a9bcc6d523e94db62b795889d7f3afc59a521b875a028435f51dd8f621ebc19983310756043c0f64d439a860c5c5234d439a862912898d031068a4012897c34524352cb6897830106262cb2897cb3305fa2e62804c201106b20d47f0c1e301e13f5ea5693c910d13f2e3e5952710d13f16a2e807e9f77017c47b4fb38eb251625e4cbcb0e0e2f227d4d5051f4f2e6c1808baa9f473e8c181830114893e8e5cc831714853e7608884ee9f2f09cca1d4f93846e389a41ac6270c4a1ec47af80f118c6033436347418ffa20d205cc7170e8102d638b963a800702e400180b491ef00ec47b4f8d8326166a7c1c30b060e2d8a7bccf79148a0c4c5174f79862a0c5c59948f780fe501446648c9819a0b9a36dc8c911ee1b6a7bac2ff173d3dbe1ef8ca09ed72eac1eb8bc29ecb0b8c3634f638e1e1c2c5f04f5f83a207740784f538076017455c881900fd3d260fe81b89e7f185cb0f4f3b8db22efa79ac06b088d3cbe3628d5a9e3f0104785d3dd08453c0625886c69dff199433e4ef39de60b0415f90929de7421c16191d09dbf013c1104edd819a3b3e0fe80f08cc30d943308ede9d7f0c4c5d54dbd80ba21ac43a886d272a1fdc9d28dbc8ae715ccae44ebd882251b275cd5f12ad13a96a2395ea9d4317a4ad14e99856e4fc274bc63d27bd22062cf888087e700fc1f94b218c9a2c82154c045055138063228e009d2b01042114e93806a3daa748c6451d313a3e32290089d1b1284aef41c78ac2071a409c3cd10253a2eaff91dc997b142c21048b3822632f22fec1f30bf922962d188a489ff00fc45944cf89fe133a743c64929793a0e02084249cff193c9de4e3f8c8a503271cc5a32b7d38d606a936c9c670f8ca8e412d8bb604b2716c5d90f0136ee2d394cc89f7195c27d423d856e36ea0a3c147047920e601c8838846709841194e27827e502a70fc3d12ba1147628e96128f0f1d843c34e1b87ca54fa70bc1f32a41382e2e494e69c131034a1b4909881a242207dc20b01f521a63e58868942312b45084df9823603ca006c00d1d4137860e881dd01ed376e1f683f5030e0efa6e0c649119936feae0826304e2404a6ddc0970d160a2a6d7c04f1b5706dc0974da3a77604ba6c8c72b2b15363638b8360911b17fc44684829b1706242cb4d7183fe182a6b3c1fb2b61359603984449ac7076c0e981ba89cb00840a284e49ac31a4c2304d5f8bb6172c2764d5b8cd2111a6acc06f03d908f611e83769aab09bcae04d4f9a9e03a40738fec9a9f415c07090e69a870c3c18b8baa9a8319941184d3786aa0d0c8984d2b86860d548974d2386860d5489a4d17848a09541288f0c99a751bc9b58248997b07840ef8c8b8dea0cd2631c5f3019e07b22fec5a30bf92dde45c889a953717942f48d42942b1b9414186b704951af635e8640942316fc22c860faae2183c0e881d50b321e8c9da49fb8f361e8c3c049ef8f9a1d0a4e1c201121a54ec2f79574914b05fc39e48818aba242caa485fa8f2307cc0d1475583ee1284ae6473d83e60692377c5ed0bde33cc58485af19f11b461aa83451c89133e0808daa88fb161c3c887ec87ef2ddc2b08b7887e70b2471f4207aa262c5a008c2790125003623e83f700b6004474689fb0c921094437940310e223d443a87f713de3a540068e970dd60d341038e870eda0fcc3888e9102d635dc75287e10d1219dc351420793de3a540088e8d0c92081c37583f713f6109443588971422134c43a880f0bda17bc1f98e910afe3a746e085e087e70fdc02d80111d1a27ec32484250da221aa103cea513de3a541fb805b00223a344fd8649084a21ac2678e9d0dd61bbc748840f00b21a2426588d11cfe081c1068e3d1d0617642ed83531d160ea416683f28ddf016c368c40f00b2511473f84cb1d49133e1fb80111d1a27ec324842510ea200c2ce8dbb0336133a2a1c57f274235ea267cdbb1d4a11c4a2285431cfd00464f78e9507ee003474b8059099e149474e86470dd61b446dd84631d223a9434480108da3003474b84cf0a4a3a7408d81d903c23a4c6dd81bb03361ebc3ce85ed0be64e7458544cf8c8e003474b805b0f3a17b42f887ab1b7615ec01e872f0e8a0e5c0b590611aee38f43689460801b003474688a508fb00146dd400d80b6156c02c879d0f5619244fd800d01e6001c71e820708fa3a54ae186ff09e23a743a188811c6511f6207853909ea109443593b1112e368c695400d93f6192402d8d5f081e01642f685f10bc617cc1fb842510d621d443893b1112e203c454800d142227bc74a853909a2133c4e18cd119d610f437787550186018409085690e7a05fc0f981cf0fda236c461847d0bfd27be2f885ef0836504c4f74a118be217bc08080ff1d2a56ec741400d93f6))))) (q (q (q (ReplayFast.packedGroup 6 0x5a16a8180cb0f621e8c3d7879b2d0a5a1e1438283072259e2b42c2012cae03d4a8180cf0aea0f0424e80c90196078c2ad820f279a5a14b3f95a31ef20decb22ca152c895a163d887a30f5e1e6c3d48e27072251bc0b686c70c72567ab3fcc1719360c0467d55a381ea1274a8180cf0192032cb3f86c70c72567cad1950eacff2854ad1c37b2a7f4e74b0053cd8bb227ea7c1c9a507aa25027bcd39d193d0236046967f1ef24f32172c7b10f5e0b8c172953e9ef3350c35d8f791f0501be0378446a79b0234b3f8d43279a0bd4ad15683819a0712b40c3232af559fe0468d432a225032b3ec0cd01e159ee0789609819a2cb29f2c0a103d902360468d432c124f92b3cd46f04955826a829608acef156cac4966d9a02158467656099a860234a2756018e0e328250ac66b050902360468d432c0258246a1408d9bf659b43cd8dfb0d7608041c880910976023450a4bd98ac204e45ec5675882a14b2046c229011a03d27c6c1fd1bc206ea4d9c41b083226cc7c68998ace7170c2c9497192e625c4a49565b83a6596a9e6ca4f060e2cf29c0c85707413ece2f28fb30bf941dea2c860097b3168c0bf93cc8d7f007c06a86be85574e0415549b7a0ee2f624aec7a312ab1e6c3c14309861226dc182895c86130c241868954a98f258c4b086409f4f080ca634d439f4e54446a18b9a80471adc35c87a91b7e05042b693ed0aae524c0118446ace3024409f839128b559be0f883d508112e6e5cd8baaacdb0244b234fa79f4e2efab20d64102e559ae108820f04fd59a627086fcaccf07dc2508600acc7127407a565d8bbe27ea49dc3d51275596e0f180f6acaf12ec07a565389ae1552b23c2872a5a543ab22c24b050959060a0857a9f4f350c7d3563b8c721b1ab16c17d079650aab13c4b101ed58862ed81c0ac33084410a8372ab3317a46dd8751175b22c448943d19c3e0f440be95988d832e741808bac8d7b1b0435e561783f21f2c1c285610c02151c4634dbf8ada36fa6a1cd430d762efab0ad3ed0c81584e5dc8bc10abe2edab06c23900ed2cde1be8b369d7f17842384d439d7e54146a141498aaa15440a48446a7db106c20b855092d30f0c9ce496792ce25a432048a3a7da3fd22a3c71902721e8c3d488a3109a151ab01c34523513afe35d8ebea823504496f5111a246093c88853c3a786099cb0145478a8e55ec25f83210df9580e12792549b7f135ca1c4d559aaa36faaf5d60305e657aab01cc0105ea29eaaefc18909d92e6eaef8b9aabbb04fca7f817502da042c2938dae9bf757746fd54bd828252f26fdcdfb2c06582617a82f314f558160f98a20ac0737ec5d595df85fe291a6fdcdfb2a22577c6fd96018d7657ae527830b1801577e6fd86bb17355776a888dfaaae70504ab955d18e161c1c5bf55cf828215b4ace473d8e7a17ea9efc55727be1542ae6c09d0541566e682870b19cd30ae383870f185523fe47f959a942b03e40658a14ab93099c1279024ab8f571c8fa824f24a1530ea7594c2ab8f099c12d918aa70b09cc12c826523253c069c28f00ab830ea414f55bf8e2e56c62f38bd0948b2fac1918bf894871f0c300435d9096214c1ae8a2f85b60e8a178d5b1145e290c18282f11499290e52282f9148528bead88a2f14620bcc51a55b1ab620c1c18882fb173156c6b20830b05ea2ceaad1ca4f05e228daac5c14b06f155d609c854697a30ff45e8549fa93e17faa02c23705014fb61398d23aaea348a69bcd3722120d148d2473da7da1cf27bccf7906125012abac34506aa46b243ec87d1ff155c62df8608aad3199433d55578b5e0f6c7eb53df828a13b2806d3df04e6099c806555580fe18843ef54d38b32164c0c69462a7bf47d4132905aa20f1f2ca6988689f4751eca1c4f758f8e17e2691cd23222134ae6959106973f15d42e7860c966f0f549ce4a7594ea3e8c5248f7517612cb659b93df165a2ec417c8b9eaa7f486c0f655279f8a394aa90c3b303d91b6e3e386db0c01547608981ecaa370f043c155178cce10fa3a6c0391072017c3a6551381d22a52a73c8dd1ca553660a583769c87390c4124805808e5862075c80501d53fe63338ff88393232c44785f90c0216740e494d8a013044c80454cd9086209c9b7481990322ae247cc1f107b623e275fcebf177d21864588860a7b3176ca714b37a7be2cb459b41c5840a12e407b41a9a7b2115a0d3c1a7038a06a2a5ec4310aad52e60be94a1823e5282a4bc2bd0576435aa02d405166951f63de8812a8f3111c06a82e69e5f506403a8f2ea8ef0e0452e546184e2095c8c94a6786fa299a62accc90702315253aca75061a0c3c17b8a4ca6ff4dfc96a86d525a54f260388248a127424c81d825b2031424e139825924513c069e490929bf73c04a3080911f510c766a08dfb0639500614c83eca20f441c1a291a29f533ea49f2d40127c951c69fc8378a8db3ea4487cf83121e5012a30d40d1f51517e13e9424a89f513c18682f71801503e2e48780a7bf4f7c17b830916795036a06940ea89f30641798c9ca86f064c1df53dfa7be2d8c1798b44a83301d41235413a972401aa07cb71060a3272a06c309061a2d6aa05d1110daa444a8ced2030daa4812849d19d055a424aa02c30f146d5006187830d14f54fee13993f18cca2ae49d7867ca7930b0c1579080a437077490d82e6a013) (ReplayFast.packedGroup 6 0x78c053938895db303c57683e11995599e3cd8fa690b7087416848518f621ebc34a82a52d2a02740f6479587f61c5c1c083230f2a214442d8d8d0397072c1d24c45865258ec1d4954104360b5a607cc45062e303aa73c1f71c3e17faa1fc5c513f5387e2508c92920b17ac4824cab843a0b5a623d43f217a038481b4c2187c22a2254fca9f18420bfc6554ac7988e2b1a482c7530f721c5c191891310aa387a05cc7c32cce230c4458483118e241474685e50e2e02e446b86630d1e1c0438488d129cd331e2508c1098b328ac5638cd91c2d310666382ff18812fc662c82ff17e15b4eb1882d0ada30bfc0fa8c4717de2ff4afb8c34943f0f541e18a1ead9f0f5c1e68c7c936b24c44c182ff13695b3605f80bd183d2fae62982ff17d530fe61f8ac0922f04fc0aa8916ad9715bc0b856c98606309ab1ed63d2d9232ba622cc0f05fe3112b64c2ff18515b0eb618a7cad8f1cdc96956c5a59e1ce49ab56c3954e0c0452856c187023162b5ec7a3290e233e3e1886783f2180446788672d795afe1eb8fcaad7b3f2cafe8a79878629e29b4ca2d1f95330e66181c926d12856143828100d22852b4ec7a9028e53fc06d969d00615aee17f939d07862ff24b4ca8712d229dab53c287050202241254ccd8bea2a1c56396a703f21f2cafe88651196554c2ff4987930e24d2575caff05fe2baa075c0eb0bfd311e62382ff1999286e1808a1aad73045c27656b78b821e02ad4c2ff06fa2fbaa3bd5a928ee2a1aad4c38b2b51332e57e8ae586062b92607cccb0606303a402c6571009545e031951699b7128466d56b58e0e1c2c5554a2d87ae0f54516498793720bfc4c34cb992f60bfc4d24c3d8f8a1f045424c338e0e340a558c2030c21294e6198ab114a5295661e8a54986730cc18182ff197130f661e83172d6930ce60383171865295652a8abe956329fc1808ab0ad5b008c64d8c1385fe305a011c56318260bfcad180231929304e2b18c150046304ab54ca932cc315842b18a8f00462a3260dcc9f05fe306a61fcc3f05fe3312a34d36919875984b544c3d99860bfc61e5369952a29ec1808a4e98875ab49b48cc905fe310a9b4d36928d15ab6b568ac48dc71b8c04056b586063022b02c1f92c095ace34487eaad63170c2778530ad5f0f545134a5594aa0c0454156ada6d22a1ab48c7a91d2e0dd4b489492ad57410407090d0ad53306417f8c9cad4f2b0456385af14555a961818c38ad4744fc1a992a48e7b05f439e56a1897611b20e4c09103915a7e1e58c70ad3b1ec43d7810f2a395a6e3dc8812a2f345e49038341253d5a6614a80a68f931f24204569784fa09e41bb569581425a1ab49c7c508114a368e4834325195a460178334a35f4c3c36a930ca227444c1a291aeaa835504b3c9686ad1f5a3c36c86d520b95a3e82d86d720d131ee0678494906b20d463d83cb15f944de1a19136ad1b4b8436a92de8fbb00e43ee568b8c9e3eea9edd3db0db21b5c9b24c678e2a1c5c633568987c23332b43c69505495a1667e870719fd59fe00b821b29e159e60138334acef19a42214fe183a63f82363c6250d8d323e9ce8c8eacc744e41a2927aacaf01d46ad4e97828e3a5a57ac3c307aa0f5c57a565185a20b5c1f182a4ac8b087432d563b8426083c16841c9acc60722a8dc9d7139e15844e34c5f8716317a647cc8f19f53de63e287c91a0107260e482012a06078c0b79657019e032c0ba80c906f63de4a8d55458602304aa8dc0f5097259fa7bccf790f52356c6359589041e567ca8c951b2cee55141808c1b182b158460a5545ab46327aa8dc7a30f3658ec3e5939d2a365512b1dcc950e16327aadfc2d307760a92579c10b15e5568e2b08c968d8f189c36355478f865514b004af395e65752aa2c1f9273a180446788672bfa54fe1ea8b10aa1f193c47b53cd83e20f54b37954503412cae1ea83d71655354e0f883d52a8e59ba65fc7a3290d2bce31e8332922f04f40ab96448393080404687a92a06078c06580c9019e595c635820f04363de401881c9072253fc193891702d92b8e1ea83c315c520d61ea83c315e50726a8180cb01ea595c100883518d607247af8a15050a058c0dc808d0436033c06481e31aa64e4c25c8cbe9ef318ccb1d4cbf92ba356c10787a90af6156420d803109c6358475f4aed95da32fa6a9d503019603d4b2b820118d607247af8a15050a058c0dc837b041e12742ad85752cfe4f346a98f791a022bb464f4d53ab46354cb008aed86020f541eb8aec9aa7327465fc3d507ae2ca2635c7b10f461ebc3cd9686942b1ec43d187af0f3659e20e4d6850402595c41a9503019e032406581e31ebe03d404687a3041e086c166950f039228540b686c70c7200c4a8c96508393540c067808d059a086c10780c90196078c1bd839107824e4c0e484b91ab61e8c35787a90af6156420d81c300620efc2718c6b1aa507266ad83c1093a156c3d186af0f5217d49ce857b0ab2106c0e18031077e138ca9f8cbf199a31f46558c5719921eecac781c910b1543e3cd96852cae02343d1878101ea0fa41e083e50c061674a8180cf011a086c06581e30ab61abc3d48d5b0af617242ac938f2a1e0dec1c895bf2d12354e6a98cc5060230fab44cfd7193d56feb448c6b99361f146358c8f8602305a635cc6b1a9256fc64756899fae2bdc63894b91929)) (q (ReplayFast.packedGroup 6 0x204e48b8755acc207e43aa47958d6e1ad410e82d12d4e0a94428801f02ca31aa3aad6bd07823f2a063c1c928ee04c466186b90d5e1ea461f8a9f14b22a1c53b8a6919b2031c3e581f906460f0c4b484090ab6218c432884d111e55ec24194bd156504c60538cc3011a1e8c1f29486814f330c35c808d03921ea405381310eaa1e5443383911c4e53fcb4b93f90dc21ee424e88131102233cb0048d98322166a467c2ff0e0e0e2c5ff8c37078615849ce4813987e2b1c3de88cf05fe31f44098aff28d604a4acb48cf8f7a2ff44098aeb28d604a461548818e0e310242acdbf0ada58523aac131014e330c35c81c9011a1ea41cd88670722389ca7f81470652106c4c387b9136a1e8c35785e50f8621544d889a7136626ec4bc87150ea21d541ff945890ab0bfc383898886530ca4b1d885490cf219c64d81311826219e4338131014e330c440870719421ae417f838b198e07dc35c86af0f5230741eb95fd273a21942ad888f0aae10c460880bf09052206433813119860234b1d870719421ae466d82ff0716236461b89892926158465583c12739219e60d81318262072442dc70715311e5616b82d107de0d760fd88508263330c35c80a706ba1ea47138131072253fc9fc87b9039230fc5638ab319b21e523dcc7a92cae15623cac7bd03922a1c0fc8a77130e0e443d494ff27f2023466186b52cfe1ae4b1d87a3102628ac0fd88512d3a0b4c16881852d2e57746c594e315762204554435d82620724357835d10b62a245418a6d14ba1ee42f283cd0f29216e0e4813106ba330c35c86af0f8a216c54e8ac314ca29cc2f583d70f29216e0e4813106ba51dc0468cc3014e216caa987c50d721abc3d488670ab6155c21888cf078221a4432888f0e0e2852467ccab2d51216e0e4813106ba51dc66186b90d5e241446783d714f10d76a3b8c3f158e296454396cf14ee29a443487530646217c42981cb06b904c666186b70d6a0234b1d81c90f5204c442d839129fe0ca449b83a905a2087448949379956244e3208707126d216e0e48a7b039204c442d87071585216e42d81c928ee029c661808d12260f041f1955310d2219444788cb03f21ae435787a91f96156c2ab8431142a385c5114a1594b654245504913811a0724b1d8cc3026251dc42d86b70d6a32acb30955303f25afc3d489370c8236fcb5a485b839229ec0e48a93039204c4a3b808d03f2241442d83c107c65a4c9ce88650ac2232c55a8e1714492416aa98cc290b7216c3838ab490b707e42b093692d6a07ec0c3952e8263330c35c808d2c7607243d4898702620deca3b94ff0652051c42acc4510b6524a098ca87158e0f5c61f87bd03f221a44328cd9119631642ff81fb07c61674a2940a799861ae40e486af0262050409f80a7120a2154489838b07025b045f58c49189a31443dc85e503ee0fec3a984a10ac21c5483b4913811a330c0a0813f014e241435781c9026221540ed891307820fbc370849d2c020bfc0fa87c52d26218c432884d119628545f58a451b19285630085ff0ac2158c2ce94e31845245e09f813d043a287450a4913827e04ec19781db0d6e1ad4b1d87a3195656fc01586410dc212740a0813f2c020bfc0fa891318822fac61895f717f1244e38388d985fe2fc4b0b8c3690ab30fc56396cf15365b443de8c7d181a32ec62b83fb0ea60c8c38c88d91226213442a8a2f06c52416053813f0282330c35c81c90d5e51dc48b890507821b8424e88cf15122a0c5368a5d0f7217943ca48cf8f8a233c54e8ac314ca29cc2f58794919f1f142f288cf0ac22ad45388a630f2b1d4c3ca490583920504053813f122e074c0ed8905037204a4b5a4905811a298410e81c9028204fc053891728ee330caa9890515122884541969b14d9241635786b907f229ac54e8a27158629944828a7294d75984b5e4a61827e330c35b8c0f2d4d28760a98c6a922f30fc5638a8714ee2acc53481f92bed029e09f814103c6074c0ed8cc30d721adc046963b03921e8c3578a1d199a0f8c535954704360b341df91dd0c7a029c2268a61122e0e2cb6087b907022fac6268c510ac23a3248bc6af011a072466186b90f4633341f18a6b2c761adc09f8a1d2a8e0b3410d81d303c6076c1df91dd0c7a029c2268a61043a0f04370891719965ab423190c125c2499c69492b494c330fc66c8a60aa8f04fcb534a6b811a1e8c666813f03c6074c0ed8cc32c760724a3b954704360b341df91dd0c7a029c22695932aa61ae43d196950e0e29aaac9c1c9152d551e09f8a1d19861adcb534ccd85ae086cb6a4a1d99861ae409f81e303a6076c046963b03921e8c357837b181e086c10e86e1093a5b541f182cd077e477431e80a7089a287453096ad2a8e5a12665cccb0e0e2fc2665c1db077e0c840988d8d109e212c38388cb10be310443487c329cd298661f8aeb158e2a7cac295931c2d2876046963b181e1e8c10d96d5059a04fc0e981e303b60efc8ee863d014e11341f18cc30dc212740a7815706f61ae40e48ccb199a5a5452e8a1d14ca29ac53085632aad33366668c3eadab04fc09d81db2c760b4c1dd8295066618f49c44ccb827e076c046963b0f46332c16683bf0386522c2988463014d5a560ed83bf064204c46c6884f0e0e223c52d86b31541332eb1d82d3052a522c9c44c0f82a604f463540a783b6) (q (ReplayFast.packedGroup 6 0x29662ec8788949b052c6c893cf135e51c2522c7a30f2e1b7a517c2030af21f543084a2b8fa61b92513c26509fd289602f86d50c8a09cca934a1f970e2e3c2d48ad6911b16b44464a1d84ae09c491b49758c9e3a520e3c59f038d1a5634a89749083195c4204a158e46594a4ddc203173d139639184e4936b00ec65e44ff8ca213fa4d9c7231b7d26c639594d8935f19c4a0c49178bce553a3aac9170eaa33f42ae8cee935b19ac79742b5856a09ac12f918e856b480c128925483930ad40e44755922e158c3aa491799c233942b08cdc856b245c16582b5058e420248bc917210e0acc85349178592245a4d5c06b1ab526a60a981ec934f4c5c919825523951cf639e89a718320be464e49a785fa0c4c60049998b66265e45c886e930f028c2c8819493030be41898c2892ff224c3fd4979870a2d324bbd28725bd25d63358f6492e340b412f901492d33fc412f8fe6926f24dc834825f204d24de13a825d24b5245e15b82cb232d244e7f0945a920b080446ccfe102dd233e0fc81f3159922362cf8ad49117018ca144881a3f614148874867a70a5724a094851967e2d741808b7a8f7344ec280914084d309a43dc9013200e097c80547b98f7209ac12890248f731ee481d426990a209d412e826923252146428918104c24702428c26d04a648a2420c64f0c9248223f1c64b0ca2195c99f47b984aa40623cac2611ea51e4628b850525651d5e3ab8fff0a0240023abc5170a0a41223aac55f19d51cf659e8b5b06022dc2384c11103291ade2bd81410ab11ad65b98b6f0ac22db2300d2d32446098481b44838906407a2a3cb7316d6158c5b7448389060984136918a890747d4129925088671914327933687ff4e240ba43d9859253921e7c6fb2d710f1e34582b7012e54dc05943c59e02350a1aec35d15ee2eac1e78c70873f34041c28c5c86bb0d741ec83c7174d0d7656d83c515e10ca6b20816c85bf4be49849317263243441f991ca8393435c93682b123a1068608884e8828f45c42809160826f05fc2d1879082671c5c1af4131880e269208ec8170341031e14882d0817b0a3c0c383e3077902ae14783e5059d029e08686fc812b385ca0483a680c3086c04782868047330ca7e8cc30d721ad4046963b0f361e8c3d480a700460e44713813f29fe051c098967f018e4fe43dc81c906520e7cb488095290e1e041e0859d00c2326cb6686af0f520fe417f81f50f8a0e2c5fc897f1302307c5738c312cde17ac0be886510be559c3f68d53111e1d5c3ac8133026e039c05587e3090101863cd87a307221ea4a7f963b027e1ad4b3f8147073e5a4401387810b3a521c1e083350d72389c9fc87b9018e0c8411587c306ba539c46188c527ce387c445885310821f0c0fb86e90d5e02f447682df00c215842b18cb5287e32b2030c1f7017e1abc446885311da02543d187a91d1a113403088d915f50186207885311da0fec0fb85e5023a1cf40be80ab2ace1fb41d0875700c2082c3f142df95f2329cb16943f194502f61538c77132e2fcc63980bd05be1acca8484330e123af21cfc62b073d0d7635c82ff198e07dc1c5835d182a3f2a194cc1b039302340538023027e04c406383910f5253fc190879b03921e8c19483ff150629cc51396af0f8a0e2c0f884090f02219442f859d102e214cb1688ed154a50fc55b43ff8652330c35c8023027e1ea4713839129fe04c49fc87b9011a029c06381c90d5e1f0c2418a4d14da288453f83ff02fa0f2c2b0871529423ecc53e943f1501120e1948cc30d72008c09f87a91c4e0e44a7f813127f21ee404680a7018e0724433838b2aa658147e58561151d0ca601183910f5253fc1908147027e029c66186b90f36072404687a3130e30fc5438cd906521f2c0fc80c710ce29dc51587810b3a17fc46188c510a64f9c476962d157650fc554439fac7618a410e954105a1031e0fd83e90f2902e61e588ed2ad6569a011c0c700462fac0988cc30d72029c2418c9b0e2e1abc17f87c517f2307c1e185eb17a230e4a1f870b184d008e24180c70262029c66186b9011a214470f8131018e120c05380230702023466188511895008e046963b198604c406384830eaa029c42886b70d6a09343d4839f10aa008c35c86c90d5e32fc1e083e90a8e0ffc05e80b91892313ca5c8aee81731c2c4d489ab0172328a2a3c97512ee300c5f98be5017e0fec05c439fab461f0c0fb824d0c02231c44083ff017a312c3e181f70c02231c46185e50d721b24357854702720e7c3f64547935e26b405c8ca4873f213435787171b1a235c1cf89990a8e31da440c979180e2f942a3c547292521460fb87550d720bfc1c58cc70d6e1ad4b1d87a910a2050442a835d10d24e7442f855b0ac6214c9f6855517ce2fd4ac7949309c230921aec3c106ba2b8a428c7c30bca1abc42885610ac62fdc5f48c2307861c5ca1f8bd1185d21463e18fcb0c020f0c4638bf717c6151c4b8479590a20b4a3aac9170f29120e063813119861ae40e48c3f19b22a7cac28c9f0d5e1ea417f95a917fa2fbcb5d83230786156c434886310ca2134447957b090652f461a40c78262029c66186b903921abc0638755153a2a0c5328a730bd61f1438b83c317a22adca1f88138e162a923aac1c914f6031c0e494770262330c046955310261e543aa48678782287c1aec35d05a5) (ReplayFast.packedGroup 6 0x18a432185eb0bca2ffc0208c0f112a108c435886d27624ecc449843717fa129c3698fbd1ee63e447e785890a9614642734bff97fe12a2607c5e90bca142c39b841f181b229c2b24bff8c52190c2f585e51bfa1b4c253889111264ec4436843727a6107c2858501180d2ff62f585e717f912a65ff84a8980f379c6d68dd90a3a37b2254c6431b42301c7ea851101d212a2603c643007622547dc86290bd217946068c031c62145c2128c0710e2146445485671f9130362c48f8b119a21ac9d984511fbd2ffe3218fdf17fe142c28b8fc902c238c25ffc5eb0bca2ffc20f4c078bce337a601c52128f52ffe436889317fd2dde2f385e5180d22562808425296613362f385e90dd61332254c5eb0bca12a444a841e8b67179c2f486eb09fa16cc5bb84cc8b67179c2f2877309fa16ca213c5e70bd214043758c03084d301e3b985b2980752cc2664bff8dae129a43dc8a910f511462f585e70d12114221bc5eb0bd210da5fec09908a52fe60cd85b497ef4ecc45b4bf58da6129a5f9c05f0871296e2ef8a5a89d3163427684e90e4656225f8c08728b52fbe344845697d700d403f4be980a64e8a041c57101052f9e3e385fe97cb1894a754be383f2441a008c04b00d200425cfc075173d2f46101860a97871c7c3a24ba7a6d6092a5cfc671088d2e4e5e1870717812d8e39385569677106c26c94b095d71aec9e08aeb05d12bee37a833095f3566c387870719c91bce37b86f30f690c6615d815904ce20a4422831895d703441514ae7a99a0c6244ac89510dd2b1e25b86e4877f1d841df43a3ab560e8a38ecf091e0e07b238dc71d0e361902561c39526ed2ace38f856b0e852a867ad93c51de92a761cb828094ff1c847c94a798f9a1e0251ed06b068a420a042c6a92a6a000a041c71f0aad0006042800101050526312862902924f7c2768021088d10f621e8b45147a0bfc5b14a31ac7a5b0a4dcc66d0f6924d60d582d69167574456341ff84fa4182019c1ff038a00ca3aed5f914f1175ea1a81ba83ff17540ee81ff0376175c019c033289a51a22ebc5d503fe12e4305816101e910f621e8317060228c221ecb3b060628d2172c2a52c62189c9c98470806707fc2ea86950066048c09382e5116600cc2eb81510ade07fc2ea869505ca084c09384050bda56dc0f68189030a06ac3ae829314ee181443b86731552118421e82d690ef557417686c52ced175e0ff85d50d2a0b941098033024e048c43b85ed0c1a175c3cd88b3126a05d49be8a7702ea04f410983ff1d72500249ac2ed0252053c53f86052b4208e41cc48b3842629dca5846958faa15e430642e583fe21dcb3e8033024e048c2ea944d05ca058c30685d70f3657c49db94b1126a1c1c4ec42e590ee17540ff82e50c1a05d43cd958085cb0b94168803302a20b940938123080a07fc2f6820f0d2a089c31594b1297e0b4a34ac033041e054443b81ff0baa17b4142823914ee18160938123080a52c434a42e58066049c0918877080a07fc2f682e502a2058c302820f2a5a08843158285296208e434ac1ed030a5462302c03305ca058c43b944d011a4edc066828728d90b960198127024617540ff860d0f3629dcaf89514806700cc36281ff0baa06ec0c281891ac221dc6b1816d05ca02340ee82e705a209dc21ed06108e10b9601986c503fe17540dd818510ee50d46b18579030e0704a2682e50d2a1814166886705062982019c1ff0baa06ec43b94350ade06140c381dd03820bb49db955d0ce600cc3ae83e9059a3f8c21e475da8a20a8c31395b308e100ce2ea81ff10ee06ec0c3818503ba0bb49db8033286a15bcaae86730382181421e4673895a56ba302c5d50fa20fa4151875d0f0110f60ff85d5037621dca1a856f03ba0bb4aae944d276e06242ba85791ebe06140c381c107820fb4166829308c211bc30288b31372093411b8a9d087a33943878d04887b1f047fa8d231a5619cc02f87e10fde4ec4789843d0bd61ac438a870718c2321c5e88cf893732a7453089b915370c5454b49b99542348a43bc5d503fe26e443b85750252538c3cd87d10c1607046b181dd030e06240c284ad097205c417693b704f601a4049842b15360fb24dcc40503fe17b4559814d1372061406881ec937307fc2ea8ab302c218343cd8127024629dc55a4935942626e418b8934956b57c401894b100d20bb2559c5d503fe07040dd81dd031206140c18ab528fe1834256857902d62acc1f48ae7276e0a4c2308ac295cf35845614ac796fa1c3c5c94a3f96ca28fc18b8b90958758ec53b8471009a10bc01886290cb20224034900929222d246918a6104ce096c8c04abb849e098c9144ab3830a061c0ee8ab3011a4eda55ac1ff0baa06ec0ee81c5030a06240c38d630f360bb49db8069156a182c0b884ad04f6024c0268a9b28a211c255ac79b0ade1814559955d05261264230846e956751441518627085e11c2554c0892c1929865308b74954319dc54e4a9f8c4a4e4a54ecc331a012a6e14995a495070e449bd4a81879a0f5c63a4a7f93b21c3c4e04a7999420f0c6434a77883210542384a73827e05b2538c419082a11aa536cf6b07a70f4c7b7496192c2258c0184a6b8c6201ba534ca8d19c6299618b8c9494c7024c032806b093129863838b7294bb01ac0494a5b87d21e220e5c86310be213442981cb06c1)))) (q (q (ReplayFast.packedGroup 6 0x4f52009c0130f5e1e7424e86e503d617b40ec85f301ff03dcaf940139f42004c7a680c50c9222fc73780f3008a108c4358875100621bca018471275a004c7a688bf1cde03cc02280c50c92511407f8ec71be63f6c3efc23d2c720c0c6ee476784e6020207fd4451d8e37cc15b8fda802703147ed84631f0e1a246f98099082222fc73780590c8a03cc07f803d00263674b278f6910fe1d9c74e827920c11d9e104888a802737cc45f8e6f01e600f407f8fdb0c8a01642318f870d12026420885f10bde17cc3b38a251ed2016c1048443088a1f7c0098631004220cc41184ef04663edc1ac86f106663bba512cdf3117e39bc079803d1fb628460708a24917f37cc458c35500092286aac88cc8ecf17c42f9805d00be2c7207fc10101fe1d9a43fc6ed0dd61d9e77796371f6d183e37584d28a9f025c2a745bd831a04622a7c54f0c2a184c2b5d3990515153e9b7854f104a185c9d6828a8a9f390c9b744e1935e03645cf44a791622282248c5c91a2906460c88490891f07ec0b742058b9a0814305445f83261da41dd41d3893a15ac3b3845f2ae21d9c22f85bf094e12742b5876708be183c3cc81d30a9e1e5c2f5860b03a216642478cce894f12742b5876708be183c3cc81d30a9e22fc25385eb272601442708cce83a716f4ace81d30c15183e2f585e919a2153e22f8a110ecd13867e4850f1c6112460c68030891f123c285850909ee3d2c2c48f42891f3d1c28085111f6216247e1445f8bd6179466a87670ad6129c2f185e5093a123c20d849109aa13844e68ce10d7a183c2a784410ec6190422f8497276a305c0f480cf0f6a2a4c43f830319f521fe2f185e510fe1f4c67f870519f9183e35e84930932117c0f18b630c8112462f485e519d5123e3b38459093a1d9c60985e90bca123c45f84a70c1e170c690448f8ece15ac24e8c1909221ea43d1848f2bce1552248c49d0ece12440f18c1e892312742b58c190ece15543d08491183f11649da449183ba12442cd4c198aa615440f187a9093112ce10184b2941b1f442e986088ecf308c2b5849d0ece17345e84767984615ac2f3849d0ece18243ea87d1183d1d9e611856b093a2ac461185d30bce1f5460f460f89e23ee42808505184915ae2f385e50c1e1d9c2f48d3b0ad61c2c2b88d4a8ecf1d9c3078c19094e17a42f28c35186e106c61c8c2f1a8a28346134c2f8ece306424e8c3f0b9230ba61fc60f186e17a42f2854b19d530e62f485e5093a4ed424981dd0a96382c6a24c378ece30643078c35093a304c2f285c919fd30d6387856a985f124c24a87a32ac9304e2c985950f4655ba4f3c1932a0d1d9e307856b0bca17ac2f48d0f0ae21c2c68c456b8c1e30642f585e90bca15ac61787671a1e342c68d84d50b8a3e3a3b3cc13185e15ac3078c19094e17942b6849d13ce27a469987670ebe1af42708c318b92164a617c60f0bce17a42f28d3b0ada349a2b5c60f0bce17946098c2f1a4e15ac3838d4a985f183c60985eb0bca30bc685856b0e0e3462617c49d094e30643078c130bca30bc9da849303ba105c2a587670b2a170c4f34c2f9832304c3d18c2f09aa59ca617c60f0bca3382613c4e10d79304e2f485e519d6183e61b856f0c1e16fc2f385e91a7a17342e98d1f0e0a34fa307c56f1826306424e860f0ade17ac2f48c2f0bd617a46888705186a344a3b3c493276a152c22081dd0b361d8e3b187670c8130662f585e9184e30c422c8c19187234442f28d0f186a344c3828c2e987317a42f285eb1a1e30de24e8a2e985f15d46834c279862116460c88bf094e3f54617856f184d30be45f84d5185e3ee2613c5eb0bca309c6854c358fa24f2a618cc130ade306460988bf094e179c2f2856d184e349a617c8bf0b663f7a615c70b1a9530a60678498984f3f542888515184b3d44b058e309833179c2f48c1919d217ac2f485e50b7e116468748958ca6225260cc56f1832308e2f385e519e5307e66f8cf90e0a33da60dc56f1a4d30662f585e50b7e172422c85c31a161c3c68d4c15854e2fa2608c0510a464e4a607c5111f85301e0208bfd27d6108a5fbcde7180e37646b5863117ed30365fe84c5898a22225ffc1611c6d2fde7448dec8d471a24228939b0d452fd62288bf716ed129e45f84a696071f4c38f8742917f127437086d90bd6179c2f28cd719f6284467a44a9892201ba253c4a70cb239cc6fb803f1fbe0b242f585e70bd21794214842d0952065c5818fd50ee616dc45b88bf2762200c41780b71d26000c27f800b1b420374126843914ba3db2581c5e70bca172c2ea8cf2895337dc01f8fdf059217ac24e84a908ce3e2c550835501c60d2c7188da102be3c3a254cdf71fbe17ac2f38fd508de16cc7dc84a91606116458444a98336530471844a789523d5c2f585e51ba63d4432d86d3094e224c4758bf51e320b2c46f4bf59ea217ac2f28f570da6129c44988eb0c86127437082c31bba3ac41668bbe91231c3c75344a98c8612a45ff8c0d008a22442888c0f083e21ac60888970999224631486431fb238ac5fa8c0f1122224c7e193b110da10dc20f8f670a0214747da4c0d8c862254606842318231274435886d2762224c21b8bf51f7a3dcc7e7854b182611ac22c8c1097eb17ac2f28bf4981b17a42f2850b0e6e30342124c138bce17a46744c118bd617a46684bff8952) (ReplayFast.packedGroup 6 0x26ac37c89af194a01ac049804b19860bc416b86c919920a9c025804d14ae31340bb82d10d5658c4342862f150a1a9c79a809908aa23a2664cca505e226bc661806b0126012c55d8153073232ec1bc83a905a11dae379876a998f1bcc2764cc3994a2cf265fd63108e12cf651b8b5b05fe2cf265ec3e3296d32ee336872b1d0932d655d816b278532b69ea81ba9957063cb4c4ca7959e51f45aa4ca5aa221cf2651c1f30b46527a643c56d287131f62e48460987312c4a9546998d320ebc1524abb9576518461c4455a76611d422a4a5798fa093c52b4c7da142099c83f49ab8d7226aa63bc113006131d60468c2298e744341a1913298d74f1c8f84a7d862629f21b6c36d2a412ba63cb86fc945316242f04841a98a1df43bf87b48fc728a417f8ae88a0747648fc850322190af615e8ef282ef1f8c420817698c3318436c93dc98c34ca436b933e9537116c9da4a3f953628fa562c1fb0c0a05c254dca9b158a0c446644aa7954e2dec1888cae98b30c5418b8b5c98af4dc48d74b858ac615745c24c2f859a517a341c041084621b49d2867d0d06199462b82c3185d315e39b925698a30abc16d868b1a82002c1454c4d989a096c1339194989b4824127925a91bf0b0446f4c498e6e484a622c5d90a69301638f85549303260460282fd195d294652882fb05f229f2528cc0506222942605cc0b230a096c8ed4c0b84ce093c9214a85950a099c1279248950b47b412d9188908718dc4214a5784b64242481c90314ae0bec17c8a8494af295c1888c0a844b09e41124c41808230fe32486651e1530e655d918104b6470261bd6b10a692aee1338aba986b1aec0114c2f90da21bc9d294031e7e19f2613c7991fa5309613882632405308e06682ec896b033c35c84b52769307e0a0871f0ae2155260cc1f30b4617fa521c1f71485305e3e794ba982715d45e841d1880a080c9d4856f014653dc01981d097f704fc9e442b987820ae47794bed9a861b7a42bc72b2b150f3e2c483ce90870a4c9b343cd879a0c8cac788572af520ee2e787d10c1920ce33293a685bb517433f422f84b61b5416186650c8a0e7416d883b10664e94421822f0cf60e1416e4be783da05941ba4a11806a28425d4c487173d2b0e1a1835106aa44b2520c72115851d369cd8bee8e3b07cc2d18be72a92161a355c017009653c2340c26d0e990ce619c8a41062e2d9a19cc313062a2a22116cdeb1f9a08b473382c9007e0ce41228401080a093c27f8825105a4eb4400839d1d8258c47408f7e845b08b414f8bed1e5237ac7e68be9059a3b0412282db047a4eb447482a71826587c7e343399f9a37ac3408e670ca22ea42008bed1e52065c1f78c131f820fac153876d03ca07a40eb81df0806066c3558e2311e656344178ee909fe0ce46cf871c8d0310045f68f29032e0fac1668deb1d821a043228fc697532fb47948401032e0fac15383ef0eda09147e6864d1bd62fec60986a511d24eb45d48e67059a0e747604c138802101434586891d8258c47bf4bfb9f9a2fec36b8f9897f708b4234829e97db2fb41a98e2297db1004201958d067e3ba2116c22d1f992f662888e8297470b6c55c4681856e091420083ef0eda324447493ad073b0b6c11e422d845a13c428085170a223ebc7118fc11c7604347748343067e2f64733422d8c9e10342008403080a08b476096311efe1a246f58e0910d60e7471183551cce0d141a98ee91e520cc416686372b810e7612282090d023ba437688d10cca3f1a116c22d073a2e8a116ce23068a08b4774439d9752399c6f5810d1c763ba469494311f820e742908bd99b5e3ca2116c68b0c9e1074206824504121a0471d8d691c463ebc02080971c120404375886b0fb64eb4468822d04792ea6200840306aa0d0c711958d1dd12e8e7d786eb0a023f1c327840d048a19942658d5097430c8c93d4b9d8be254c2563c7d7158d1c260be83a08c23063426e85948c174eec0978151297d07460f081df03ba076c0e886110c161e642df87090aa91e3632b8e82874b1e341d247b98f862f62361c0cd11924edc0f686c327910a7614e809d27c91e463c887b897330f3c75a4b97836e0b5a5cad2b525ae140c8a14b638baa35c258ecd91135e26c2512c4050fae1aec3da48bf8806050ca8e872106e9222ea9e81b88bbb524c36f43259db608c214fc29f1ad23b5c1928dc71eaa10043d8879f080610147a786df0daa2fec1918bec853f0c947578f551b8e08f49d688e90d160a7c15385dc864b0a7c1928dd11116101420096311e6e3d54344829f054e22fc19b488b848a096c7a743259c9a0b3478b8325067e3b5a43fc03d033202da2eed61f1e9d0cde328861f09fd0c9634083531c210a7e43f888b0602100420285dd053e18dc201829d004e0cdc76b8f551ba20b0ca288f3708221a1412282090f621e7c7a786df0cca587c3228ba317520c94474488b9eaa222c45fc6d51e9d222e7aa8dd105861ec43cf86df176121fe2028f550bba37441618403172a100414f8637053a009c19b8ed706462e5a2eecf550802100c2028eaf1b8e0abc5cb8b950bba563444545dd90fe3c5c2018405172a10045cb8e110bba222e1918ed68bbb1e9c200879f080610147038f4107da0fac28287810bba2e7243fc40508022e5c5cc87a70f3e0f041e487831741208e0248da3035a)) (q (ReplayFast.packedGroup 6 0x105c20d8d428a0713c40178415003a106c6d5916e89e707843da44358592472a1b9c72106e508be09882a70c5600741144131886a105409884f30a06187c13e8279266e4ad492087490e7225b41a392ef26720b34117926e8a0704c4315801d044e10642818131086a4d2c3248279049a13cc9a686d50d05140e281864f0c924d92281c54f0a05187e6f581308a9f13cc04c8041026218ac00e842310d621d443793951006500c0598831044e10d420b824d04f21b5418193451ff24952281c4f3013201040988435082e4d1c211886b10ea4e5440180b30a06093413c936524ae1a0c1818ff88a070374618843489e704c4315801d044e04c421a827904fa43046f989a4826313cc098861f082a106c2a784350a06057c6ec461f89e604c430f801d005e04bc6ec46db8bb211c230fc435082a106c298815f0a070d2c31e802f082a1064a0a92b5066a13ec1cd83a910d64eb4962943324cd13ce09884f30a05153e2ed852c8a0710d41a58355254e057c8aa44f386a204c62798131083247ac20a91d9240a193c344842310de500c8ce86a68263472c20a91d9086a0114886815f026246f2279c41523b2153c20c91eb211e026420a91d909e6108443a88030166037443593b30a0631ac23892050b9a52d477a86c908ea12f2281c9c109e700bc20a801d083613c42798503025e06dc900454f8082423a261c03f0a9d10ee01c86510c3e4dba21ac415086a4cdc82584172646436c5089338886b269421d824d082e10d432b880509860c2c7f68fbb21bd10d621a8417201e4784847805f01c2543c90244c38576201221dc41508322564188831312525a844e844358c560074114843b086a269465c8f8307ae0f0c4ec8e1b133510d6315801d04520a9c1138e11082e106c4948fe10aa6271c07a891f0816106425889bd086a1b6c82f8fed0986026482a44c3808202cc3fc88030fb621d426184208db724a407a84bb13a212c44de86b10972273c24e824d2a1e23dc32486db03f2269221dc43b0c56007411482a7044e0934708841920824c0401d805f1c3e01fc3f987fd1eb6434270fd6ab087718ac00e8229054e089c1268e1108320b3421d8e2301c2438c85590f70d12193c70f88cc9c4741547f6902b20ca1a24020864f0846387e435886f275a500cb2f80fa8877387c7f6902b20ca0104b1c864f0875387e01d805f00fe1fcc3fe950f21ee58e493c4e118c56007420b841920a64d0401d8229054e437c9a380e10132193c4504e0b854e08a26eccdd913811f563ea950a9be70df41c5898b1482275a6f5c62b003a089a6eec65726dd376620a841b22bd37463d087829b8f10542ef8472892712bc20b84190925357e0a08d5e9b7f12c463d43dd87ba50aa1dcc0cd0c7a00bc315801d051e0f9405582e70772089c11b83329b43105420c8d9f8bbe11c26cec08d29b935c608d948a9ad31ea41744d5f882e106c2b7855292cb106420d817f02fa25944f3895e9ab7106420d899b13ce27226a9c49d08d9284e6a98a0b0f8e284a6a9c7c10f8628226a8d1ab067646fa6a5c28f05a5350e0a085528b731f5c2dc4573840615ca618c025003a024a4a8c41908361d7c61849258d8a105c20c80d90935248e491831105f22492491c92305fe25426a0d3610a024cd269ec41b183d124e35c84929a6f105c20c86af0d62126c4ed478b81b21e2a4c7c98f1d6a278a66dc351235131de8a791570afe454a2eec6250c6217723a9c17d03e61f0c2b085fd1186231442993e711da0d140d146f78dee139a22ac3952a99052e66d845502961d4c63b94a91a532cd468cca3706162d6a688cb3307162ce263bcc770295341e0fd95b699b7052c63b875308aa052c03594a90126012c52b8c4d0586336652383111755138627093b699a312bc5cf475382961d4c63bcb9f108312bc370475388aa052c3a983a300d655f466a94a9088e078c049866d009652ec3e788410aaa156c2b68cb5116521060a584552afa52a4035844719aa0754a10828f29761f3c049804b0092006431881dd05ae21041f74be795ee328404a8c709083357c0dd476bab5623e23a9d55d2afa54aa1d1c7d3297507463a983a28297115466884052c9e01ac0a5957d19aa54ac2238d5b03ba07540f180cd0c6219b417494cf003201243b5828f066a215c42081d10ae21d0a0e8c39902e215bc0e8484197ce21043e881d097cf1f540e8484187325b2c3ec476b80d6115466a80cd28d9074625e95f31a6d052e22a8cd100d613844d6938718ee024c00b8019009a2f9c0a594f728d9052e5cf845929921a6c2438cbb2aba1014b27957903a2052c42082d68297052c66c94af29fe05ac2aa87d90ed61ed266cd3f91916307c3ec4be788aa334463b806b012655749c38cbb135a1384b27804d080a51b4a7b8be708e20b5c0d78ccd0b920fba5f3c14b03da2f9c0b393f90aa9333600c8017035e06520e8c48703a131deaae9387197611545cf94c9135a1384108964f00d6105c63b4a1f86a20d4c19f9100911b223450f4c7782961014666820101164f3c9d4816b014231dca7f4cd5aafa356c1764cd180962974066820129b61894b138f348d571aac54a8311193933362028201011607b408880a11569332e2e685349993473c12d918299870a3c4d5c3ef05ad1aae189831514f511566528cc31206) (q (ReplayFast.packedGroup 6 0x17d42ad854f2a35030e06185cd051a546c058855b0c5600741138137872e1d22061c9cf13820bcc0cb80b10186174c4ec81a7026d030e0178415083636bc8b740b183460af42ae80c3034a17a429b80b10642105420c951b138252bc2ec85db0b86262c4ec894113920ff409c87bd08da05fc0f9849d095e12ec60c89bd039e24a215ec1a5139d030e0d289d10186273a0d3c3db1349030e0d281a301620c8415d87c70aba17a429b951b138252bc2ec85db0b86262c4ec894113920ff438c8e1703e61d4446180c3034e235a15dc4170832127424f84a5137a31ec49441cfa93a230a0d3c6af0f261e3c2ae85e90b3a156c20b841902fe1c7429e87ed017634dc24d85d913c20af44d240c38f8e127c35880c2834b068c05883210bd2174c2e685d50b7e27644e08941139236ec2af817f116a275ca578a2f131612e425683fd027224a44de81ef017e207a061c8db11963062060c317134902c614689c70182069c17983490162176c2ec894e816303040d382f3034a030c0e78041057602641a484f1084221d44d28803016e0c2c058434987a20d240d280c30a1627021e8c3d10aba177c4a243d18bbe252a1a4ca0f0aba27c2179c5d5128106961eb89a4818303040d1855f1382173406081a30ac2157c4f485d90e0e283a0d1c28d138d030614681a7018206940d185cd13c5068e0cb813705e6269209bc4f1005e105400e8137034604bc8a542f387b6174c4ff41a5818206944d283db0ba627620d2c0c1034e17340cb80c31382068e017801d083613c40d240c1832e0a340d3802f003a106c06089c70346030c4e081a5826e13d4097915283470f544d24137882a106c27c850d25d90306146859d0ab6106420d80c1026e27d44f981f313ce17144ce89ff1ae20f4209bc0c1034e105c20d81370346073c0d2853906a242220d2c3512119068e0d181a50832106c179853906a247a2179c41708320d448ef41a5834a14e42788415082e0bcc1a891d285e70264020842110d621c49d988f508ae185430d83e10e21069627883e1082a106c0d2835123ad069604c8041084221ac43893b311ea115c30a861b0e21068e278841708360aec04c80c30082108443588712766225c47a845717de185430d868d0d1e4c4c0f985e909e2167429c853b09a63c7408081050346204446b87bd0e21030e20a84170836030a09bc5c31401030e976853925d1030606180c113be24944c189a509260c0450440c181860a344d280c113ba24944be8419026e24b425a830113f104de49282ff12f903060d380c3134a03044de892512f5030617f83d5026e02ec06081cf0f9607cc0bf859d082e10641798301034a527c24e849513790696278859d082a06920e7c4170836432c29c90ce834b05fc01e80b30ff6200c4498875095610840e791c4826f069415d87cb07f207cc0bf85e705e60c0440e87ed27ce230c45281371832026401e80b312fe12aa0d2c417083614f429f92f6818713c414681a70b3a176406189a5034a271a15ec3db0f9607cc0bf8d71293d073e3e581f3293e0d245f141a58f960fe40f9817f0bce105c20d83d50576069415e92f70a7a160c3f681cf2aed0af623e84772aed069615d84170836069423f858325ed06960e687cb07f207cc0bf85e7082e0aec0e7847f293e2f8c1a491c6818705fc2058415082e27d44908a0f0ea226941fc81f107b60aec15e881710ba245c0d181a50b0e11fc01e8101238e4ba4061886b0f190af61ed87bf0c7a18ac31c863312221dec16b82bd12cd073e15d8417083611dc23c847b25ee073c29d88da8577105c20c841b25e614e497f428d8ab6153a0d3c55b0a9e140c4e0855b2916069c0db828d128e158430f428d851a069a156c2650fc10a360db811b078216744d2838b0f8a07c42048865102e1c1c15d86830ac21a441568a06834f0f042ce841908360a341bd85d1023606dc4d281a7072a253427d8865102e529c15d89a113ce281227dc86911f259bc5058a170f6e26ea0d3c1b7134a057c08d837b0782167431e80250c662d440d38397049213ec4ad89470d062054424870d06ad1a0e20c841b294e0aec4ce89e713e513ee012863304921a0c27d957b0e1a254a27dc0250c6609244d283c10b3a213c425881710be21a434884fb057624e4386c265049e405a348c3c10b3a1dfc4dd85c51296280415dc1f102fe068a0d3c3c113fa25344ca868303e255ec427884b102e217c0d381a3294e57f415d896513420f9450b45d18ab6522a27dc3c1134a0ab44f98a07132655ec425885f10d223e450085d112910ab620c841b13ce171c1f7428d8a060f042ad863d005e106420d85db0e1a0ccc19a89e7051a27f4390948b13e6251c0bf84150832046c3a395d70f6e27d46a98ca2851b18f4017833507520e6c20a841708320a34156865506964af485c925f255e026474182b10d22593443542ad882a105c20c91d323be466484486531d0621ac9d682ad28650a3620a841b0a720a341a591d7211a466ca1891fe851b105420c841b258646ec85f9265256602641588691051a4fa427d470d882e106c386868306961f6a386c5d913fa52bc4c88503082a105c20d89ff134a0df493e90b124fe4a1438687331d051f6e93f853925091a0e20b841b234e14e48d1461f8b9a252a23ec8af0bd214e429f847c8a9f) (ReplayFast.packedGroup 6 0x1e4e02f80e91f8a375a3c6c5511b221c8c19944d38202134a1d8c3b107dd1e1e44f88f08ef71ea43cd87448ec70b345f44669806e02021e6c6691371069e1e681a6803b007456245dd803a17723adc01d2b051d4e00e88428e6700743b14191803a0642390c01d11151c7600e8ab48e370074a9e4715803a1c6a302c01d0c091c4e00e938a87ff00741ff46bd803a1af2386c01d13851b3e00e953a8d5f0074ae94695803a3ae2348c01d2ba91a3e00e8ea48d1b0074a8c4683803a567a320c01d288d18f600e95508c77007448e4639803a4d9a319c01d283918ae00e875a8c3f00749c44615803a4e32018c01d006117f600e864086c3218c42f884d10a60d822fcc7730d510f1617182d10789174630d82188b8f35fc6d88b208b8b173460945b193aa27342b089c4882f105c23645ad841e084455d44f3848a39c412f8e46845f077c27941f383e608ba060c5090181161e1f295228b070354554446b8c7e11aa2bec0471bb9153e3298bd88a7f04f45f8453d8bda28920e9c1d31c3914ee0e98f3c8a6f074c6ca450383a63e9227dc1d31f3d131e0e98ee68977074c75d44b583a6397a255c1d31bc5129e0e98faa893f074c7bb449583a63e52249c1d31ec1120e0e98f9a88fb00741d294b081d707dc075431d84b60c72235c7251d2d10f610a8af288370ff475044198c7e00b4a31915f137d105e23985cb08c1105606793b488170f0c1be8ba086e70e4c1b943fb83a63c921fbc1890b8e538a041c14101050f76107821110cd0f462368c7d08e50efe1df83ea879b129c48543a58c7e083c316863b0c6a084c780963b298d0d861d28360855f0abc4fb43b9a7de108a1c2d49907ed0d2667f8b0b0b5233ca186ccbb26ed0c26332864b04aa19fa15dc7a90f361d0a098ccdf18fe339c66e83cd18b5030e02680928183142c27b932e8163169c2d885ad1a9900be866930b03364542015c903087900965538c5914fa28e200ec01d01860c344d2401d870a0d2400e863d005e106c20c89e7066a15f42ce80c3018200ac05889c71ab616fc4e782bb1eea231c4269681295e262a00ec0b1026200ac2bc89cf016204c40158577070a0c2405881310186271c4e489c109820aec060802b004a18ac319801d08364b341cb816b072a089c4ac824909050e1669e802a869329c4184c0b1026200ac2bc89cf01861b2418484bd124a24cc4d24309934a127406180c101624e7418083c107ae0f541e18309069226244a789a3019a38ca1a4ca770bbe0b4c49e828f127d0c2649d896f28ae257a061c309069200ac01286330186092c4bd8397134a0a1404882ff1251030e06189d086130d244ac80250c660924315801d0612089c55d430981620d244ac83b9061204c40b5834912b200941c243b98772269406189228773009431982492952269417c897a870b18cc124862b003a089c433434993a200ac1ca87210169069e38c81a6851b080c2e98694845f16b4b1640c3874600aa060c0c1045e269406189d1060254144bd40c386f600ac4d287d301861c843a240c1805624a40608cb907462742117c959071226920e3c4b901e902d63e98744805708bc015828d128202d424989d0816b0f4405a896307722694180897a816b02c44eb81c7139e02d46ad840b118a4f9c0f9847d1382169c0bf83dc851b02d44cd422f9b420f42015c1c708fa02c4015857b045d00ae0e383d1005618e420b841908363ad40a085590f321ea43d08385069212f4492849b051a07741fd82a107ca1e0a1fdc63d005e131a1c2c41708360504af18558838f357c1c280b508fa071c4e0438587a202d423e802f004a00ac00e841b29a2174c4e08d5b1252266c0198787128225842d380ad21dd0a3605a899f12e60c0c49341c7938e13046ad40b587a2254423e80b5038e534425b828d125603044f6428d816a071c4e4828d13ae0e1425b85a71abe1d642f383fb13a2271c3e086b10e2a2eb44854385816a00cc4a0428d937a071c25680b4838f02d420a84190ba611aa05ac0b1016a1f3c0e38385026211f420b841b0519124e20a84192d410e1620a8419070a5a844974385861626920e3c0b5134a071c1a484bb12621f3c23e80b1082e106c1858131051b578435b41c7838e11f44e041c7882a10646cf89410b3e275c05881f3038e102a05ac9d1142611f405a89e5140202c46d0894903e616b4a4781c7918a4f9cb1640b5816a273a0d3c4c12ae902d650989d708fa02c40608929051a124c35889db038e167c4d281a7070a52b446386cf0169124e50989d708fa105c20d8493092a1c5438b898e892b0fec0588fb31b422512249ca13018224a4249849f0eb2179c1fd80b10b3e17e446188d70e2611f4058841708361adc117c131045e4e0a249c28d0eb2179c1fd89d708fa02c44ed81c70b3e069c38b88d71f66230c4a185f9093a371a23fc1fb037111f61e8841508321b6a23dc7d1137511e661a86de87970f2c2d1875288171f0c2fe43d193b21c1c4eb4349882a106423642f38122526a15ec38f2aad0a3620b84191b7d073e3508f5a834f105c20d898d1d6a2772058c55b0a9e0a342ad80b1034e1f544e741a7839e069c4e3428d938e15744e081cf8836156c0589674834f275c2af89c0834b07ec0dc81a383b605c2061c37d131502c6058862b003a089c2ad81370186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa62f785f1056e37e428395bb01e60d4ca228f23007a3c9c0628647055221bca0185f71b0209f4a1282a72cca3cc22fbc0c5116a21d43fb87670189141e1068ed506a6383215bc5f7056e3bec1a88353118505ee04b820b00ba05ea15bc5f70bde17c41068ed32b763c1406286ef0a0e392407985051b96232c7558f150bee01642f785f1041a3b4cadd8f050dd6104c004801309960adc345886b11d23a447048f0308d23bf2465c2cd07520fb2283c5f70a0d1bbe2fb86ef1c92141e1aa85068ddf17dc2f785f1041a3b4cadd8f0511963bf42808f150dde031402c86eb0826372c704886b09963aac16683a90452005c00c82a30c6e0cd2465c5f71e2a1db4062864700b217bc2f8820d1da656ec78286eb0826141c1aa8e4917d20a9c1668eab0daa132c34596248ddf17dc1068ed30012004c4658e490cb60d542168e0f021606dc37748cb9e2a189c06280590bde17c4add8f050dd6104c07986591dfa4f4c43584cb1d560b341d493f3004e0a8a461c0f31c9108361a2820c8e630a14830420d841a001a0bdc17b07391bc64618080841b17dc6fc88cb068600240098df90dfe083473286f10e6237e40628647123e057c6b9491f84e6247a398c5f70e61247e00480130dfe399420980590e6e19fc46e890391a2240c73d4005800a373a33acb85171917de33a85f68f4b399429c85448bef17dc1a5834d1c091bbe295812e8bef0d2c08d81e1800a36d2004c1e10012150e1aa80068013078408d8005069600246e541e18a8637e40f04543801239246da834d000913269d988970a8513062608045007635ba260ce15006e361a10bc05b0189002648f80090b3a1e940f3879d042e057c6b386ee842f130410b891f0012167449144c18992247c26080090b3a248469a85f7124714bc25f852c8bef247c73584c10456151476585f69243247c004859d1ca237e429a44c9801213c4260841d0b3a247c29a84c90c5258ac7358653083e21c447a86e9018a1cdc5908e7a91b758bc23041e18b3a1e943ce81d903c2236a48fcd1d0b3a1e943ce81d903c2046c46dc1bb0ddf1e0437745f79cca14e42f685f10bde33a467588db0bee118c730491d82be0a0a48bce7519ed1f9629c87e48ddf17b42f783490dde168c2d08b109187230c6b9824f1aed230e12c82651c7914b62f785f10a5a56ec4618e208c1f2fbc007860e9223158467848b18dd61bb44588e6492071a243458e5d288a390247cc5f10bde3b8cadd8f7c8d9717c42f78ef72b763efa260c4c10d9522c6b1b8e448d972abc062859d03b2078436580050336046c0dd88b10b3a1e943ce87811cf61b543b98b288d9716743d2879d0f0237fc36a87731a0503fe0f585ed03b217cc07f8de48983130413e8df90d9603ca476d3a51d1d1b2e0f585ed03b217cc55786cb2c7e03e60f585ed03b217cc07c95f31b2d1b2e2ce81eb0bda07640f085f3037603c425e95f31bca066c0708a22898300243d581e71bf21b2c1bc84c10f9715dc1cc46cb801216742f885ef2b76418429944c18b3a37e400490610a690e3e12d80c487070e3c1c142b38bda17c41c28b7c8013247400484c105662c02260c5ed0bde02c4260859f0b4a2c9a260c5ef0bda02c459285ab16450ace00485ed0bde0acc58a8b16856717b42f785af0b52349a004c59d03c207640dd82b31bf2570c08d859d0f4a1e742f78005098200243c096591bfd1306ae1811b000a13f46f4444f800a37ba159c2b30b3a07640f081ba8567113c47c811b2b860acc1f484c10f950aceae1811b056623b42d2844f0d961f2a476c44f056623e42f685ef17a60fa42f785ed0e1e35323e5c0051bd1141e0028dca889f0acc47c85ef0b56167c283844f19820fa45d745078be217bc69f83e91799113e159859f11f2113c1f485ef1775113e159855d0b3e16ac47c83c103d617bc283939d06f60e245c59503089e1f2c1be8c688f9717bc3d787ab2ac20bfc61d450783d612748578506856717bc66f88f9078216740f585ed0be207640f087ab1222245c48e8bcb1a4a56440dd8c8919661d640fc87cb05663194476837b07160e2469c8b7f1f26540c05a8a3091db32cc2f88d250f961d640fc82b318ca079c3d5886910be214c476832106ea240c1bc491d8b3a592a48bcbc507d234ca488c5a10bda3382481c11b06ca37e40028db50686371247cc59d03b207840df44c18bda17c42f78bcf17a613045e246cb8bda17c42f78d451a9a130469945078be6141c2cf85a11a1a128455545078bde17cc22784a10a0d113e55185ab15790ace38c837d0646072c20440098566113ca2280091cf60adc720444f889e0b2446d42b39bfe36d46f482b30afe1b2a46dce5d0afe3992398ce6b0e623812465c3431c91230e1aa8e648a5b1b4470283431c190c061808ae2899314d4264852c916b017402f805a915f3d14b1b8ed8914b223c427489f8f521be2279cd1709e51906320875a9127444c1aa9136911702840b289a890c326bc6c840d781a6035c341478d8cb254b20a2c78d028a154a425c1c313cd210e1aa912a903f1d7ca0741a383f6538c09481a28f8716a43e1481d99224e6c04d407380e635620fec1fd0bb6205638d81ba9023029434d82a08fdb07f40dd47e183f652040dc47db868a46823eac0d700611f0e0bf94ab10c223e23dec06b0185) (ReplayFast.packedGroup 6 0x28c04f81e68e6b46f4127922485f3293c53d82f9146d1c0e1aa91508dff076419946f58d2e1182379ca3709422da2378c68908221934375941b10610ebe16b82d107de0ebc36846ef83ce016c0aa852e8c474fe4a7095ba8c1f193434484110afe1bac46a86231106227430746e7858e1b9616290f68dbb063c01846d180fa1e0420083ee8d9b04a40fe46cb86aa31ca361d085237e066c881467581ee378408c86908cab2f045dc8561177916862d785a1161118f60c7818b006118ce01a961a8c17050c08c460583aa54322ffc403027e016a2fbc3932abd17ce202814103f6085c9d4816d011e1c6a2f8c201019a016a2f7cac30fb644122f6cc2914c5178ea41846c8b830ea49fc45678fa2170430645498fa2174c306454584060504b65407180e201b402d4543822e1bec76645418a4256f2296c647272113864d684e1135d051e0a384fd0a2245721b6c0ef01da04fc1ca94af00b61c34156836d0d5e134e05081948983028402d407385c65a1a002c00500e50f3600283cc88ef0014445444f800a2bea225c005195910e60028cc688630014683401d800a00721b6c00506d90e3e002860a853b001414e42b7800a1b0a159c00510450ab600288be834300140d042a9800a322a10bc0050c09083600286f283ef00145d341ed800a533a0f5c0051b45079e00293d483c3001466941d9800a1bd20e7c0052b6d0446002811082f7001431e4105800a510a081c00528dd03fe0028e8a81f3001431940f3800a4efa062c0050dcd020600293ba80fb00143da405b800a07b202cc67516f900de00286f31f39004e1ed8be2801b05fc65140078dd6132a002c059000e01f400282b70f5e07ac13e8c2f11fa00349db8be4800f001c03e8df903ce0764009807902dd004e01b805b006e08ac0f587af05da001c03e8005056e1e742f685f10f56016413e8c2f018a1d0c00986df04b60b6c5a28b4716862d0436a85611fa10166003854900f900de00382b700fa37e40f381d90cb223f40b74013800e0adc03e8df9041a1e742f887ab0bde3b0c7548d792b7609f429880c50e86096c1594007800e00da004c5251ae9001e15b807d1bf2001c10680090026016c2338be91a6a0314153800d00b2082428286470e1e1c0c36588f908225aca02dc07d1bf2001c10685050a2e22ba01bc0370102031402d81eb0f5e08ac176879d0dbe0adc03e945f03d607640788a7481030adc0b587af03d6001403e82cd276e00dc00480130f3a076407886df010214945184081818a016c02c807d1bf213040408da91eb2191c079408180fa37e4260805b000a0b34003820d0102361c4578dd51d66104c080817a8103016c206864500b2001403e82cd041a03cc0408d6d1af21bac74c40f384b60aa201bc0c50c8e03cc03e8df9000e040c07c8da91f5a00dc139879281f303cc08187af0f3a1b7407f8a1101f103ce15b87af0f3a1b7c0b59642810317c42f78d7d2b76366203ec2b70102058c040800507820024009852d01e6150c702850500fa1cbc0628647020a39840e784691ca1073e02c88b10012004c2f685f3008a3a1c43a887110da200c47a93a50e2219e436484bd01ba11946da8e7b039e3972082c059020214146ae88b103c23944743886b10e221b444b88f5274a134c26887110cf2150408241e18012004c2f9852508ce333c23b8e5c820b1eec3a880090bc61b3436988fe80fb14b42a18e050a0a03cc21880810bee0adc00480130bda1eac35b852502d613047288d730ca6017c21288750fee01f40708db4820705ac15b40f38a8614b420980810012004c2f885f31162395c2a28e052c9e14140628d730c8e03cc43589091ca223ec2928625118103ce02c82091205020608280f30bee002400981e703b205bc0f084f10a5602040fb8e651ca235cc329803b084a21ac43a88712762225c3fb88a90fca040a0fbc1e703b205bc00480130a5613c41568d871e8a00e40fb8569042e22b2156c4f10cae011c212887111520ab46cc81f70ad10ab62788657008e109443a82178fee0ab2040c0f303c204141c781e703b205bc00480130a56085c6c3877101021fdc4738438842f19542788047084a21b49d2844b163e085a225c96b0873031439b8308871f079c0ec80f302de002400981e10a5604142f885f31ca2395c6b985450076112c4da805d10ea1fdc37841f78e6e03120f0c1050f3a17b42f887ab0e861d52082c1f7089d03ce15b815f000e03cc3d7879d020a127437285ed0be60244af941058bda17cc5578091097a0412079c79d0f561d0c07981e103ef0d5473541e18bda17c435a410586aa3982079c6d1000a0adc3d981eb049a0e3c006806910e500160828004810300e402e8253010100160798e4b06aa0012082c0f303c1040e6ae86eb0012178c2a287a500be15a426884390ace01f439a8103020a02fc25081f7289217fa0f0c35106a607822fbc009002612fc37f852c8a0f0b4c5f442a99b7a2422079c0f306a6373c2f785f1056e37e428395bb01e60d4c793850502021bac20980c50c8e016401e82a91d5a082c04b85f711a2208443587e9116a360413e90611e36382479845f78d163cc2154c5ef0be20adc6fc85072b7603cc01e83531e4e04043758413018a191c02c94451e4602641548f1b20c234d413e800d1e623604104805d1d91)) (q (ReplayFast.packedGroup 6 0x444276496d83161b3a1dfc3bf07e925ae2ff80a30d9d2586200896092cf576c27588fe82070914081486197564e745de45a190c2215a1a4c3490b422c442d18cf892cb2dd45b785af159d258e90e82552555258631e887a92bf0e940df81c100921c6a4adc1910b292566ae28ad092a71cdc4a54675acb619d24a8c3331bb5253e3a2816b13dd2536a7084ec929719244e9841e925f24bc65849498802016a2cfc59f1649222e130888a858b43b48fb82c5261d1b9e84786e721a10b1e84582c72199251e051819108c11ce639c9392928b187c018808102e1250e02893930a5611ba372d3190dca48124a0cb5b06fa2d2a2aecb6d16d615745b7493f8ada579249ec397050d1e561a5879492771c94a7f493382c224ca49cc51b1ae924ce0b1827e92630284151492d8c0a5402490caff07022bba3a3c7a90f361d1a102c4b90409155e3d681e50aad23fe3b4943681d703ac47f95ea82d305a40b181ba91ff544447f41d783ae07a407844498c4a07da1c2c005089101661c28058921f01c412148ff81d6513a466c10303ed10f6027843c860b1df4490412dac920754ae6862f03ed03ae075812d119a535c18248cd825a243c07582a71b391c7600f871c8897467c1a291028573001422240eb825a0ae407543ed96b64e745b740eb854e04b4a3680cd074a10141f6820101d6177c76786af089503ae07583ad054e0faa457c2210446005447f43ed854e04b4a3680eb07da0eb610080cd080a0eb4466805b01163f82409c051272d1fa61b5807c828b070c0a2430b8a2e051a096c8af182e04b4153830b125a3c02185c8af025a532ca5d87d70dc2127435d86f9284208dc03680d103c60754a6b83a501d60a9c1fa868d061605ba096c8af182e04b238ec0150e390a6e5ce87270bf904b609688af0d760e9407582a70536012c13c827d07461d6c9e094a9004e00840ea81e307ea0fb4a7986e1297612743eb868d02e20c2e2ad830a8d971fa4662430b81d60f04365830b0f6f328437ec707193d1b2e53d947712650a6e07582a707ea0fb41d693d9054e03ac1f683f5025a023c3db8a9d15f1087e63986cb2c0504b64578c17025a22bc1d280eb054e0e8ca5d87990f2e1f5c1fa83ed03f60ea414d8299075a38d43468813050a05cc194823b0f6e087c0dd85fd0a321bf2409c0eb054e0fd41d288af297607ec71a868d1dba1f5c370849d06f609dc9e081e302de156c07582a707ea0f049ec8813061624c46508707196124c63878ca0902724c49ce8813158124ce9ce8a9292632a243838a86825b22bc60b8287050603ac15383f507da0eb41cb81fb0f6e04b457c492f963634c4aab8d38925b012c13c82e91bf608a2495c7332cd124a62c48f10924f3c442e48472924b3c4436d49238222518a490c77f00f9247e514846c8e53145428b92b6879b0f3422347258e521c942fe48cd874a101414c83ad0c3e016a2ccc7330322166234bc69700f922be15395051f511ede1d282e1053222ba1e9c44f02310b0e08c847c85831ac4ad842bf875a0faa075c2bf01d60ae215fc0eb28190ae6a888304855709cc45440eb854e03ac155881105722fa4af596a1289d03ae15f82a705722fa416c83a507a61b84a5d86bb093a1edc3cb87d30fae1f3c160956d119a012c13c809104521d6c48f93c10c4e02ec0ee8aeb0776042c16180ea919b0b0446683d329761f4cab682ab050a0b84a819477061623ee6258381193d0f4e15382b912420b0615f82d9054e0ae45f4824d04ee09f4160891e857f0a9c15f88fb07a50afe15f82a7057224864908285009608a46fd8c231f51248615382ab05c2540c7d442bf854e0ae45f4827704fa0afa481c09d01b51ce6292846e860f0c1c39c873b262d23563cf87b10dbd03ae12682b9058201e413e88cd28ee0c2c57b8c9b194202b42d780ea90331c543a2461382a2057402d4307a5561cdc95342f59ebe3d22161c3a505da1d6c0ea95b885830b0c16088d505e90b0e82282c31fd50b061608613006a432217ad0d505ea432217bc90321990b0602e861300fe206497842bf85820afc7f990fd2146437417ac30705ee0bd248fd097058648e2208c40f08224bca484c77b0df1240e07380e1207d23fe312824891f71f3c47cc08d0dbd235616180e12089233646682c1057e431a466d0b505864ab2465c7cd0f050c161828d1891871b84af9471d80421c72460c1dd03aa06f245fc7a10f2e1d123cac34d22110c3e0358b9f19a90c1e17a830f0f290c16182830714f522d61aa9138865b0cb42fe48b1824606f207cc71501f122be30f8430915b011c13386631151184e02e803b00fe1fbc3fb939510ea08c430988cc915319247854477813a11da44bc16502a6016a17ac05d0cca09cc01d864905e919f63248f1e85eb4fc433e82f51f89222e02e86651b250ae677982b9292d072615c81c89107040c125487b82ce055402d48738e36016a436c10b006118ae31587809017187c40548238c6e0cc23f4c38118a512862508a468fb711842cbc1910b2d1ed61748a748d1f075c0f480f68b7b1ccc2c9418d831a16f49f081e30d1d1ece31782a48de3082437847af85a20eb416b44a1976a12845de47aba5b2066c85f47a5807a026434496228f3b00fc7ad479390f615923b8c8a90ac91d9e1648689066d06a634481a88ea3) (q (ReplayFast.packedGroup 6 0x2a9e1428aa70f9e2a1ea5d8a869553578c9bb4aa7850a1b84af1849d096e4ddc5a4909313430f6c4d04aa3850a5444af193771a522d2484946018c06180254ed5e326ee2d22544c1fb290206ea528d03301c242d2526c34d067644b24cdc09d0c2525de81e80e121911b2e365837d071631b217bc2f701ce03a47f5472581d62e6a336c72526ed130604e84c0870319b41c04971945a308451048a9aafa3c42378c6650de11d2e3458da48c0354443648a370e961802420d407084509764b8827504ba48523a5c8410e96038c81a8c4120311d2e7f490b700761d2c84a4841a076038c862474b8cca431445490b68c03180496992b12446310485e453d951208ac12295e3148a50bc29e899b2bc61d2c370849d2a220be4a5d87cf071a21044bb83ed0782547c1e4499b948a578c544822b048a50bc29e87c702e6266caf1874b0dc22a244208a510d7653dc54e86b51aaa17c4a7f8b4893372914af18a8904560914a17899b0a7b1f5c101853d1499266e3e381732bc61d2c3708a8910822a1ca5d86bb29ee1f3c54e87550d6a04a41f7899a953b3344ac4499b8eba266a544c7c727822a1ea8882f985f22cf2273c20d09cd29f635d89c494ef095c137901c94e31aec3ad438d871a2d6c1c58b7294a32d2458e838d0d69289639b92c89083289442084b7136a2102527ca3716b60c5c5b84a4d820601c21bbcb9f06ed283e5079282941701440f5440b96662cbc2058b309413282c5044a39969a0df45ae484192262104a364a25922651b2420c8412bc61d2ca8887c7144a05cc76f830b173e562435a938316691bce3798b6e94534d0c29c935087032ce41c08b2e8f8f0754a42400d8f8e0032512c1731dbe35521c6c389071a327a336c38d06fe2e921bbc9b1088635943368376943f4ebc29642ef8d8a03641774969943e25a413a825d2141250e4a1846c943f43147f4826121290ece1d981948ee321c439b8770942f0d449524a13a3860d541a1914916a24a2a507c343237115469e793870aa2154c33793c894170d2c1a391ca916b22d48d84a09a37a0d449534a0793460cd2502d07f033243fa2cfc0b10b56167a373c6e719420f8457b4703a53a45d41a0920087932dd45ad83c916a91b9e1eb953e8dcb176423942c78dca0b1c37344358e064722163c2cb08690b1616282c705920b2c8e44a0184aa4c6a493c3670756016a2f7ca1f0bdd0cf619e91ce836b249c23641af836a06bc02d49ffaa2231d459649fd8daa458a3a1c7ad0f3e1d0a4d1c10f13450c2ea3693c105e1051e1858515028d27e61d581af07dd27de127924693eb2cd45e08677177d27ce66182d093e31bd423848c985d623224f6d009066a0ecc16949498226043c4a4833093d31a4c23049e587aa2c624f1c7cd0e891a5e16882d707ca58c2349c6930d2d0de631394da86570cac1bc4929854e24a24f0c08d29ba2cb24efc0e714ad277619f835123490c26184864b1f11276e4d2833493b33324133824f246d155e2ab829a93af4c2c874819922d12756879819922e9270e14989c28bc718bc31385e2810b1de40cf808493034cdc28b917690a3260442849d399c62dac1898c9493a31e843cb8742939b2734b1849cf9e2211c248fcc63019211cc4dc891e939b117c788459388c6164a494c8111e0116f6236892908e5136e26d85bc9393084c08b8e07052a00c24e3cc2528212716ad0869485d757fc03495e9019a0baa4e1c2410bf91056258841493831c9438949bfa2aa145498a433d937e0d3c19e9134937f4a441a09158813703ec9cf809a8987198c4a542b18562130a390c3a50e41085e0fd8216825b0b84096475babe21d6a3a9c6270ea5201e075961e8c730e9431c431f81d60c7a18dc0eb063517c602788068b0710142f84143828653ca09ec13d0b0522861d48629059a189cb3c82a2820708ac081432584120c92405c03b11410ade20282b68f7303ac573472b87fa1ee219bc2c9066d13a608a84e88baf1cac526432d83f6175a0c5c18b065913e60fd9489101513d627a913b09f24aca1c1c383189e0e1c65849bd813a02840f344f589ea14348a049bb94a226ea2f1c6370bc526ee4dd8b5c8f2b1e54af649bb94720bfc59f49b988da11842e18472936b1f5c55842f985f20bec1888c00935f2bd4afc8ca0935b0b444d282a493535a2457f4807900e272a4d2c2d107520b5a389d6190e2523ee47d837d18bd25e61668c8c877b2df44bc8b5c865b0e9419683bc9347044c02d49a192ca2dbc5f18b5a933f01044cecf5b2a6a20c21edcacf16ea0f6c5ad499ba55609cc8194995969226349ce899093273f5c9ce859d093a3e324c8cb650e0e2d9a157c05d0cca0aba4c7d21d04b64aaa4c6cb8f0e0e2e324c1c983161d1dae19784e506610e9e67f8b0b19361dac58583a71901262e64f856319290cb614b832d077518565838561161d155630a855493130aec36f49838e0e2c424bfcd05161e51f4642497d81420a92185c30b294a051a21cc11108711c7e38f95d881df03bc076805a92df2eac4b7886085370a6c03e45dd8fa617724bdc691275125ce07587d317d9253e38a894e8e6b0e341c48bb280e301c4123460b8a32149c30542b5856a1cd24b7c3d515b5258e5db8bbd0ac62f02135ce5927f9094612891b12306097c8e7425192c609ac128923689db) (ReplayFast.packedGroup 6 0x118c2ca872b0f1224c6373890d991e1eda395c5770aea15b42ad837b07820fb41e0837b0722323c6258af71936327c64b872b1931208e4d28823135920ee075896e8e075444b3d466b868a46b22ddc19b0b75168639b8710818f080446c809120c2031c2d08153012211a416b95111bc2175e2c18b2c8b43024483085a1018e0e9428f808b040211a433a45b1842a08041f789f9064e1a442ff45a1818e17641fa89a507dd136671d8b4c85d70244af4947305d6160c317893087570eac58e92068757099c12d9190818f031c1d28091168e14bc0a983990e860eac0c7c0910116080426c8d910d221b3c9d4818f0142212c2eb43ab8a5e02448308313969a17ba063cb5501222d1c830852f0116054c1cc87430626135c26c83ab0b42215c2c182110d9e031c0c783ea8757080410a8335075625ea189c20110760244830852f169a0c4c5a680912a22087c69185b1167a243448b4313a0c2544438186b522f22cf439b966d0626327a121d4730cd6090c1754b399672087a5aac15307de0fd4048906116862d1604882012a222d1407b4b4d842a2434add4b478a5e0e545a381c3012241842f7490d8402137448686ce968f274453c83f507de0aeca7c8adf8122329240ac3a510292b7656e8ade968b033439e496d831e25b25a1c4010f5e03ba5a0c2d716712cfea779502967b1ad467d867719f9245e48b85612b0d2ce60758654966749c404b90dc96630774a654a6b94d609cc12d9022965f009c26c8554828b36440a24b2b846e55f220fc649083d2bc65438b5115d52296845835520e51bfe57886fe8d67302463c8c53196e32a4b4088a50d652ca63858d56964f40441a1902e932317942f485eb1a1d26364c88b491fae263258ec24f24b1062e013818b05492c2e8218259246d2b2e2018acb16923be2527cb1d149d26f64de868292070b844814b079ffa45641369104940348d450091cc95634c4428291548c3b187474a493b92762ac250ecb07068e2c2a157c259055d263e12d8c5090ab0a6c42a496bab5a22d2096c1dd0259177631a85dc8ea70e943a9486d842a21b20c6c3a50319253e3e6894e86db0db452042af8daa0aba307c20112d5169627e860e8b3f28744c742ab80760aaa103c2070b3e169256fcbdd17a616a456f4b25916a2d444c247918f22180412f911e963f41e428290ee93af1c6c0df402f805e275a58ec0e901ce3fba58dc08d0f692c66199833102265152539c39114e5272e4e58b51027e10c258ac23713612c46ad0823f0f521c4a585c34b239922d645a834b068e0d3488248b5916a0d441a9910285371e6414d461d8082187250bca17068e0d2c8e44b09ad8a1cecb634a17942e46e2583d37325512abe557904c949b2934b314a25944a4b12580d2dd0e6e4b8a57fc9a3065d2bae575835106a6443257dd15706aa473257ad31506a24802575d15506aa472a572c31715c9030e03480c295ab4c2439b930c865b1cdc9ad402f95d600ba03bc32d26ea01da171c23905c51a5611c8694892f2e7c24b8ad495e71a54125474388061d0c1cc4243abfe090c17081110d292bc6200832e95df0a4455443b187de10041d8495999c619dc672488d880a51a215ccc63057121de44689588763016c1d8807c9097532442540d990ee035406c84448c7318e4a7d8aa895db08e410b4a6ba0ce096492c484b94d62e7c312947889bf212c19842c389be0b0a575c19d033e41ca573cb75194e2dba571c19b033e456226fc63909be2aa623e82e685c70b8c34a432d874a2aa41964a4fa1d2038482c455f9886294c2af8a3092e32bb44b846ab8d56293a405c00b10152b56aae93cf1d452b4e14183911d45220e1418391110529aea648b9f0c7229ac17342c385ce07740f182c2865735a419540a785d218e417387a90f4611f408580a695a311f49db43b599560fba1b3c6912a010cae31c82e703c60cac23e422f86ce0da41da822f00b52b2e20089ae93532cac4d44ac98a4250e2562ca3716e212945b74ac38bb655fa3eac0d30fa92b061e18af093bb319c63787191a8d06ce4ee928c835b06cc0d6805a957b1cdc92143b580b60ed45034ab5841a519a49dc5111569030649d80c0956b13f49984ab1a67614049b14aaf8a2213f48244a81950232cc1e18c8892771424288893a92b325645bc4aab983e4f3c1cc40c1818235022d2cb270b4a2c8a554c1bf030a1a32553cb51066604ec0b74987822a261a551cac915a62b540d38aca953b14c40e185ee951301048454a87950e0cfc66d4a87a51e0d0c8e5429b8f421ea43d6829a92932524199493b89fa4cb246ad1cd220a066c8434435886a0d441a991088e6b1cd468848b38d1a51aa420c8410d4d1cce312862f0c62272c49d4601a94645cc2809162812b2dbc5aa8b75012a2b3a29ec7330b350ef614283bd0fa62a1a1dec285153a2a8c55383bd07d22914a4343bd850a14f42ad8aa7077a0f048498aa90dc21274a268994877b0e945538285077a1804a0b86270a7a054409381fb116606fc9ba818503121c6ca94807691672a9c5518285077a1804a0b86290c4e14f40a88127024607ec0d68aa9148a23541698a71066656fc04e805a8c032a8c5538f7104d20a1455383bd025222ca1ded09315462a9c3f083e907822a242ce81730ab60a144c88fd70c0226321c1c3830779)))) (q (q (ReplayFast.packedGroup 6 0x24407b80bb040203ac54e814d024a1b3402d879f0f62100427986ff081503de12195010122022c09683a5010e25840aa8161006e080416b94db0c5203dc2018a0706ea1e643d08783135e293207bd501012204b412182d729b618a410080f7093a00dca88857701160e94043896102c215d45a4833114b20642121d5110aee5404048808b025a058401b822101d627d439a914725560d3c8e0412d848604b2189c37106ea19bca61412d86260eb401b845d025a021c10081e3019205c4b1d8682825b080409687ad0f3e1ec43d381e51c5a0ec2096c20101ee0eb4b1d845d0626022c043812d006e02ec0f38945188a0ed4232853488bb0c4c045812d040211742ff83ad2c761a44096831302aa100c077808b01761b9423985b10c15117618985770ada02ec22e81e9019203b406784d3aa221b9423689b90fb218bc31b872d0d2511761d6963b040203dc189812d10f61e9c0b080bb09b21194269853308ba137436744d9862604b443d87b10f3e1eb40aa80bb040219d2269c0bb0f4e1e7c0aa81610ada14cc3c084d9069238a41a28eea87e338bc1a28ef0875b0c4c09680bb075a100c09f80ef09dd0eb62de83ad0626022c043812d006e080407b965b019205c4341886d04260efa1d6c3130122022c09680bb0402544426980ef165a0e9415b861f075a029436d83f08b7b0c4c048812d2a2205542eb44ef8dca0fd2269c40107d50c4e39580371259090e2ba8204825b04b47af80911bc2536c313820f12da022c04380bb0962251c36d83ee832306448a38345251106461219684825b37842588f5f03be07740ed80bb074a25b438683eb07de24941684037825a054c01b80bb02d60c4c048820129b6189c3a1805b01de318c06489b8806f04b4189820f02be02ec0b58531022a1b3c050803701220b4ca124037825a05ac102812d006e0fbc05d816b02be311201bc037025a0c4c04894db0c4e517c0af80bb02d614c40a9820108020f9402d80ef123d00de09683130122536c31480bb02d6057c298820f0116021c0ee81df03220454277818f012200dc1cc431386260b5c096816b02be0c4c16884d3017614c410080f7019e16f2269c12d02be02ec0b5853106260b4429a84d302a6080407680ef0f5a1e7c3d896330ceb1b6c1d844d385a21ebc2c6811509a500de0af80bb02d614c429a809102a608043a1805b0b1a00dc3bf895707dd00de298874305762acc01b43138cea1b44096816b02be054c20183a5017614c40c783128da304b404881532a22175c366c3a501221ace4b682eb13fd19d605d812d07ea054c37280ed12f50f761ee83668c1f083c1b3412d8e5604b22c9c7991ba11646141821106cd04b6100812d11b10ae60eb82b88a4b59f439e42b99ebe0ae2096c2012cfa544409685770aea156c1bd80f5093a296449843cb81d62e4a121cae712fe19dc619412d825a08042ba80f5093a59f4a8883c10aee156c1bd890c825b0804b3e8ca50176090c100812d0db611342ec83e52cfa0f04107837b0722086c1b382010aea03c406780f5093a15dc2b6855b0176544429984dd191e1acc64b8c71193e2bdc1e58c9884870fd412183b384021c0a121c0bb04020e440788f5f019a176412183bf10221b6a121c1c30a6504b610088d9040204b4b3e80bb02ae01540788f5f2c760b441b382d7019e090c08c89a507de58c436d42438a3213744e74175822a05d20d1c55b06f603d424e883a825b0804096870282eb028c2c888da825b0e442ba855b06f6080407a80f1050612740968f0112dd02ee05d824302ea176c0d14175840202ec12181750116021c0948525102905d6094817502e614946b14215866a085465542438d9a024421494db0b26090c29586cd010e0b5c168963b137a1eb43cf87b10f4e1b4210ac087011621b410a860f0146563420081e684870ecc05d820102e204fc0a086cd01221d2410285930116021cb2d846905a214bc4e48243157624121d9c0bb0d9a164c29285750aee14a428d83b30852022c100867501ee03344d149f9a5c6451c0cd90c493471ce44d296d28ceb02ec36685930a4a15d42bb85290a360ecc04582012c7619d21d9c155093a03b42318b4305ae022c043963b12b60f04168855b0122080454383b315fe13cc4fc43b3880617fc4d183b2950f0b44144855b01222a1c691827104ce112a543c3c1012a5234a7f89f996920fb2482c6b5043d164e2c98b450d991bbe07b80cd15bd164e36680bb040203b423484b90b26076c0f28141029a055409f86ef0e92070c59c4593897212c423486cd01da02ec10089050e9205c409285230e4e350c4bd8b410b2525ee10083eb0802016c4abc3a512d91c9ea958f350e4e321a482c6cd01da022c04380bb0a5224141f588b4920b0e944b046cd840202ec7f0817582ea14a40b640bb920a022c05d8087074a1b32482c0bb0252241405d85251ebe05a21eec3dd12ad168632385a08f97274453c83ee8d4b1b5435288f111d61fd49d280011ca6414a05dc0bb02be1cae092812b0b2b0e941b343b381420eca2c9c789058e2a1c57a8add27a2164a215d20706864a7a063d2970686478a05dc0c702d603d405d824d20c2031c28d816b02ae1f2c433821106ca10ac1b38f5f023102ee06385250aea15dc28d849d02d6156c1bd82012a2203c47af967d0176) (ReplayFast.packedGroup 6 0x1f62038d33b0daa4cf2000c0010402509c0c5405588060c4c1c18f0c8003033402a96070402033403880ed006e05540d180c7074a1c340458087000225842bc805502da03fc156877b138903fe1d284b1006e23241498f1102f1031e07f80550b5a01c4076808b010e0334000820112c2051c10080cd0ae201c4076803702aa1c340d0800101fe058402a81a32a2257a4063879110a103fe1d28071019a03b402a80ff034e1dec9db41a781fe01c407681550e1a022c0438961096203342bc8055034600dc1498f1102da05e623885e102f20b3445f88ca82f3196c4a7416d9aea11a445f8a79135503fe10080cd0ae201c4076803702aa1c340d0808b010e00044b0805b02f205842bc81a301fe051ea578a4129d618c450340ff893a156c5b581a7119e031c07f859d154617ec46293e7285607cc1ea8b5281ff051c5b540c7896235d4234824280e3033402a8001034600dc1008fe12cfa3d7c07881d702da032406394af1482280c0f48070818f01541008fe102da00dc063801b005a04ba063c201034600040eb80ff01ba00dc02a80cd096259f47af8fe10ae20ae40b680f10192032c0638579093a092c23281f704d2013c21e941712d2424c9c788bf0c86189c53b89370b3656fc02085e1059a1db41e3825c83ef12740fb424b83ee09a40279417271e22fc23886270fb507de2ad8acf16962dbc59b8b5a818f15e42b882a71aea11a423180512c16355445f8a7910da18a4a698877018e10ac59386811aa103feb3e8f5f121d03360d1800100aa12c401b84b90af632940a0803704021014b3e80cd074a1c3418781f711920a4436781110ab21e643d087a901fe308a121d511168610bc16886270d8e25f407787ad0f3e1e9c3c083ae83d318bc02789ac838f1a5c23841c587120dfc627418f840254442924157888a110c00a8a9e80ab055c02a858303175444000873c819f1bd475f405583ba05aca80400183460004a8180cb019202440f18201072e05b402a804f10da52bc06681dd019e0a1445f824b0c5e56fa067c1a30122540c0ee80cb000208041cb81e32cd6032402a816d009e21b407a821d019d00366708ce3160a003466f40cf859a22fc121897880ab024449e8001aa06033c06680cb0192078c0488037040200040b681c70af60a1c027886d271e4fdc142824b173e19bc35b4001812203d404881c72a0612741c8837b019a03240f481e303ba068c048855b006e54442bd81c508d258ec02a821b06ce00040e1854d09c617840c5946503220c9a0c5c5e100460c12000c0910346540c0ee81e303d203240668391006e15ec0e280cf2a2211a402a963b04360d9c272821d08ca12740b1837b049a156c06e81190ed6137c2f083e516321d8414b818b0cba0c9c1a786010eae00043fb887511ce3704747818e869f0d3caa28c94869f2794657405582c6068c01b80550b2a0b5c16888230232138c2a685e1060a0f94b4341c5aa06033c01b857b0722058c06680cb0192068c04881c504ee092c5cf86250c5e18c433786b706da01542ca82d1069e11c21b6c46327260b4400c894d05490d3e2718f10838b540c0679511006e15ec24e839102c60dec06680c903d2068c0488283041e35d410d836708e207141a787d906da153427189e886db156c0a3892f0e0e339a1a7c57b0ab654443c4948d07821adc2718327991e326c64f8c9515ee45b464c41c583c60774037854b0c5e046423095db0ed5068e0d180912a2258240e294ec862725645b543018c4e5732108c03704021c3427641c5834603b40aa80910116021c0e289ff042257fc4b082eb06da0a76a8889e0838b068c07681c50346024414e95ff13fd0a7625881a3012200dc2bd815502d627fc07780ed006e08445cf896d0e1a0bac0fbcb9927ed068e100870303460e5c7f0820102da03c406680cb01920a1c1429647009e189443694af0495068e1d980f50972080407880cd019603247f08f5f03ae0a740d1816d0602013ca96828510da18949fb81f68603068c14342f3806e54443608bc6853b00dc2bd41a797022b5c5a78b8716ae169c0d3408182a2084c04086130dba0a72121c7cd0ef622fc40c878108ca1a72110c7692ac6576a10ac29b0ab107f61d286ae806f0e9410a8087006e04a404581fc842b00dc7af93d8840b194c323864d267d064641a83010259063e1a99164825b5a7c57b40f7a0d2096492d40bb81b22b4a01bc2012a2200dc09683a501ee078c06480cb019a1a0ca4d82f301da1b3c05d8313064e2cb416982d706f20a9205dc0f703c600dc1d280cb01921a0c10081710aee526c067856d0aea03b40f480bb09a503de09683a5006e080407b853f2a02022c0c78191080617fc4a280a105a506460c79501012200dc07b853f025a0e9405d8201032226cc0a08171024a1a0c10a83a50d0639dc3a4814112362d241d284f1040a2b2c4d792ad243a4a8485a927b255638244de925d0cca103437684cb10d508162c98ac90f110646a808091006e03dc29f83a501760804a88819129b618a410282430e7908160b8813b186d06460c7812d05ad063ea8080f7074a06442018205031e4f3a102c12d074a064407b8037040254042ff853f0116100c4a280a1012208840e48749040a19545044191aa020244a1281908487024420289bd1191064601b812d2a02)) (q (ReplayFast.packedGroup 6 0x15845494327936a1d52192c0eb04ca1f72187c00114b90c06034809284db192c136805f03d10bd65569638855700ec15542f38c9e2102155c6d50c8a03ac155861710810bae0758f3a8147028c43d42bf93fe0bc215cc7cf28d90ade13c82d6856744f49408341236d07160e28a38855b414412c92448543017412981e8853b139c1e94269895a3c4212ec9970849092e3ea861283d700fc73e81ea848b5874a9a8c90848713c4a3180c0845f55f425e422d845e2522110c6290c4a1982077c1c101de2b6a10fc1c32bb65652003c413000d08464d783a717c62f9a100c7550d0653ba0feca07066a009c0d340918cce0242049c001012507de0468ad105e107ae01f936e83d300e437141e5824e048c10980310e36266a040c151024e048c0fd821303ca007c04e82170101079615182a108fa10c20efc0d90f15076e2ef81c083af2efc52384a51779071e00c80210125069e03280da83470ff41fc8c4a83432c34511831715ed0646220885482db05b45ed418faafa1b143f440f79f2e03da0c5cb0b04e6096c80d41798bbe1e220b6d39d1761051e3cc8ae8825b189ca9641118b9e1e22078d07106aa421a077c0ef15c22752077d15521a2066c98a40ed865a4d52066c1010199033e29784690a610336207805f2aa9024616d80630ad5021e20782db00c60c9202ac57f103900de4bc83f4801b207c37a878080030244043840108060004ac680372a2200340af8161045a58445a480551da2142c14f83431aea391a048c0910019000604381df00023d24066808703ca08040b8816f01221d0a066c087001a0244122822b13fe000401983e9010e077c3f6859d001a05ac048855b078203340008033010e156c3cf84030f5a1a3c279849d0e8a2652066c3e9078209143cf84030f5a583c3a283f104b62632064c68d02e103160d580c4810f003410086ef001a021c0008037040203b406481e7056606ac4af40c9801a080400080ed0192024401b9511019a0e94357887b0bfe4ea406740cd801a080407680c9012254440778171027e033439e40ef8002003407681fd10f503260068b45001a054c00081fd01dd003607a800d00020324091812707b9003600080c90246049c00640c9800203240788397031d03c610088d9000200dc10080f129020ca430187ec81e3000417a811107820dec24e8001006e3d7c3f6860301d603c2088c3c106f6156c00083e91ebe1fb4301968513261eda07fc3a915fd03263028ece801b183c2c8400184020004a13800c814313d45ca400d95be0032045c65107b213fa006c0f500030004006822d080a00dca88808b01220284b0888510a160a7c6ba84f30972151a050c08b012200043a1800c8117075c006c0a101da022c0068001006e08040648141025903260508c39014203b404880010402032408881412752364407f4111814203b4045800d000200dc1008111027e04b60f581708223003405080c90002024401b9511019f1d2407589f52c260e0496f40c9814203b400080c9028256246a18723074a0842066c091011614fc10083a50199032606480a101da0244045800d000200dc10081eb02e204ec09f80cf272612e4312862927920ccc3a48abb0a8e087a067c00d014203b41008037011607ac000820102e204fc048808b0a7e00dca8884190e7a03360668944819302840768001041e03240a095891a861c8c10840cd85222322064c0a101da0804000800d0a7e022c1078945006e35d4048951103d6536c314892322be0324169829110a103260508091000203b41008037011607ac6ba915f001a05c409f81db2a220b3415b8850814300340008912801b00dc0068d750002080406480ed02be054c217805b096212e423486290c5a507c108896d140e17bc6a187cb0eaa087a006c0cd02a603bc050800d284a033a07fc3a50d6503c65de8bab12c64e72067c15302be00041009511019e0e944b6835d13fe0bac1b2845501d627d419e40cf857e0a72066c2010142003438140cb8626348a050c0c92c7603b4100815300b6033416880a10d9e044400680ca819b0324b1d80ed02a60034a6d86290422032e000815f22be544401b89d2819300340c740c7825a0f54560406f81d62eda006c00d006e35d410080912cfa0004b388f5f167e0334b05400d84020244b3e84b909621274006839706f600dc03780eb12c625ba037c0010122080407894ef01923d7c1d2967d072e59c412680372a22037415382d305ae087410d843d0d222734086847102da17843b69465054a1a14317806f1a861d540c89319262e10cc352400d801a0fd407f80012ce202447af81470efe11c44948811077e0bcc0e180c0801b12e41cb809104025444a81967d0192032c00682d10d32031c3ec8882818f0b4434c8397038e031c441400d80020244a8194ef019603247af963b040259f425c84b1072e59c41bd8037043a086c166860f087a043400683ef12f20884067400d897212c424e8001006e5444006802302f1003608d83c1000200dca8887970efe165c060800c82f3207c0bc89f10f0105e61e0849d08ca1df434e83cd0aae1d54193416d874a117c3d9853c828f03fc1fa83eb0ec20004b38809104023d7c7f08583119a0a0a07fc0012ce202441008f5f01e23f842c194ef087a54b418083be819b112414140c78efe) (q (ReplayFast.packedGroup 6 0x1b848ad86d50c8a03ac184914b0cb2014c1d28eff11ba239c47093ad272a211ca01898f1c7e449c8a780a50d362704000907101ce299c18f437f86b644648ad86d50c8a3ff4074888b006a41c21adc49d0dc2456c36a800107e6544c7fe4309a2b2456c184835b22090c261848ffd07e60dfa1dbd3ad272a263a1bfd159223219948ad86d504b619f48384309a2b60aac8ac42f5877a00aa16ec49d0db20dfa156c28f0c710a7e24e85c519c612742e28a65093a17140008a8c84a70004af941d5851e0edc0ee81d4834f19940d342218072094c184419dac1618a428e41138112023c0184087810e2b6a066c3df07c2000a057c8a92c61024614d8554810f06748ad907d033e45ea03fc05d0e6e2faca2e826080af4cfc86e807f059a30bc8288087049a09dc92280e100ba199402b91652a5a190c0b193390e6e0b745f5405780fe0b3402b8197068a2d7c94a408780fe0b3476f822322ca2284048407fa67e49c403f905104fa057c8b2814b02d64c9499c8737010e491412d82db143e3fe2043c27d0442024203fc0eb267e021c922827304ee4374070803524e20bd4070803500fe017c2709324810f4374599822b006a01e493880e10559015e99f8057049a09dc13e924520a2437402e80eb01c200d40438beb059a1fbc3f993950ffa2ae405782d9013220449934087806a0384075927116662e8c3a080ae80af4cfc86e808722ca3b7ca0b82a7059a057c312864324e22ccc828827301c200d405787f90ff64eb49ca93a50c422e8c922805702c64ce202bc73717d619fc30b8056810f021c048c3452529021e86e808728be088c4509271166603ac0664087a1ba00f414f933f041e0a9c16692711666033402588fd0442052c314924502a6059499281130cca096c02d80870122041407e944b013e00c2066c20b007a4cfc828827301c202bc3fc9395174649142a193f5266603349924449966200da221c0e101d243b2156d245055a017416d807b0fde4eb49ca828b0c2e58a2130c2610a59110632f86870fd510f6165868901324eaca9a887e833b10f40ce819921f510f686b819b263910ce36a80e1133908461a48210886311cc23884af1e210d061a085fc885732545b58311151910660008a5d09d207b2206c02514e226ea205c50f137d0cde0758273066d101639b915488070034238440186fa0c8c1ab43ff81d6336459a4301809a0c021fec7370b42186433d43f3800200421f8ca5b17d106a632881a887bb193c41843d980322cba1e9c63107a50d0631f8340861727fc18542f98fa20be2036c06d120501de0fd8076831b13740c64113822627b21e9c62909b50f3631a8732868318c41a04085859602121e3c21313850efe8428805216d0be63af96b6816b00041df80b528d20be461a86fd2a6632821dfc2f928d202d461a9441077e216ca999468877f51a417f87072a66307205ac2f928d2227c1cb80b487770df452f43b5874a07ec4eb43b380a2148ca6043b1963e13f428a9074875f13f480043ad910213f428a910a874f1f244348cfa8713326c2528c9c87070e0c8fa864923a90e0e325865726510e062e2842e86f31164237400f807a108c43a880f0c3a003c09042218442536a19bc0e10c920de20f5c337104e185cb2a41a9813213fc0d48689059207ac2d4808a86ff03d454a4379901623da135c64f04d50c9602f832486e30134049436d8e3a024a1aec00105f200040258011038e0d721b3c65929b50d7653886aa869f1f5c23c43418e4624aa19ed0bd033644fa178c7a31b16358214bc29725b2140495b42978a2213f4959424bad9234ba119d5cb0e21078657e8ae51441077e0008a5514a6158462141d98f621e7c36f80011119069e13093b9046504ee0a284ea810302043a4808100020e5c09d946d0fa6262209dc1a70276054c0ef84308277069c14b8397000251b404089d1027607640d3839703f611540c384010fa60784433413b8102069c14b848f027653bc1cb81fb08aa061c45782230c5211fc4e882bb07ce2544176954a83b302040d3829729de0e5c0fd840100020aec12581d90fa651b2125c0eb04950a5e0fd8cbc84970e5c040818713a20eec1f18b34834f00040918127034e0e5c0a7843108fa0bc404081a7030e0f8c12589d10775092e1ca839702be07ec5538629282e0b5a0bdc3a502f60ffa0d3c0810e91027600087c7013a069a0b4c0d92b5d0206040800103f632f40b4808d14563ea20efc3e32bf502060b485770ae2061c20081fb074a05440b18123024e184c23e87d503be092c2e5833d1e220794260808100da0a5c5208417128635d43148b24867b15c42bb8169024e061c2008613024611f41d287d503be058c45f95b481033c4404086271285092e2b8857702d2049c0c384010c26048c23e83a50faa077c0fd945283bf0f8c0db846f013e20444b3846108e606e6313960a82d3061c20083a5067a092c19e84af000207ec0c381b902d20f8c53a4169867a15e40b4857103bd0cf62bc8001097a0cf40b18908867b07ec65e8579000225cc25e4169830e10040fd8001074a118c23281690376058409181270c2611f43ea809f01b612f403683bc8497048c093824a845b28148c141d983b208b219ac25507e5015e005805705160b6412341d5aa86241a0b8c1d503c605c2194ca97151e) (ReplayFast.packedGroup 6 0x8d60ec844e845b07641c7420d83b20aa2103c1d90419079e0ec81e681e70764079407d83b201f202dc1d900b502c61038e39016234b42d78d268447076426082a4841711643c54205802e009c0bb41cf802e073a0fbc277043a086c15641ed846e557c148871283d707640fd8872839f009c57741778d2a1d6a09dc13f0039004e2d78012820b013418740b383b2012c1d281fb0166053434684c105a503deb1882d281670e9427c400783b209340598001000e03dc0af8165001e05dc0828c0b009623f4314834506a64a4c0f692f0820b02cc07b81ff000e057c69181d90166001c12680f702be05ac007817703fe32d40f5804d03ee073c0b2814b00020e940a2835313b21bec9fc81c3022e04ecadd86412012249c28f94e1020a027c3ea80da839f093c287824d0296073c8fe81010dd614e4268889910f21f920f5c0b301ee07fc003815f001e05dc0f581f786aa464a0f6d00903d907ae12780b301ee07fc126820503d60b4404682e9057d07ae0ec800701ee02cc126815f001e05dc0ff86290c4e000423b81eb03ee0a8c0e389da840b001c07b80b302be07fc69141f7875219aa0f5c1d9016603dc23b8a57000e057c007817702ca03ac4ec82d703320a8ca5b8ada82ef09348b190612221003e05980f702d6057c003841d001e142c4c0400f849a02cc07b816b02be001c0a5800f2246459c8bb91110cce018c8be907b12ea21ac43793ad27624e54a01839d0fca44a48b98c2f22b2237c19f82fd226a08d41ac81c2801f02cc07b841d001e190c47e8176801f0934059835d008a108443a880301d6000452b800f075607acae389df189a1b8436b8a9483d703ac2328a85189a52d418a8f5a839f27dc8f240f7849a2aec830800701ee4b9c12b925a81ef093455d80b3040a509400380eb01ee095c92190a10082108c4358875275a200c0e782cd242a08f417d9638839f0d1c91b40f7849a2aec0598205284a001c0758001257248a48628041084621ac43793ad28060e7493582cd0b3e1dd446f83391cfe4dfc3c484652591015e0e786be800f09c412d8007212a096c003826720fe02cc126815f0296096c07b800720c2428c84d906d00ae426207bc00704b602cc07b816b213d03de003825b04e24252003c00704b6099c138824d0166052c0fb80f7045a082c0b59061292a07ac0cc911b224a447428587370daa130a0f5d22d247248bc0f580578daa015a105d21d0332445a0fbc24d0166057c1ae8aba831707ec39040f7849a02cc003835d01d60b5c56d95fb0615001e12d826704e20934059814b0002001c8c08c4d196a461c0af86d50c8a198c87f80571816013428787370cf223944558569068a46348bf86fb022e276c2e081f680af198c2868952800f096c138824d016603ac003922b0daa015c90582cd2849015e3458b13243e010417940078166093412d814b185e057c0b588fd20c2190c07b820b0316015c920923b0daa1a2c55e840f0cc619e446e93ad11a2001c77286ed247e0e6c9fc9218831723f4321824d20c205ac0af825b2242010404b825b01d610944358875275a200cb1c82fb062a08f414592570c2e254a07bd20d242e44549078c490daa198c28b894a8167093443380eb06b60cd4020837f04b202cc12d818b01ee1b543a59015059a3b7c1118ff711420d1480b418b81660d6c324837f066a03ac0c580f71c1221c443788f528060c7a059c25906fe0cd41ad886707be50ec0c590251c1221bca018875100621ac9ca804101d609341a988df27560cfc802831505fa185c8189417016618a40058b5106b208d21efc86704b240941bf833506b6093407b8e0910d64eb41ce902d059a3b7c11188a122610966139825910ce0d6c19a837f01c20f7c89180eb07c20d4c0c543e18082496c7048875100658e47ad921524920b34a2883a9225d0f7e02080eb049a3b7c92d8e0910ea21bc40194032c72000c7ad921524920b340c588df033e1b5c535846524a10dfe1ad837f04de09cc12c90930a2e448c285816324a90dfe1ad837f204a095c84983df0a2e40121efc50b02c6418a1bfc35b04e2096c84985171fee142c0b1902086b7219c126835b04e60964830924286b7219c126835b04b6418480e435b90ce0934830904e866b50f47f8943d04b63f9a18fc77527561aa430d86770e21003e0cd800e852b0b2c9d54213842600c414a8228861345640f5c31f220a0c248a5915b03d62c1c19a915706b6454483881a908c6453a1adc31f220a07ac7fe835b01d620e21adc31f03d62c1c8ad8ffd220a1b4c41393a51c02185c075843a866b0cd48a8831f03d62c1c8ad86d306b50cd68ad86d5063e07ac583910522b60cd4184846322950d6e18f91050612452c8ad8467066b453c3b3907083d707ac83842558a120ff20f5d15b04aa4544369831f220a194401f82c9066a09340f5936e866b09548a8831f220a0c248a5800122b61ef4061914d066a446212ac31f220a0c248a5800122b6118c2349071229e455c0d4824d04aa030c88c431fa2b20c7c8a8907106b63ff48ad864501d60c248a5803508c610cc8a7435ba2b61b5432280eb0612452c32c800108c60044234914f223241c434488310132096c33288e911d64ecc9d284570cf631dc6168404863f0c248a5865906fe536c1bf827d22720d6c88c825b093a))))) (q (q (q (ReplayFast.packedGroup 6 0x1934164889084db096c136850f08d2384a136c4691e8d096e278864d0bd6010428b850b1c4a043412d84651f023bd47538aa104da22243ba8315105e3cac2be8daf1cd1096e16482cb1cd236bc79540ad88d202b4020850b084e3ec2056cf4709ee3d0a03ec0990c9a0a34387828b00fa17ac232825b1e7101f6387828b013219342f58041084e145c056846500fa096c70c40ad8c060acc19285df0bd6179c2f28465096217247bd8ab7164602b475343258c06179467f42598bd617a4a8b407d8e1e0a2c30182b300fa180c2f485e5064901f603e848d04b10c9619285710f9a3512192c5e5064a172459443258bce179461542598bce179412c858d19e50ace2f585e70bca124468d428b851a05d404c864d1e960a2c02084271f6a3d2c23880051ece05846cd83b903ed0a7635080ad157d0a3638780990c9a05d42788d750bd611a42318e6d051a3e120bac4f1013219342f587730a2213f428a817501723d0c6ba84631cc60a347bd41758a1214443b984f10c9a17ac7a38d7508c639a41468f80817302643b9859d0c9a17ac05c81751aea0a74701846305650a766ba85eb08c6582c314851d1caa0a347ae41759e66001423840b98ee619342f385e502ea384c08680b91c9e0d6c2db88b727620c9414e435b809e360a192c5eb1e263d4205cc773007e0b240b08d85144e144c2f585e900be099421f8617017105d62318d750bd605d470182b39c320a361648ea682eb35d42f581751cb6096e0758ea682eb17ac1648ea71f1605846c7815d8fe20a3204cc5eb0bce05747ab817509e235d473c84631f223f7c04c84c508a5081e2f485e50e6e1e4c21b417582ba3d5c2318f9102ea19647ef8c0d1cf105d604c815d1eae17ac2f38453110a227445d84cd1f7a304471b832508d23f620aec04102ba3f3c1038fde82bb194c1ad8f7306fe3ef42a580051f220a8c15984f10a2238dca338fd90a8218c42c6815d04b500162a58487088a26440ba860700090dfe3298501054613347c8889d08ca21c42a78fd886b7010432985e70bca301c44a8f911f7a0d6c7ec854f0a2221ac43893b1117607dc2da8da703362ffa1adc5e70bca180c2c48cf2857f11947a5428d859220e2103c50b051901f62938207057e300c2a6858b00f90ce62f485e50e6e1594453841e866b142c607428d8bd2179414643258bce17945fc42c18956127c29d86530567145c15142a98bce17942a7851113310a8e5fe93eb1d050a760b08d84851b1dc4210428b8a22145c715426d9dea4e6c1ee420d8c8a001c9ff41f78bd617a45f940a381d6362204fc09f014507a636a88ac82af0efc0ab80e103d246cc8da968b238507a640292bb255e19441924157a06a201480541498612143c558411988160c22084c3a508fa0a4408440db800212cc3eb94bb01b5034e1d28127029a07aa064c1fb074a078c03280d30191023e1d2808f011207aa084c61f00b5041e0fb80aa81f3080c2a440cb8ef603e205cc65129ca4dba045c0690501009604584f1004a00cc2e987d129d2080c256860d1aea582c9c9842f0f12207c3c089fb0ade00643b081570dee08341f583ad01720a9c695826d1a45022e01285d30fa253a4101828d08f612dc2568d752c164e4c2178789103e1e044fd801907821d8410680cb14e6022a072c44b0686210a05cd42d075e400a045cc5b19ca32546678cdf19c631fc38b87c505810096a7e85d30fa21e043b08659085a10a431394d100660ce4012812f020e0424101805b0c1a088c17089330d5500962e987d12a16174c3e887810ec20ce405a814913f6523440f842d0852022c0ee81e305c211f4003936d05520a7408c83211c4e53442e987d10f021d84a7e878900660fac05a83c1103e10a40128335076228d45a98acd16c2039405c408b8ba61f443c0878906b611bc30394d10c5219643b094fd00660fac05a8149054e27eca46881f085a10a4321828b0546348c695808b1fea228c02f81e9075a28f40708a8c811734ac331840f0fa200cc2e987810ec20b643c483eb054e1d3c1e089fb291a53443b6836d02d609347c9828d0ade0acc47d808b15ed0ace1fc837f0566284c36a883113ba1a8c47988eb108e4e9418d867b03ea5a4c3e2885f0e161c0446b89eb08810dfe1be947707160c5c637408b8566284c36186890daa022c1d88cae86b7174c3e887810f120ce43b0803307d6207c32c86971e22052433943398ba61e243e887810ec200cc1f5865905a105262e987d1291a207c21480d90ade2834256814885170aa4145860727bd0cd62dc9683066a0d6c146837f06720c5c17c8a3a86ff0c5c519435b96b20a3419c82f917110ce61ad828914b6060419c835b05120604429885f14b60dfc1c58a3e86ff1f2418b81f114310d6e83082d08673214c42f885910ba205c5c88b7b15b21f142d3890b03e21024a538b8306f6046c2a2433587ca0a3c83082ce863f1d3435441d983b21062187c1d9112d05ee0ec817a861707643a840a383b2028a182c1d909810a760ec829c83fb07640fe418f83b2063a0f2c1d903c903160ec80c485fb076450540ff83b203fa17dc1d913790afe0ec8ab4835b07640d642a983b2139a151c1d9140d06be0ec81ae8517076421c427183b20c1212dc1d9070909660ec8612847b076448740f983b203e2002c1d90009) (ReplayFast.packedGroup 6 0x3140568001074a00cc4fd817929920ba49db823903c6034410b88b304f2067625e95f30f2905e605680c50bbe03fc3c4945102ba05b60d58123024e11f40f3847117d20a1a07fc1fb0bbe0e940c3953907ce0a6407f81bd1c6a1a320aec1fb0376358c0ee808f290103fe3b08784818b177c0ce817907ce0fa407f80c513f607ec0dd81dd276e514423740ff833a05d40bc83e902da031405680330bbe27ec0fd849d07820dec0dd81dd24364edc11b80ff02de0574691419d800205d40bc83e914e905be6b181fb02de06ec0ee808e82f303140ed416d82da05d63e7965d0dbd05b60bc83e70bbe27ec52d83f1015a09dc000847128a21ed20aec0eb0ab605b436a8892818b05e40d885df13f6296c0008123024e031423e953314e903ee09381ea817306c406240ad94b60004a3682b911f1029687586d521d902660758ada80fb03ac3194045809e0a1a01dd3b311d2201a002c00500fa00ec02284691be1011600280451b5a37f401d807d0a2a2fd42318dde808b00140228de71bfa00ec03e84690b6637c2022c03b0a46001404c80451b6502666ba803a808b001401d807d0a4601446fe85e70bca118c2348ddf1be211443b9888511760d0c2db8dc3032e280a01dc0051ba600ec04c80050a2237c201dc099015a011401d80a4815b00146e94045800a374c0008099000a37f46f88d6b0a2216cc5bb80a5116e011402393b11b6600446dc825917ee0ce46fb40a58ca600146fe8df104ba2dda04cc07d000a11946fe8dd31bbe1a2422888852766227443588e927a636b404c8df5099a36cc6f38521015a029204cc0051bfa13c4280850b1bce37b408680991b6636bc052cdcd01d64eaa04cc00502c60d2c6e4407d8956001600284a700fa125404c84fb0ee60aa429d80a5096a02e42848939090502e600284a700fa125404c84fb0ee60aa429d80b903a6148c05284b50bd6179c5bb88bb11de35fc25d87630f1234341bc8d2c8173029425a8773055214ec2f285150b7622ec4778d7f09760d4c5f482cd07f50296052835503a5029605c84830ee60aa429d807d092a148c052819d092502e603e84950a122ddc45d88ef06a235fc1a183fb0976170426340a5814a120c28482070a0502962f581610a06057429b4099800a129c03e84950132120c28c80b9096a029429d80fb093e0f3c1a184c681f719342f5828b0545029623380a5093d02e600284a700fa125404c84830a3202e407d8d750a7503ee03e84950132120c28c85e70bd2179420e85170582162460d8d1e81730014253807d092a026424185190c9a17ac0e980ad07f60b2c3ba8ea7093e0f3c19f84c68133026429d850b0672140a04cc07d092a119c28f849f014a0262056c10d1b5d02962f58ef51112200c03e8495007e0b241aa8e81015a074a03ec07d0a76029424f85b308ce13ea052c07d0a7617ac77a8885113a1334278828b013335d425a407d8082109a002c0990c9a01f40528041084e1094151887111762ddc0028f7b08ca3ed2002c07d014a010404c864d084a21ac9d882a30bd2179405c800508ca386429080fb1f02180c690854b02c23d740fb8d8e800b0104326842510e222ec5bb886b27624eb41518f85000a0d441a18f2d1dda4fe42e0839b1dca3b1205cc09900fa0294020864d084a21c445d8b7710d64ec4151835501723e14002c00504d102e604c807d014a096c3ba864d06aa046c151841d0bd6179c2328e5b1e4205d405c8603095a332c68440b98bce1794693851901723e020bac5e50b7e170c2e5826d162e12bc258829d154a05d45e2425b80821934212835510e222ec5bb886b2762096c002846504d33f0c19c8fd4800b00142328f671cda07dc12c8d9b07e63a6a12dc0410c9a109443888bb16ee0a8c2f385e51f0a03ec7c085190c06349c2e48d3281f7193415180b986723e2a052c07d013203ec052825b08c611a47c28b77117623bc6bf8eb701720d1477083530b823c8205cc09900fa03ec052846908c63e145bb88bd120222ec477877304b638642918d7501723e2c72d8f81059217442d0425b814a03ec03e809904b63dec266889b11722ddc2348f8484b7118c052424b8ada350a052c0fb01323ce412580fb1e7201f404c85eb0bd2096c7a5877316ee22ec4778d7f1d62029413482f908b2344c26a8d0c814b029422c826d8bd617944c884d51a150296052869b0bce17a42f294c51a4e34ec6a6948d2ae5096e07d829484973d0c2d982be81f701f404c864d0bd61a2477a88892766200c41788e901f6092c72782c90f3a13fc18a86a6849701f404c85eb1dea221445d8b7701f63d2c22685e70bca092c36d85db0b8617346a68b231a2a1dd425784b11e32352414e8ab717a60b34a6496a4849717ac2f3824b0b7e12b4684424b8bd6179c2f28d0b1a4e12bc25885c91a5e2a9469986a10eea2f1478c8175859a532412540fb88d217ac77a888511762ddc44e84cd0c9a3ed40ba8e6d1aea148c715803d087a3cb45f485eb1dea4ecc4748889107e1a2415382cd15421a9c762830301f505d62f58ef51112200c01f82c906aa3a0471580ad832e0eca03ec0990bd613c40ba807d015a0cd47a58d7508c639b41458f84815b01f404c80ad04b609b4234810d051a0a562328f38851b13c42f586891dea4ecc474828b1c9e36bc14a8f188517)) (q (ReplayFast.packedGroup 6 0x12dc1898355239d036e026808f01a602740b5816502a603240328d7508d207642a9814901632bac21a8327053e1d52047c0d3013a05ac0b280c900ca01349c986291aea09ec044808f08d2315c37080eb05ae03c452480e70869023e1c88d75011e17bc57880b1028a0cc407581bb2c25034e04e816b02ca019402693930c5218946ba810500d63cd413d83912afa034c04780b182321e242f78afb043e0ccc4a48a310162009c06d40d388d21b8416b8a74819301946ba809d072a01349c9862901920ccc2f740c9872e071a04ec0651aea22d2032c04d1aea01940af812f02162612032c04d272618a46ba809d01260194069409d800201349c986291aea0e940af8161011200cc0a680d3019200741da809d08d2285c16a81c90941034e0af89cb1309032606480d281af01ac103404b8096013c0b940cd81ae05c2059d2a50e7e4c32050c30b0d0502160008fa880830e443554029952e340418b8c9e802300a40719039002201040428069014202cc1b8824d030502ce01480e32072004404280a1237a010495a92df25c203ac4e3968d03d215f495f88291752500c1ee92c48143012c1124085810a0044140828a810b038c81c801100522022008c001054e00448de8085256a271c40240858022038c81c80410306093406182b480831b840f34011808200440f34041a1825a3496f92e10c8a0044153804124ce0b3495380a101ba021496e846908ca4ad44cf92c480831914071903900524ff447483b70b024892008d2e10dc2544436482a701c640e4014804108c6040400892c518224b7c91286f125ad010602092c504d64302020d2b5054e1b241ee88e9272a4eb4a8880e320720044912804125be263c9334041859a4b8486080e32072012c01482270dc20adc96f9225041219940598041256902ce07190390052118c0808469258a304496e85a525ad02860719039009600a411382cd254e430410782a7011202cc41a828f042618f44b880fd0eda51943548117021623c41338101101a00f40cc80a1024101063278041054e508c43a886f1006500c14a9267059a4a9cb4683dd05321aa496292dd08ca4b3c07380cc852b21bca018875100621ac9d682a70fbd09ae97092b500824b7c15386d508ca4b7414a80dd010a09ac9eb429980820a9ca1182f310de1a2ca0192670d520b343bc92a6852b4ad496f86d50082038c81c8011244a001c61f41e780024b3c96f86d905324302071d2df03ce4b3c03c90c101c61b8416e41e783ce0aac95a82bd2181079e14a849d2d1a02340758bbf2a662b1c0f34295a59e03a4075829505d5060e234846303050af63238035054e118c962843325c10aae15592e08417082c25e4157936e055a15cc1fb025224fa159c2370ea619b410e9404855315c438f42a385ae0a2a12eca9715322a4c53d82bd1445045608a95de84ab1ae453141d382c6285a0c5c04b05ad034e069818a820304041538be9136d0406231826703a611a4080835523860d1494581170df64184311833304f226c20e9c46904ce040432681d321864b1c01e825506aa46fa12ac68912724b8c58086d5100e267447580dd274a00440039569244d074e0e990bb04aa200c47982a884ab246406e825506aa46da12ac04d0cb224e400892c9144a001c91086d50cca09720e9c7730c9a4ef447888ef11d6200447a93a506aa074c0cd8245807a3a020e9c7730c9a421449c90c521821b5458982548203099c08090bf25b64b643d592c301d61e92080c2670202141412292e5218e4b2c075803d0336074a122c2670a0a09141aa82a2848b099c60a864d048a4b8c86192c70daa00f44ce80dd00221bc491342458c9a1bac3b9824521764ef43c384ce848b1dcc3268505020200f40cd824506a62fa415984c925460b3493042b38ff223a474082a98bf21b5496442a384ce04044db91bf210a1b0c8db803d03a50a76180800684cf099c14e913f054611a489d42a3a29241bc8a38267053a44fc0758465227a1a246db4267a0de099c14e913f08c644f48a480eb228e0a8c3228ffb006a10ca133d13b04ce45241549147000e0aac1f98ffa855344ec8a3914920de010413382ab0daa3fec0008011187e445a133d10301d6451c13382a9100a44ea154d103228e099c8379145053a44fc8a481a908c644f214ec49d05390a8e8a391490c8a118c234913d228a1a24151824d0352440c6ba8279222e1b54403866511d223ac9d993a51af619ec8a0851b0e6e450a151d14908d24514231913d0002030c00381a920c2440a14ed147227e1b6400086e120de0a660738a94852b5444523428d81d62efa145c00107fd09fe3ba935c84db1f44a85426982163f7212ec64d0cf62384a018e0b0bf1096e36c86d721f909661d180b4840f019424d41f78ea627020f3ca6d10c103be16b80ee810f03ac16b81c1010d076e1aa91c883a713243fc8e80837b2b9450d41bb851e0b3a077c2c701dd06c61b4836f04fd060e8de92dd25c243040d492c482f30cf496841038206091a0bac1290ea905b60a78216800b001440d40ff800a235a062c16302c20a1a047c28302a6057c460808f050502b652d8001015a05d453a40ad818a02b42ef80ff030605e435d815d0246049c5388ad1047251440b683b4830707ec2ef80c5015a0fa4030947502ee060c45841798bbe) (q (ReplayFast.packedGroup 6 0x41840328057024604a40fd83a506f6058c0a78077011218ec05c80f303d60b4c0c4811512fa2aac060823f0261022601d812702460004094840d03f6049c091805700ca000401d82270c4e053c03b81630c5217c483081290486030442b811501e611f41cc8b03005501de0db81ad05a611f41114065816a015c1f181870246049c0fd847d017a24542ff87651291015e145803b8246049c03b814f007602240d6403b800200ec0328a7500ae019609480770076024c047814f024e00cc0fd80012b223f941698305045e0b9201dc0ad011e07ec0df812900ee058c047815f03ba06140c38189007609dc6ba8065278211c407b812d298900ee04782d7030e01dc0a7815f07220e5c0948283011a3a7c01d40938dc2023c03b81fb012656440df846f1fca062405782d28127000453a805780ee053c091812703f60e9423e816d011a015a01dc2d11e0200ea047c123024e01dc05c808988fa02d203bc089016a04dc0a8857101b201da044c0930112054403b80b4811302240fd93e3011d024e0448092811f022409480330af61d54541808e81270a14aae81410246049c1d28075173e1f5407d408981120e940a682170169023e47d8010811b0e945764077874a04f410b406f8f6e1c1c9ce8cfc806300c411c875a802b0054588400f801e302a01cc039014500b601683d880cf156c1004065a6fa01da031c5f5122d013e1d2864080930cec1a69100808b0eec53d401b8d96129400cc39f18a9005e0938017009e01940314017809e018c16b83e500321f3c1688017182e5a1c36f401980920114031804f024e019c4f980192afa00040b180f9097900660278063024e0144022806713e60b4416b801900360dac1e2827108e2196c12082e106ca0a3c31583c7028e056c4c385fe80cf011400c8001072200aa024c0450032018c0278051002e0b5c23981b705a20b5c024828f016901262f1847307de0a940da877d0efe063a022c04500320054000813f009252441ba87990f42040ca5d86aa8093000402286ab00c6013c4d2805100920ef409380450032018c0278015079a091c35d953313e50066033804f00920a1c0b1814f0032080c033812700c6013c0248283016a0b5c16889f3051e0b841368567199a016a00cc06700c6013c0468019186a54cc093806593e602d200cc06f00c6014402782d10092019c14182d704d2000400d8019002e049c0a7815b016a0a3c149823b05c20fbc02d8195011e019405d820b02d1023eb228340811b01bc1cb8066810f16ac5f1406f808a019e03380010d55019e027804900a2005403383bd04924e1c6aa85dd1692055a033c2590731019625e81b480c704ac031816300ca0004075804900a2021c037806714962ecc0938adb07aa5aac2858976810f021404681272a660fd2033c70b00dd019603183970515018e145804580920112023c34b141d00fe0318047007e4362031ca8923a9010e3e68bc32ab900ee7b18bc8805f00bc0af803a805f0004032802f0b8a00bc032811100ce0c2401d81ff06f6013407584b7019e118c23484bf03820a8c16b8087049a09ec56d8a750142018c46a82d90c8e1b5430880430f722f7c3e18bd4805f019c01d81ff005e019402683a5011610d425e80cf08d2023c15182d701de1be413d872516822cec9e0408b893a230a033c16b0075018e25b808f05ae1d6c53a403b80ca00ec29480630dc204041a6830880c7019401d8529005e00042ba84bd2be60c241a692a480771d24032803b00c6019c1d282fb0a0d019e031808906cd018e183806300d2022c1288b7280c7019401d83070a56148c02680930f120e940948089013a0bec4ad82d50392287456d8bd70b522f8201dc171116a00ec017837700ca1c9c0e18a4c8077000401d802f00ca02d41f993c105da599c25e403b87e6019c987930d26124bd4952803b24621914331883304be018c46e8001272a2a5c64f82ff0461019e01780650dc21714129403b81664c22017c02f08d200ec98d803b005e11a404c846301ae12c4257847500ca0e9403383f3263e4354982957d1dea03ac53a888905a6200c17d830915c60912033c04d01260934050403b809a00bc234809908c6035c1da84ad08ea019401d806701620e9407582d715b6066c184852314b2256c56e40b180ca00bc2318469095e12b404c80d70962013423a803b00ce10a486b83b5074a03ac36a82d717b62b6c53a85a30f1655f45ea86710b3100ee98e90d326061a2401d8ef4813300bc23a8065074a122c244841101321af423484ad0dd20f4c4ae808f07e602c45618349263a434c97d9303246a191433186891dea0824a9240b18dd2104498f90d5260a4bf491b86891dea082433388870c9a2082050d31f21aa4c1498d81a9239d02662148064811f0b5c046402f805e019e1f9957d016900be03284290dc2019c032802f0a520c240ed80eb05ae00040eb406780ca15d4017c04d013211642338065074a00bc08280930bda019c034879b28ea1af415d8a150c1202841a4962102ea023a050d31514021ad2017c09908ce01941d2802f013b0224050402f81d60b5c01780870dae1b845df409992860e0407582d70dc2023420a81d7086900be0e0802f0131023e4d382de80cb000404780d3013a05ac0648065061235d406d81190bde2bac0a287550162) (ReplayFast.packedGroup 6 0x243c682cd02c64d5c926935920ae353c157927280a7058c9ab924d23e2191c0b1935902be415c87382c90541011e00c8051008e0164029801100ab0d2c8f840478032011c029c0090e61010e9aa935921ce171c939403f93e60fd201ec1df0abe14ac5e8402380322c4c806824d053a006200dc01710d900663708c6121b202d416c93290036000400c802310960a4c148803d007e0b3413e827725d6411c91e957d01c201740da8417145a0c7201fc0190036212c14782910526008c12690d905b2475416b81591052211418d80e1208e09ecabe81b5082e0fba01ec0b500364ca486c884b01b2008c16c92b1162a00f48ea828705020c64170840725d600fc00c801b109601ac14780d9074a17cc1f7403f80860e7a01ec019059a4ac41a392ea8047006c0a58b7104e6411a00dc0b505b2008c01e932b003609f413b932918c2411c91e864527f5006e011801b06ba411a00dd3290dc2006a01ec001256200fc86c803d208e09bc0708a36807b00fc011803d2562095c1f9923c807f4c8416c80232652198c12690d9007e09e491e8ff9272a2374106932a807f4ca4990904714224caa011d1d52b5e000400c90d9007e008c239846d05a23c442c7805304ca093c823923d00da0c3a029d32b2b5e0b64990800109fe209441693950fea3fe491e806d26420c3c823805f2c6900f63708c6116e1008e8ea92b104c600fc99080eb26520e0c3f38827274a3184729401b98c209cc5b84019a6564ca437080648013002401185771ae900263708023001235d460986590046014c5f487390002027c1f980091026024447e820f29b6044c0b3815d007a0064a48866d00b611ac0a1845b03f9006600d947700320c5c052916b00aa066c490403d80460fcc00486591026024447e8267007a022c177807913f2029c0cd9095214a00ec863403d8cb2008c40988fd04ce00245f482a702f2034c85e80cf007a02da053d2e5244e00ec9344055a49e4d749ad803b24e9008e000865911fa008c00887491aea014c10785c507e6001c05380550dc257cc05987a91c4e23ea059c0cd09320c3447d40a787e6008c048935724e6493401d93588047024432c88fd00a61b8400083f3004602cc17380a702e1008e029865911fa1b8400087491aea17141f9800701ae024410795f305de033401181df1366064435e8a9a80471d24011849881232fa4166802f0dc219640298001012210bc40983f32c42036a048cbe9059a196447e8091000200bc370805307e635d406dca59135e0ab44b840d780aa2c2451f40d3a17a1964029809701a5033e85e92d5100623cc32c8053019e4b0423392d11afe034e93196a3059a08a2067c80311e64b4c3448806819325fc67e40c18bb6007c0ae40bb851e23fa05cc9b302e60494199804681671d245848c428037006ca3b40b1993a128c53d4049846a0122057c01f28d5028e00f83b281430e5c154409d87ca241a04cc38d165623ea049c01f02dd024600f81a4811f0b4458d408d8aee1d1ca7b80d502e203443414089ad1e0384052407983c206f43f14077802e007c5014069803e123a032c6d50519016eaaf829103ed015624e8ac504aa1bca027c04f0cb2016c86288fd1fe234d4850805304520a9c830824d1aea002449c852921f243c483d90fd0c9a1dcc1a990d5059a42b416d8055192243944798463108e43ac074825b0635013e6ba865900a6016c86288fd1fe234d41149061049a083c05a90f52142017416c8753039e013c06c90e110fa3fe429c883721e21fd4291866920f5013e14d8091005a135c027405b9aea13c432c805300b643d40328ff104520a9c39d8347005e0b341a690fd215a41ec326852b0a4643e487887730dd6161202dc05300b501966ba806521ea14a41a6907a80cb000403290eb0dc203a412d8a9480cb01e41bd8d750ab611a423190fd21f243940b9865900a608a4153852321e20d1c326877321aa01543b190ac80b70d3419d907b216601660858529003e04ba023ca0f008e4e82024c0e50696012202bc01f0fc100ee3458807076e23a2015d1f106a24c2200fc1fb024e048c01d8065003e016401581dd08fa18ec1e6823c8057016402b801f005600ec0918129024e07ec16882d7035608b4034817a80b3015c00f802b0246049c0008059074a1f5403682d080b302e416b401f80ae00ac168802b00ae048c09381fb003e24d4084401f80b601dc032812903f6001c00f814f0372088a00fc1290056015c00f81b92ca1007e01d8129006607ec00f830503ca04fc0a0874900b101de0328cbe80d30424182813f0479016e0158b9700ad00ae03280570076048c0948127006607ec11386250c4e0224015807702a204fc5fd81410e92001c02cc05916920042015c057024e00ec11386290c4e418403281230252016c01581ab030a045416982a50eb655f41788470805700ec02d800700ca17c4044949100ae049c0918129006607ec0df82cd155200ac03487490a8e0042034c12300764184093808900ae016c1668aa90002058417a402b80022d24484802a80b7015c04480ad024e00ec11386290c4e18948308065024604a40fd83a517f618ec02d81eb0356061408a806905a60a9400a808d052e2abc49d8275128102360e28a81255640cc85a83372541022605681270076089c31486270c4a)))) (q (q (ReplayFast.packedGroup 6 0x94431886510be072c1b08a8b109a223c429878f0eb2073409c81330e1221f404d84848007004c05681a106f63ea405a8107072e00a40d180c703de00340be800318960c8c0128c93005e02fc6c68005909a0012017c013015a06841bd8fa9016a041c1cb8029001a000c64e87c1018e312c0be8323004a324c35887172b62326409c8c970ed600bc101856f0acd00be64980b1193a12f494d86d525310096abe94c904560a249c081328007004c05681a11f5202d4083800d03de0dec1cb8029018e0c5cb498c5d10c6217c191884d10a604cc384822b0512000a006cc71062e320a004c0131f5202d40048397015650143bd802a801302b40098fa9016a0934014802f06f6041c13d80c7039e000c1448009004a0032017c281002602b40d080b5046e23ec133811f14d211ec0ce402b8f9a0122012c0b51f5202ac05681a10eda03ac0128a95193a320c01581ef01525a4c0be885f10a60e840c08321063e224a012c0ad034203ac0178805004a12f41aa916a804b174c0128071033627f48b2402f815a06849bc940b097a047c3e88fa714d100ae54a8c9d19ae320c0f780df2d2605f4432885f111e214ca6f8480801b229425e87d10ba600942014009893a57cc01283d08007000c009808e8007004c7d480ad016a000c004955b013255f4a6480c707e609dc16692ab14a24ab436a8a948013004c7d480b5097a1f442e9802508e200342e989fb0409000e0098fa9016a0e94001802b26fe2a54623800907e611cc23681cf0ea655f463e4003843608741d28277039e1d4cabe83d1083a35d401285d92be611bc0018461005e087c52c82cd065500be0e7821b043a0b0c0c682cd28ea00c2016c21b043a08dc02d402b856623ea009c0b50d76004ca9980b507460f2a009c0b52bc63e4c05a83a3069e1aeca999685016a1aeca9983a3069e578c52286e1093a23ec102802d017a00ac37380350dfa004c30a939c805b23ec05a83a50eba00bc01680350dfa004c5f1939d130616742ad8092806b32846828911273900be3ae88fb006a32846828ce70ac64e72016c8fb2b9e00b4017811305120ae4108403591f61c1c6728087193d00b62b6802c805f212cab98af8805753dc14781dd03c6212ca7a402388620b4200cc7550af60042005c85b152d000e01b80190046000c2948d7503a5000e001802b0a56002c2788523005e00ec0af8001005614ac370878915320224681402f805e4c3c918930b260e19343b986eb207e2b54986823304c100ae00580511aea4e4c3218629005600bc81f8ad524624c340d3835916a206ca015c035072e35d40158039008600f43c44043803e26a201ec051272618a402140399aea01449c9802b0c5200e401e80438b2600942e48fa30ea900f6162803d0e0a0b5c5db403d807a158c67f8b630dcd00f616b8bca80731e24076877719ce158c5e88cfe806b418401a803916e600f42a38ad506a247c201ecb730a561e2400f896501d900ee3bb827e80731cbc830800b058a00e4017903f23924c34110923080732744465801f07b500d65178b7315aa2f442ea802507b5002e0018d350dc20b5c0424003800635d450b4003942e2c242958749001203d40018a4f152d000e01c80090a4613c400187770ee64c3a001c003207e4c1c86682f70dd600d401d89010fea200403d800b00f900ee2d0930c800703ac1a390bd259a311c0cf86eb00061ffc47a85a125a500e69848347002100de00c8023007600e401e804709e214ac2918b09006e4d3c375801100aa1d8c0214047806e00f401c80111aea015201ec0390a5235d40b086e1050e2dc49bf834b26f100e60b1803702be415c69a91f126b24d5c32280eb27b600e421d88270c2e23b201bc01f000200dc397855b00a22c2469a815b0146011c9c982fd0c4a1b840278d430eaa283401f803c809f12a424b40478ab601440928047049650e49e780750ce21ea46138af30109011e092852b182634d4000855b00a21ad4370803d010a0b8c16840378ab600dc051814f008e013c1cb8c05145e1572027c001009d011e0008047009f1b8401440478a56304c00f837b072e2684a4689ee806f011c01b804f16e6582c32c8286809f156c3a44037808e156ca17801f0a4614ac027955d279e50e44d980b90f4252345a88036809f304c2ad942f0496156c3a48b0f19fa33bc51480630b5e1ab4682404782be0024023804f23e9011e0af855b0e92011c36a86e11a01011e023800923ed011e0af834b25a900ee0118019008e156c01d805300b2494401d925302be1b8414186d516e1016602c803b0c8e199410480a30e6e01748f791f7082613dc375852d11a6238c34488f523ce2c8423391f280bb03ac02c87370076156c110805302be1b84141968f16e1016601d855b00b2014c48e828a80b300ec8fa82d100b20d0c94c4059a3ea4d7c15390eb09fe20ac47a80a326a613dc37580591052500c4129395021601dc4d2852b065e0cb41ac81a904324d2430b869f2c6101661a18b2125324d6c295807680a71d24584828116e5013e1a592d28077002432c952d059a028c37080530076416c027935f24ee0e7404b883d100201f201dc00900b200ec82e844300fe43b202cd0a92052038403f4053a4a2492c9299211213a1cdc36a84f70dd6171c671852b249d011e00c804700a6) (ReplayFast.packedGroup 6 0x4c0058b7480230964001400b99420c4454c4005800a156c05a80030026305c00581410ada10ac1c6801100122dcc3828b748023000c05a86bb00260a2c00f80af04ce0d74061836d0e52062c16882e1035d002e002857b0006004c14580b5182e1aec005835d018605541b6818b05a20b8401f800d835e0fdc011400b800a000c009828b016a305c2ad8a610012007c02b860529960b346aa400984ba0c443db4005816a000c00983a50746002400280270042071c0b98683021a0e342a88018801353f40014005816a000c1d18013051600240058b490022001435a8311065100169c380048017000c009828b0dc2127435d953307460e9453e95a1002e012c09d817102e6532ca7b814b0512364404a83110652271a004c6e1093a1aeca9983a3074a2d6c64f8ca1193600246258a7d2b42005c09d817115ee53dca3e8c7080130d641c393870022568c002d5e32b11000e0028029001200d46258a7b1f5202d447d800b19360e24001855b0e0e290c65088c7118a02b4017884d27ce0684638968103e6325c2b68a688007002453d800b0712326c002803511f6000c0148c4b016a00444c595a31366003463883310dfa0c8c6509283015a12f40d080c702fa0092006c009000a3ea400680b48017002400280b51f5200d453d802900660684005800d805e1eda005c1ef040600cc47d8c4b18e2031c37e832302fa32840128549192615bc05f841b192d000e0028029001200d435580032c0100163558397000a1aac00480ad1942030400640058012006c6388015045600d462581a314f602d40d081ef02fa002c191800480171aac7d480090342006c63880b5002a08ec00583a50526031c015821d059a032c9b88ca128fa1c3c64d857314d100ae3558fa9006a02d400a801b052201cc016802b018a04da016c01b006a0fbc4b54005909653240418c93192e02fc38c8139000a0d8a00dc00b001202d47d486ab2ab6324c358828f1096005411c80351896068c1d2801b01020184041808d034218f464b8a69023e1dbc38c8ca10f76566464c80bb12ce070c50189e708ca45aa00dc3970d5500563558397001202d43558fa9050208741d287530e2a278c09b8ca10aee00363878a6880173274004cfa90d5602d41d2800900160054006828f109617dc52f8045005e2a641eb95fd10c62194426881701020e5c0468083034229a454795a72af62a4419080ba801b002c00a8a9500121aac05a8a6f0786003442585f714be01143e48863109a5a040418a8e801b002c5378289006a297c022800d002b07e40f88a930066288a006c3230786002c54a80150f922a6442f80ad10a61c240d0400b80121aac05a81f5062e00b400d800d00160a2453f83c30d5631741be8323002a340c05680030342099c384811f10a629a442f847b074d0056191837d07860744afe400b8036003418b81f500121aac05a884b299217dc66b8c5d017e0df40058b0d015a340cafb803680173174191817d00710026014800b062e30cc05a86ab002a00247d4401580160c5c0fa802907161aac12680b505b23174018800d07860c8c38396931a06218c42f80ad0006213442981a12bde5a04384801510fa0a24425927e8063002c00dc3171f5202d4018802f07ae340a005c029016a3ea4005802f10b5002e014803514be006c1c58f790d5602d4537800b07860c8c05680030342099cb37817d023e0d840128a69027211ec54784bd2be61dac94140358d563ea405a83a500820aca00dc11b11f600d401d83170e9e297c01e80290e2e0c5c7bc8fa9016a0fe4b37886310be212407f801b0d6229bcaad8a8a80773de4014801702363ea405a88fb006a0c5c52f803b0642042cac6847d051e02f417381a1045659bcafa81328077297c47d803b007b288c056800a80773de40148fa9016a59bc4318849003629bc04e885a80370f540f8801b080100d647d802902363ea405a8a9518ba07d401a803b00625a4c006886306461c1c4248d0306ae02b400d81a0806b2a5400b8fa9016a0054085958d161a11f4719402d802e2a547d486ab016a00b4085847d02ee1ea401a958d006238cc1ea81a0806b0e4c0f6402d8d5602d4016823706e500b654a80b51f5200ec018800d18ba0c8c016817d006900ee1e083c303aa320a016c6ab072e31741be927b005a00d600f8b0c805b2a54018800d18ba0df408d81f50d56065c1f780a119da5a0420d884f01be047200dc32302fa0f541be86ab049a02d416c80291ef21c5cb4993cd10c6217c1b0884d10a604d41af82b10e1100561908317073e31747bc8029016a0e940e183d52cde00c4431800d06620cbc426817d2d0218c431b86290042043c0128ced088e0852004c3a5046e2cac1c88f932922073c3a9802d0362005400d800880633ea4355831703ea02d4147884b006217dc62e803519ea064c05d876f0642340c1be87bf0812218c426957b006d00d60188fa90d560c5c05a83a5006a07541f28d030e1e29a41cb808c806b00d40d0817f062e1aac7d480b5051e00c42fb8c5d2ab6335c05f884b03ea0c841be8039883600de0418cec806b02d47d483e31a9500c601480b51f520c5c3838d03005f161c3b083e512a9000e05680131f5202d408380c706f6068416c80eb049a0e5c014800314be29ec61e8a6f0e2e0c8c0f8840902fa)) (q (ReplayFast.packedGroup 3 0x4c14582d700061b8424e80b5000a003460b800f006600442ad837b07460f049ce87b6801b02d400183a3001a0014009801529aa01a200ac0b500061aeca99800f800602d400989f30515003600180b50d76004c145953313e602d4002800300260a2c35d82d102d60db4026837b07462b1c0c583c10dc212740a595e32b12005400782e12a66002c0a9800d0e1e10aa00ac6b507d9001600180b50d76004c14583a5000a4f04a1081e301aa0a2414780150dc2001c24e83c9002e0e8c563801d071a156c1f640178b72025200ac0b5182e000a008c00300262a4c5b783111935001600180b50b720044002400b8006) (q (ReplayFast.packedGroup 2 0x54cc00586e1093a29141d18399027e0d741bd800700d202f42ad875d00dd001e008800300260a2c05a8005001a1b8424e95e3148a52ec1d1839906ba0dec1d289a1000e00241b2800f2a3e03242b1842b002a0a2410895cf06520c44ad140158ab61aecad0884b299636440688066801f0b34224400d8006) (ReplayFast.packedGroup 0 0x400180b50d762b1c00180b50d76004c1458005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34798 : (runProg 6 (evenMask 217) (s34798,get4 s34798 0) p34798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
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
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h36 h58 h70 h76 h88 h90 h96 h100 h102 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,Z6742,(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4696,Z7283,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5454 u36 36) u96 96) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2479,Z6102,Z2479,Z2479⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3663,(R Z6902 u70 70),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4854 u96 96),Z7570,(R (R Z1018 u88 88) u116 116)⟩,⟨Z2001,(R (R Z5668 u36 36) u100 100),Z2001,Z2001⟩,⟨(R Z2672 u36 36),Z6242,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u1 Z415 1),Z3848,Z7040,(R u1 Z415 1)⟩,⟨(R u24 Z1191 24),(R Z5147 u96 96),Z7707,(R u24 Z1191 24)⟩,⟨(R u58 Z2144 58),(R (R Z5786 u36 36) u100 100),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u58 (R u26 Z2969 26) 58),Z6464,(R u58 (R u26 Z2969 26) 58),(R u58 (R u26 Z2969 26) 58)⟩⟩,⟨⟨(R u15 Z634 15),Z4355,Z7176,(R u15 Z634 15)⟩,⟨(R u26 Z1398 26),Z5299,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2303,Z5988,Z2303,Z2303⟩,⟨(R (R Z3224 u118 118) u122 122),Z6611,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3465,Z6774,(R u65 Z25 65)⟩,⟨(R Z911 u90 90),(R Z4757 u96 96),Z7335,(R Z911 u90 90)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5486,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2522 49),Z6148,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3718,(R (R Z6929 u70 70) u116 116),(R u65 Z237 65)⟩,⟨Z1072,Z4882,Z7633,Z1072⟩,⟨Z2039,(R (R (R Z5716 u36 36) u96 96) u100 100),Z2039,Z2039⟩,⟨Z2768,(R Z6284 u116 116),Z2768,Z2768⟩⟩,⟨⟨(R Z481 u12 12),Z3958,Z7063,(R Z481 u12 12)⟩,⟨Z1235,Z5179,Z7734,Z1235⟩,⟨Z2169,Z5839,Z2169,Z2169⟩,⟨(R u127 Z3051 127),Z6503,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z692,Z4508,Z7216,Z692⟩,⟨Z1468,Z5326,Z1468,Z1468⟩,⟨Z2351,(R Z6019 u116 116),Z2351,Z2351⟩,⟨(R u127 Z3253 127),Z6640,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,Z6834,(R u1 Z42 1)⟩,⟨Z961,Z4783,Z7357,Z961⟩,⟨Z1808,Z5505,Z1808,Z1808⟩,⟨(R u113 Z2540 113),Z6176,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3756,(R Z6977 u70 70),(R u15 Z314 15)⟩,⟨(R u24 Z1091 24),Z4899,Z7660,(R u24 Z1091 24)⟩,⟨Z2084,(R Z5746 u96 96),Z2084,Z2084⟩,⟨(R u127 Z2849 127),Z6330,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4152 u36 36) u100 100),Z7112,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1296 26),Z5216,Z7771,(R u26 Z1296 26)⟩,⟨Z2203,Z5857,Z2203,Z2203⟩,⟨Z3096,Z6546,Z3096,Z3096⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4564 u36 36) u100 100),(R Z7235 u116 116),(R Z722 u70 70)⟩,⟨Z1500,(R (R Z5380 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2377,(R Z6050 u70 70),Z2377,Z2377⟩,⟨(R u63 Z3269 63),Z6674,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,Z6870,(R u1 Z103 1)⟩,⟨Z980,Z4831,Z7426,Z980⟩,⟨Z1923,(R (R Z5616 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u49 Z2596 49),Z6208,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3795,(R (R Z7006 u70 70) u116 116),(R u24 Z365 24)⟩,⟨Z1167,Z5087,(R Z7680 u118 118),Z1167⟩,⟨Z2121,(R (R Z5770 u36 36) u100 100),Z2121,Z2121⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6419,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4274 u36 36) u100 100),Z7133,(R u76 Z606 76)⟩,⟨Z1364,(R Z5263 u96 96),Z7833,Z1364⟩,⟨Z2248,Z5891,Z2248,Z2248⟩,⟨(R u127 Z3154 127),Z6575,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4648,Z7260,(R u79 Z750 79)⟩,⟨(R u26 Z1519 26),Z5417,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2397,(R Z6072 u70 70),Z2397,Z2397⟩,⟨Z3320,(R (R Z6704 u116 116) u118 118),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3415,Z6751,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4712,(R (R Z7290 u116 116) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1629,(R Z5460 u96 96),Z1629,Z1629⟩,⟨Z2501,Z6108,Z2501,Z2501⟩⟩,⟨⟨(R u76 Z175 76),Z3670,(R Z6908 u70 70),(R u76 Z175 76)⟩,⟨Z1023,(R Z4858 u96 96),(R Z7575 u116 116),Z1023⟩,⟨Z2006,Z5692,Z2006,Z2006⟩,⟨(R u49 Z2706 49),Z6250,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3866,Z7046,(R u65 Z437 65)⟩,⟨(R u24 Z1195 24),(R (R Z5152 u36 36) u100 100),Z7713,(R u24 Z1195 24)⟩,⟨(R u58 Z2148 58),Z5818,(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u58 (R u26 Z2980 26) 58),Z6476,(R u58 (R u26 Z2980 26) 58),(R u58 (R u26 Z2980 26) 58)⟩⟩,⟨⟨(R u79 Z648 79),Z4368,Z7180,(R u79 Z648 79)⟩,⟨(R u26 Z1405 26),Z5304,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2326,Z5994,Z2326,Z2326⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z6618 u116 116),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,Z6786,(R u65 Z29 65)⟩,⟨(R Z915 u90 90),Z4765,(R Z7340 u116 116),(R Z915 u90 90)⟩,⟨(R u102 Z1755 102),Z5491,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2527 113),Z6154,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z249,Z3729,(R Z6939 u70 70),Z249⟩,⟨(R u24 Z1077 24),Z4887,Z7639,(R u24 Z1077 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5728 u96 96),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2777 u38 38),Z6300,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4012 u36 36) u100 100),(R Z7079 u116 116),(R u76 Z498 76)⟩,⟨Z1274,Z5191,(R Z7751 u116 116),Z1274⟩,⟨Z2177,Z5844,Z2177,Z2177⟩,⟨(R u127 Z3062 127),Z6514,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z697,(R Z4525 u96 96),Z7222,Z697⟩,⟨Z1478,Z5360,Z1478,Z1478⟩,⟨Z2358,(R Z6024 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R Z6646 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,Z6842,(R u65 Z63 65)⟩,⟨Z967,Z4796,(R Z7374 u116 116),Z967⟩,⟨(R Z1815 u100 100),(R Z5587 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2544 49),Z6188,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3761,(R Z6982 u70 70),(R u79 Z328 79)⟩,⟨Z1095,Z5060,(R Z7664 u116 116),Z1095⟩,⟨Z2096,(R Z5750 u96 96),Z2096,Z2096⟩,⟨Z2859,(R Z6338 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z556 79),Z4172,(R Z7116 u118 118),(R u79 Z556 79)⟩,⟨(R u26 Z1302 26),(R Z5236 u96 96),(R Z7800 u116 116),(R u26 Z1302 26)⟩,⟨Z2214,Z5863,Z2214,Z2214⟩,⟨(R (R Z3121 u116 116) u122 122),Z6552,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4572 u36 36) u100 100),Z7241,(R u15 Z728 15)⟩,⟨Z1504,Z5401,Z1504,Z1504⟩,⟨(R u102 Z2382 102),(R Z6055 u70 70),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3273 63),(R Z6679 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R (R Z6881 u116 116) u118 118),(R u65 Z117 65)⟩,⟨Z984,Z4836,Z7430,Z984⟩,⟨(R u102 Z1961 102),Z5646,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2632 113),Z6215,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3810,(R Z7018 u70 70),(R u24 Z372 24)⟩,⟨(R Z1177 u88 88),Z5099,Z7688,(R Z1177 u88 88)⟩,⟨Z2131,(R (R Z5774 u36 36) u100 100),Z2131,Z2131⟩,⟨Z2912,Z6430,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z610 76),Z4300,Z7154,(R u76 Z610 76)⟩,⟨Z1371,(R (R Z5269 u36 36) u100 100),Z1371,Z1371⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5954 u70 70),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3166 127),Z6588,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4660,Z7266,(R u79 Z754 79)⟩,⟨Z1546,Z5437,Z1546,Z1546⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6080 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R Z6719 u70 70),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3451,Z6760,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4721,Z7300,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5465 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2505,Z6130,Z2505,Z2505⟩⟩,⟨⟨(R u76 Z184 76),Z3689,(R (R Z6914 u70 70) u116 116),(R u76 Z184 76)⟩,⟨Z1052,(R (R Z4863 u36 36) u100 100),(R Z7585 u116 116),Z1052⟩,⟨Z2016,Z5704,Z2016,Z2016⟩,⟨(R u49 Z2719 49),Z6264,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R Z7050 u116 116),(R u65 Z447 65)⟩,⟨(R u24 Z1199 24),(R (R Z5156 u36 36) u100 100),Z7718,(R u24 Z1199 24)⟩,⟨(R u58 Z2153 58),Z5826,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u58 Z2986 58),(R Z6484 u116 116),(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R u79 Z659 79),Z4448,Z7184,(R u79 Z659 79)⟩,⟨(R u76 Z1428 76),Z5310,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2339,Z6000,Z2339,Z2339⟩,⟨(R u63 Z3240 63),(R Z6623 u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R Z6815 u116 116),(R u65 Z34 65)⟩,⟨Z940,Z4769,Z7346,Z940⟩,⟨Z1765,Z5495,Z1765,Z1765⟩,⟨(R u113 Z2531 113),(R Z6159 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3735,(R Z6959 u70 70),(R Z269 u38 38)⟩,⟨Z1082,Z4891,Z7645,Z1082⟩,⟨(R u102 Z2060 102),(R Z5736 u96 96),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z2814 63),Z6311,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z512,Z4036,Z7100,Z512⟩,⟨(R Z1283 u90 90),Z5196,(R Z7756 u116 116),(R Z1283 u90 90)⟩,⟨(R Z2186 u122 122),Z5848,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u58 Z3073 58),(R Z6528 u118 118),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨Z709,(R Z4532 u96 96),Z7227,Z709⟩,⟨Z1483,(R Z5370 u96 96),Z1483,Z1483⟩,⟨Z2367,(R Z6034 u70 70),Z2367,Z2367⟩,⟨(R u127 Z3261 127),Z6655,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R Z6846 u118 118),(R u65 Z70 65)⟩,⟨Z972,Z4806,(R Z7380 u116 116),Z972⟩,⟨(R Z1892 u38 38),(R Z5602 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2548 49),Z6196,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3765,(R Z6987 u70 70),(R u79 Z340 79)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z5066,Z7669,(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2107,(R (R Z5762 u36 36) u100 100),Z2107,Z2107⟩,⟨Z2870,Z6402,Z2870,Z2870⟩⟩,⟨⟨(R u76 Z595 76),Z4196,Z7121,(R u76 Z595 76)⟩,⟨(R u58 (R u26 Z1306 26) 58),Z5245,Z7819,(R u58 (R u26 Z1306 26) 58)⟩,⟨Z2236,Z5868,Z2236,Z2236⟩,⟨(R u63 Z3127 63),(R Z6559 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4580 u36 36) u100 100),(R Z7246 u118 118),(R u79 Z742 79)⟩,⟨Z1510,Z5405,Z1510,Z1510⟩,⟨Z2387,(R Z6062 u70 70),Z2387,Z2387⟩,⟨(R u127 Z3293 127),(R Z6684 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R Z6890 u70 70),(R u65 Z128 65)⟩,⟨(R u24 Z988 24),Z4843,(R Z7451 u118 118),(R u24 Z988 24)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R (R Z5653 u36 36) u96 96) u100 100),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u113 Z2636 113),(R Z6222 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3816,(R (R Z7024 u70 70) u116 116),(R (R Z400 u70 70) u88 88)⟩,⟨(R u24 Z1183 24),(R (R Z5128 u36 36) u100 100),(R Z7694 u116 116),(R u24 Z1183 24)⟩,⟨Z2136,(R (R Z5778 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u49 Z2932 49),(R Z6438 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z614 76),Z4322,Z7159,(R u76 Z614 76)⟩,⟨Z1388,(R (R Z5274 u36 36) u100 100),Z1388,Z1388⟩,⟨(R u76 Z2278 76),Z5962,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u58 Z3189 58),(R Z6594 u118 118),(R u58 Z3189 58),(R u58 Z3189 58)⟩⟩,⟨⟨(R u15 Z761 15),Z4672,Z7273,(R u15 Z761 15)⟩,⟨(R Z1550 u96 96),Z5442,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6087 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,(R (R Z6728 u70 70) u116 116),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z6767,(R u65 Z21 65)⟩,⟨Z887,Z4751,Z7322,Z887⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5470 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),Z6139,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3699,(R Z6922 u70 70),(R u1 Z201 1)⟩,⟨Z1063,(R (R Z4867 u36 36) u100 100),(R Z7615 u116 116),Z1063⟩,⟨Z2028,(R (R (R Z5712 u36 36) u96 96) u100 100),Z2028,Z2028⟩,⟨(R u113 Z2744 113),Z6278,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z455,Z3883,Z7057,Z455⟩,⟨(R u24 Z1204 24),Z5175,(R Z7725 u118 118),(R u24 Z1204 24)⟩,⟨Z2163,Z5833,Z2163,Z2163⟩,⟨(R u63 Z3037 63),Z6495,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z688,(R Z4472 u96 96),Z7193,Z688⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5316 u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2345,Z6008,Z2345,Z2345⟩,⟨(R u127 Z3249 127),Z6634,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,Z6824,(R u1 Z38 1)⟩,⟨Z949,Z4777,(R Z7351 u118 118),Z949⟩,⟨(R Z1787 u36 36),Z5499,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2535 113),(R Z6164 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3745,(R Z6973 u70 70),(R Z273 u38 38)⟩,⟨(R u24 Z1087 24),Z4895,(R Z7649 u116 116),(R u24 Z1087 24)⟩,⟨(R u102 Z2071 102),(R Z5740 u96 96),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2840 127),Z6320,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4124,Z7107,(R u15 Z531 15)⟩,⟨(R u26 Z1290 26),Z5206,(R Z7761 u118 118),(R u26 Z1290 26)⟩,⟨Z2191,Z5852,Z2191,Z2191⟩,⟨(R u58 Z3086 58),Z6539,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4548 u96 96),Z7231,(R Z718 u70 70)⟩,⟨Z1495,(R (R Z5376 u36 36) u100 100),Z1495,Z1495⟩,⟨(R Z2373 u38 38),(R Z6039 u70 70),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3265 63),(R Z6663 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,Z6865,(R u1 Z89 1)⟩,⟨(R u24 Z976 24),Z4811,(R Z7392 u116 116),(R u24 Z976 24)⟩,⟨(R u102 Z1899 102),(R Z5607 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2577 113),Z6202,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3773,(R Z6994 u70 70),(R u79 Z346 79)⟩,⟨Z1129,Z5070,Z7674,Z1129⟩,⟨Z2113,(R (R Z5766 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u24 Z2878 24),Z6412,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4216 u36 36) u100 100),(R Z7125 u116 116),(R u76 Z602 76)⟩,⟨Z1341,Z5255,(R Z7825 u118 118),Z1341⟩,⟨Z2241,Z5872,Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R Z6564 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4588 u36 36) u100 100),Z7252,(R u79 Z746 79)⟩,⟨Z1514,Z5411,Z1514,Z1514⟩,⟨(R u102 Z2391 102),(R Z6067 u70 70),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R Z3316 u96 96),(R Z6695 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z141,Z3644,(R Z6897 u70 70),Z141⟩,⟨Z999,Z4848,(R Z7481 u118 118),Z999⟩,⟨Z1980,(R Z5659 u96 96),Z1980,Z1980⟩,⟨(R Z2668 u36 36),(R Z6227 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z404 u88 88),Z3830,(R (R Z7031 u70 70) u116 116),(R Z404 u88 88)⟩,⟨(R u24 Z1187 24),(R Z5140 u96 96),Z7700,(R u24 Z1187 24)⟩,⟨Z2140,(R (R Z5782 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u113 Z2956 113),Z6450,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z618,(R Z4328 u96 96),(R Z7167 u116 116),Z618⟩,⟨Z1393,Z5294,Z1393,Z1393⟩,⟨(R u76 Z2287 76),Z5972,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3197,Z6604,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z768 15),Z4684,Z7278,(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5450,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2475,(R (R Z6092 u70 70) u116 116),Z2475,Z2475⟩,⟨Z3372,Z6735,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,Z6744,(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4701,(R Z7284 u116 116),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5456 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2491,Z6103,Z2491,Z2491⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z3665,(R Z6904 u70 70),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4855 u96 96),Z7571,(R (R Z1019 u88 88) u116 116)⟩,⟨Z2002,(R (R Z5669 u36 36) u100 100),Z2002,Z2002⟩,⟨(R Z2673 u36 36),Z6244,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z421 1),Z3854,Z7041,(R u1 Z421 1)⟩,⟨(R u24 Z1192 24),(R (R Z5149 u36 36) u100 100),Z7708,(R u24 Z1192 24)⟩,⟨Z2145,(R (R Z5787 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u58 (R u26 Z2975 26) 58),Z6468,(R u58 (R u26 Z2975 26) 58),(R u58 (R u26 Z2975 26) 58)⟩⟩,⟨⟨(R u79 Z645 79),Z4356,Z7177,(R u79 Z645 79)⟩,⟨Z1399,Z5300,Z1399,Z1399⟩,⟨Z2312,Z5990,Z2312,Z2312⟩,⟨(R (R Z3225 u118 118) u122 122),Z6612,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3467,Z6775,(R u65 Z26 65)⟩,⟨(R Z912 u90 90),(R (R Z4758 u36 36) u100 100),Z7336,(R Z912 u90 90)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5488,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2524 49),Z6150,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3719,(R (R Z6930 u70 70) u118 118),(R u65 Z238 65)⟩,⟨Z1074,Z4884,Z7635,Z1074⟩,⟨Z2040,(R Z5725 u96 96),Z2040,Z2040⟩,⟨(R Z2774 u38 38),(R Z6286 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u76 Z486 76),Z3984,(R Z7065 u116 116),(R u76 Z486 76)⟩,⟨(R u26 Z1236 26),Z5183,Z7736,(R u26 Z1236 26)⟩,⟨Z2171,Z5841,Z2171,Z2171⟩,⟨(R u127 Z3056 127),Z6504,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z694,Z4512,Z7218,Z694⟩,⟨Z1469,Z5349,Z1469,Z1469⟩,⟨Z2352,(R Z6020 u116 116),Z2352,Z2352⟩,⟨(R u127 Z3254 127),(R Z6642 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3546,(R Z6836 u116 116),(R u1 Z43 1)⟩,⟨Z964,Z4784,(R Z7359 u116 116),Z964⟩,⟨(R Z1812 u100 100),Z5506,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2541,Z6182,Z2541,Z2541⟩⟩,⟨⟨(R u15 Z315 15),Z3758,(R Z6978 u70 70),(R u15 Z315 15)⟩,⟨(R u24 Z1092 24),Z4900,Z7661,(R u24 Z1092 24)⟩,⟨Z2087,(R Z5747 u96 96),Z2087,Z2087⟩,⟨(R u127 Z2850 127),Z6332,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4160,Z7113,(R u79 Z550 79)⟩,⟨(R u58 (R u26 Z1297 26) 58),Z5218,Z7778,(R u58 (R u26 Z1297 26) 58)⟩,⟨Z2204,Z5858,Z2204,Z2204⟩,⟨(R (R Z3118 u116 116) u122 122),Z6547,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4565 u36 36) u100 100),(R Z7236 u118 118),(R Z723 u70 70)⟩,⟨(R u26 Z1501 26),(R (R Z5381 u36 36) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u102 Z2379 102),(R Z6051 u70 70),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3270 63),Z6675,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R Z6875 u116 116),(R u1 Z104 1)⟩,⟨(R u24 Z981 24),Z4832,Z7427,(R u24 Z981 24)⟩,⟨(R u102 Z1951 102),Z5636,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2597 49),Z6211,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z366,Z3797,(R Z7011 u70 70),Z366⟩,⟨Z1168,Z5090,(R Z7682 u116 116),Z1168⟩,⟨Z2122,(R (R Z5771 u36 36) u100 100),Z2122,Z2122⟩,⟨(R (R Z2909 u88 88) u118 118),Z6420,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4276 u36 36) u100 100),(R Z7134 u116 116),(R u76 Z607 76)⟩,⟨Z1367,(R Z5265 u96 96),(R Z7837 u116 116),Z1367⟩,⟨Z2254,Z5918,Z2254,Z2254⟩,⟨(R u127 Z3162 127),Z6580,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4652,Z7261,(R u79 Z751 79)⟩,⟨Z1534,Z5431,Z1534,Z1534⟩,⟨Z2401,(R Z6075 u70 70),Z2401,Z2401⟩,⟨Z3321,(R Z6713 u70 70),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,Z6752,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4716,Z7295,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1659,(R Z5461 u96 96),Z1659,Z1659⟩,⟨Z2502,Z6112,Z2502,Z2502⟩⟩,⟨⟨(R u76 Z178 76),Z3680,(R Z6910 u70 70),(R u76 Z178 76)⟩,⟨Z1046,(R (R Z4860 u36 36) u100 100),(R Z7576 u118 118),Z1046⟩,⟨Z2009,Z5700,Z2009,Z2009⟩,⟨(R u49 Z2707 49),Z6252,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,Z7047,(R u65 Z440 65)⟩,⟨(R u24 Z1196 24),(R (R Z5153 u36 36) u100 100),Z7714,(R u24 Z1196 24)⟩,⟨(R u58 Z2150 58),Z5819,(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u58 (R u26 Z2981 26) 58),Z6480,(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4432 u36 36) u100 100),Z7181,(R u79 Z656 79)⟩,⟨(R u26 Z1407 26),Z5306,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2327,Z5996,Z2327,Z2327⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z6619 u116 116),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,Z6788,(R u65 Z30 65)⟩,⟨Z917,Z4766,(R Z7341 u118 118),Z917⟩,⟨(R u102 Z1756 102),Z5492,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2528 113),Z6155,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z258,Z3730,(R Z6941 u70 70),Z258⟩,⟨(R u24 Z1078 24),Z4888,(R Z7640 u116 116),(R u24 Z1078 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5730 u96 96),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),Z6304,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u76 Z500 76),Z4024,Z7095,(R u76 Z500 76)⟩,⟨Z1277,Z5192,(R Z7752 u118 118),Z1277⟩,⟨Z2180,Z5845,Z2180,Z2180⟩,⟨(R u127 Z3063 127),Z6515,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z703,(R Z4527 u96 96),Z7223,Z703⟩,⟨Z1479,(R (R (R Z5363 u36 36) u96 96) u100 100),Z1479,Z1479⟩,⟨Z2360,(R Z6030 u70 70),Z2360,Z2360⟩,⟨(R u127 Z3258 127),(R Z6647 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z6843,(R u65 Z64 65)⟩,⟨Z969,Z4797,Z7377,Z969⟩,⟨Z1817,(R (R (R Z5598 u36 36) u96 96) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2545 49),Z6192,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3762,(R Z6983 u70 70),(R u79 Z331 79)⟩,⟨Z1096,Z5061,(R Z7665 u118 118),Z1096⟩,⟨Z2102,(R Z5751 u96 96),Z2102,Z2102⟩,⟨Z2860,(R Z6340 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z557 79),Z4176,Z7118,(R u79 Z557 79)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R (R Z5237 u36 36) u100 100),(R Z7809 u116 116),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2217,Z5864,Z2217,Z2217⟩,⟨(R Z3122 u116 116),Z6555,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4573 u36 36) u100 100),Z7243,(R u15 Z731 15)⟩,⟨(R u26 Z1506 26),Z5402,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u102 Z2383 102),(R Z6056 u70 70),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3274 63),(R Z6680 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R Z6884 u70 70),(R u65 Z118 65)⟩,⟨Z985,Z4837,(R Z7431 u116 116),Z985⟩,⟨(R (R u102 Z1971 102) u118 118),Z5647,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u113 Z2633 113),Z6216,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z375,Z3811,(R (R Z7019 u70 70) u116 116),Z375⟩,⟨(R Z1179 u88 88),Z5100,Z7690,(R Z1179 u88 88)⟩,⟨Z2133,(R (R Z5775 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6434,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u76 Z611 76),Z4301,(R Z7155 u116 116),(R u76 Z611 76)⟩,⟨Z1376,(R (R Z5270 u36 36) u100 100),Z1376,Z1376⟩,⟨Z2271,(R Z5955 u70 70),Z2271,Z2271⟩,⟨Z3175,(R Z6590 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z755 79),Z4661,Z7267,(R u79 Z755 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5439,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6082 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,(R Z6720 u70 70),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R Z6761 u116 116),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4724,Z7302,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5466 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),Z6131,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3690,(R (R Z6915 u70 70) u118 118),(R Z190 u100 100)⟩,⟨Z1053,(R (R Z4864 u36 36) u100 100),(R Z7594 u116 116),Z1053⟩,⟨Z2024,(R (R (R Z5709 u36 36) u96 96) u100 100),Z2024,Z2024⟩,⟨(R u113 Z2738 113),Z6268,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R Z7051 u118 118),(R u65 Z449 65)⟩,⟨(R u24 Z1200 24),Z5166,(R Z7721 u118 118),(R u24 Z1200 24)⟩,⟨Z2154,Z5827,Z2154,Z2154⟩,⟨Z3018,(R Z6486 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z660 79),Z4452,(R Z7185 u116 116),(R u79 Z660 79)⟩,⟨Z1429,Z5312,Z1429,Z1429⟩,⟨Z2342,Z6002,Z2342,Z2342⟩,⟨(R u63 Z3245 63),(R Z6624 u118 118),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z6818,Z35⟩,⟨Z941,Z4772,Z7348,Z941⟩,⟨Z1782,Z5496,Z1782,Z1782⟩,⟨(R u113 Z2532 113),(R Z6160 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3739,(R (R Z6968 u70 70) u116 116),(R Z270 u38 38)⟩,⟨Z1083,Z4892,Z7646,Z1083⟩,⟨Z2064,(R Z5737 u96 96),Z2064,Z2064⟩,⟨(R u63 Z2826 63),Z6312,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4040,Z7102,(R u15 Z525 15)⟩,⟨(R Z1285 u90 90),(R Z5197 u96 96),(R Z7757 u118 118),(R Z1285 u90 90)⟩,⟨(R Z2187 u122 122),Z5849,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u58 Z3082 58),Z6535,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨Z710,(R Z4536 u96 96),Z7228,Z710⟩,⟨Z1490,(R Z5371 u96 96),Z1490,Z1490⟩,⟨(R Z2369 u38 38),(R Z6035 u70 70),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3262 127),Z6656,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,Z6851,(R u65 Z71 65)⟩,⟨Z973,Z4807,(R Z7381 u118 118),Z973⟩,⟨(R Z1893 u38 38),(R Z5604 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6198,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩⟩,⟨⟨(R u79 Z341 79),Z3767,(R Z6988 u70 70),(R u79 Z341 79)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5067,(R Z7670 u116 116),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2108,(R (R Z5763 u36 36) u100 100),Z2108,Z2108⟩,⟨Z2871,Z6404,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z599 76),Z4204,Z7122,(R u76 Z599 76)⟩,⟨(R u58 (R u26 Z1307 26) 58),(R Z5247 u96 96),(R Z7820 u116 116),(R u58 (R u26 Z1307 26) 58)⟩,⟨Z2237,Z5869,Z2237,Z2237⟩,⟨(R u63 Z3128 63),(R Z6560 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4581 u36 36) u100 100),Z7248,(R u79 Z743 79)⟩,⟨(R u26 Z1511 26),Z5408,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u102 Z2388 102),(R Z6063 u70 70),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3295 127),(R Z6690 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R Z6894 u70 70),(R u65 Z129 65)⟩,⟨(R u24 Z989 24),Z4845,Z7469,(R u24 Z989 24)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),(R Z5655 u96 96),(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨Z2652,(R Z6223 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R Z401 u70 70),Z3817,(R Z7027 u70 70),(R Z401 u70 70)⟩,⟨(R u24 Z1184 24),Z5135,Z7697,(R u24 Z1184 24)⟩,⟨Z2137,(R (R Z5779 u36 36) u100 100),Z2137,Z2137⟩,⟨(R u113 Z2952 113),(R Z6440 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z615 76),Z4324,(R Z7160 u116 116),(R u76 Z615 76)⟩,⟨Z1389,(R (R Z5275 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2280,Z5964,Z2280,Z2280⟩,⟨(R u58 Z3194 58),(R Z6595 u118 118),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u15 Z762 15),Z4676,Z7274,(R u15 Z762 15)⟩,⟨(R Z1551 u90 90),(R Z5443 u96 96),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6088 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3353,(R (R Z6729 u70 70) u118 118),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z6768,(R u65 Z22 65)⟩,⟨Z902,Z4753,(R Z7329 u116 116),Z902⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5471 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),Z6140,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3701,(R Z6923 u70 70),(R u1 Z213 1)⟩,⟨Z1064,Z4877,(R Z7616 u118 118),Z1064⟩,⟨Z2029,(R (R (R Z5713 u36 36) u96 96) u100 100),Z2029,Z2029⟩,⟨(R u113 Z2745 113),Z6279,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z459,Z3885,Z7058,Z459⟩,⟨(R u24 Z1205 24),Z5176,(R Z7727 u116 116),(R u24 Z1205 24)⟩,⟨Z2164,Z5834,Z2164,Z2164⟩,⟨(R u127 Z3045 127),Z6496,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z689,(R (R Z4476 u36 36) u100 100),Z7196,Z689⟩,⟨Z1447,(R (R Z5317 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2347,Z6015,Z2347,Z2347⟩,⟨(R u127 Z3250 127),Z6635,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R Z6826 u116 116),(R u1 Z39 1)⟩,⟨Z950,Z4779,Z7353,Z950⟩,⟨(R Z1788 u36 36),Z5502,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2536 113),Z6170,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z300,Z3746,(R Z6974 u70 70),Z300⟩,⟨(R u24 Z1088 24),Z4896,(R Z7650 u118 118),(R u24 Z1088 24)⟩,⟨(R u102 Z2072 102),(R Z5741 u96 96),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2841 127),Z6323,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4128,Z7108,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u58 (R u26 Z1292 26) 58),(R Z5211 u96 96),(R Z7763 u116 116),(R u58 (R u26 Z1292 26) 58)⟩,⟨Z2192,Z5853,Z2192,Z2192⟩,⟨(R u58 Z3087 58),Z6540,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4552 u96 96),Z7232,(R Z719 u70 70)⟩,⟨Z1496,(R (R Z5377 u36 36) u100 100),Z1496,Z1496⟩,⟨(R Z2374 u38 38),(R Z6040 u70 70),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3266 63),(R Z6664 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,(R Z6866 u116 116),(R u1 Z90 1)⟩,⟨(R u24 Z977 24),Z4812,(R (R Z7395 u116 116) u118 118),(R u24 Z977 24)⟩,⟨(R u102 Z1900 102),(R (R Z5610 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R Z2593 u116 116) u118 118) u122 122),Z6203,(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z349,Z3774,(R Z6996 u70 70),Z349⟩,⟨(R u24 Z1130 24),(R (R Z5078 u36 36) u100 100),(R Z7676 u118 118),(R u24 Z1130 24)⟩,⟨Z2115,(R (R Z5767 u36 36) u100 100),Z2115,Z2115⟩,⟨Z2880,Z6414,Z2880,Z2880⟩⟩,⟨⟨(R u76 Z603 76),Z4232,(R Z7126 u118 118),(R u76 Z603 76)⟩,⟨Z1343,(R (R (R Z5258 u36 36) u96 96) u100 100),(R Z7827 u116 116),Z1343⟩,⟨Z2242,Z5882,Z2242,Z2242⟩,⟨(R u127 Z3151 127),Z6570,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4624,(R Z7254 u116 116),(R u79 Z747 79)⟩,⟨Z1516,Z5412,Z1516,Z1516⟩,⟨(R u102 Z2392 102),(R Z6068 u70 70),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3317,(R Z6696 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3647,(R (R Z6898 u70 70) u116 116),(R Z162 u12 12)⟩,⟨Z1004,(R (R (R Z4849 u36 36) u96 96) u100 100),Z7567,Z1004⟩,⟨Z1981,(R Z5660 u96 96),Z1981,Z1981⟩,⟨Z2669,(R Z6228 u118 118),Z2669,Z2669⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3842,(R (R Z7032 u70 70) u118 118),(R (R Z405 u70 70) u88 88)⟩,⟨(R u24 Z1188 24),(R Z5143 u96 96),Z7701,(R u24 Z1188 24)⟩,⟨Z2141,(R (R Z5783 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u113 Z2958 113),Z6452,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4332 u36 36) u100 100),(R Z7168 u118 118),(R u15 Z619 15)⟩,⟨Z1394,Z5295,Z1394,Z1394⟩,⟨(R Z2289 u100 100),Z5978,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3201,Z6607,Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4685,Z7279,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5451,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2476,(R (R Z6094 u70 70) u118 118),Z2476,Z2476⟩,⟨Z3373,Z6736,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,(R Z6745 u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4704,(R Z7285 u118 118),(R u79 Z793 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5457 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2497,Z6104,Z2497,Z2497⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3666,(R Z6905 u70 70),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4856 u96 96),Z7572,(R (R Z1021 u88 88) u116 116)⟩,⟨Z2003,(R (R Z5670 u36 36) u100 100),Z2003,Z2003⟩,⟨Z2700,Z6246,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z424 1),Z3860,Z7042,(R u1 Z424 1)⟩,⟨(R u24 Z1193 24),(R (R Z5150 u36 36) u100 100),(R Z7709 u116 116),(R u24 Z1193 24)⟩,⟨(R u58 Z2146 58),(R (R Z5788 u36 36) u100 100),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u58 Z2977 58),Z6472,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u79 Z646 79),Z4360,Z7178,(R u79 Z646 79)⟩,⟨Z1401,Z5301,Z1401,Z1401⟩,⟨Z2313,Z5991,Z2313,Z2313⟩,⟨(R Z3226 u122 122),Z6615,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,(R Z6776 u116 116),(R u65 Z27 65)⟩,⟨Z913,Z4762,Z7338,Z913⟩,⟨(R Z1736 u36 36),Z5489,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2525 113),Z6151,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R Z6934 u70 70),(R u65 Z239 65)⟩,⟨Z1075,Z4885,Z7636,Z1075⟩,⟨Z2050,(R Z5726 u96 96),Z2050,Z2050⟩,⟨Z2775,(R Z6288 u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u76 Z489 76),Z3992,(R Z7066 u118 118),(R u76 Z489 76)⟩,⟨Z1248,Z5186,(R Z7739 u118 118),Z1248⟩,⟨Z2173,Z5842,Z2173,Z2173⟩,⟨(R u127 Z3057 127),Z6507,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z695,(R (R (R Z4516 u36 36) u96 96) u100 100),Z7220,Z695⟩,⟨Z1470,Z5350,Z1470,Z1470⟩,⟨Z2354,(R Z6022 u118 118),Z2354,Z2354⟩,⟨(R u127 Z3255 127),(R Z6643 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3547,(R Z6837 u118 118),(R u1 Z44 1)⟩,⟨Z965,(R Z4788 u96 96),(R Z7360 u118 118),Z965⟩,⟨(R Z1813 u100 100),Z5507,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2542 49),Z6184,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3759,(R (R Z6979 u70 70) u116 116),(R u15 Z318 15)⟩,⟨Z1093,Z4901,Z7662,Z1093⟩,⟨Z2089,(R Z5748 u96 96),Z2089,Z2089⟩,⟨(R u127 Z2852 127),Z6335,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4164,Z7114,(R u79 Z551 79)⟩,⟨(R u58 (R u26 Z1298 26) 58),Z5219,(R Z7788 u116 116),(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2210,Z5859,Z2210,Z2210⟩,⟨(R (R Z3119 u116 116) u122 122),Z6548,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4566 u36 36) u100 100),Z7238,(R u15 Z726 15)⟩,⟨Z1502,Z5399,Z1502,Z1502⟩,⟨Z2380,(R Z6052 u70 70),Z2380,Z2380⟩,⟨(R u63 Z3271 63),Z6676,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R Z6876 u118 118),(R u65 Z115 65)⟩,⟨(R u24 Z982 24),Z4834,Z7428,(R u24 Z982 24)⟩,⟨(R u102 Z1952 102),Z5637,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u49 Z2598 49),Z6212,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u24 Z367 24),Z3799,(R (R Z7013 u70 70) u116 116),(R u24 Z367 24)⟩,⟨Z1171,(R Z5091 u96 96),(R Z7683 u118 118),Z1171⟩,⟨Z2125,(R (R Z5772 u36 36) u100 100),Z2125,Z2125⟩,⟨(R (R Z2910 u88 88) u116 116),Z6422,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u76 Z608 76),Z4296,(R Z7135 u118 118),(R u76 Z608 76)⟩,⟨Z1369,(R Z5266 u96 96),(R (R Z7846 u116 116) u118 118),Z1369⟩,⟨(R Z2263 u36 36),Z5934,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3163 127),Z6584,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4656,(R Z7262 u116 116),(R u79 Z752 79)⟩,⟨Z1535,(R Z5432 u96 96),Z1535,Z1535⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6076 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3322,(R Z6714 u70 70),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,Z6757,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4718,Z7297,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5462 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2503,Z6120,Z2503,Z2503⟩⟩,⟨⟨Z179,Z3684,(R Z6911 u70 70),Z179⟩,⟨Z1048,(R (R Z4861 u36 36) u100 100),Z7581,Z1048⟩,⟨Z2013,Z5701,Z2013,Z2013⟩,⟨(R u49 Z2712 49),Z6256,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,Z7048,(R u65 Z441 65)⟩,⟨(R u24 Z1197 24),(R (R Z5154 u36 36) u100 100),(R Z7715 u116 116),(R u24 Z1197 24)⟩,⟨Z2151,Z5822,Z2151,Z2151⟩,⟨(R u58 (R u26 Z2983 26) 58),(R Z6482 u116 116),(R u58 (R u26 Z2983 26) 58),(R u58 (R u26 Z2983 26) 58)⟩⟩,⟨⟨(R u79 Z657 79),Z4440,Z7182,(R u79 Z657 79)⟩,⟨(R u26 Z1409 26),Z5308,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2328,Z5998,Z2328,Z2328⟩,⟨(R u63 Z3237 63),(R Z6620 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R Z6790 u116 116),(R u65 Z31 65)⟩,⟨Z936,Z4767,Z7343,Z936⟩,⟨(R u102 Z1757 102),Z5493,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2529 113),Z6156,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z261,Z3732,(R (R Z6943 u70 70) u116 116),Z261⟩,⟨(R u24 Z1079 24),Z4889,(R Z7641 u118 118),(R u24 Z1079 24)⟩,⟨(R u102 Z2058 102),(R Z5732 u96 96),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2779 u38 38),Z6308,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z503,Z4028,Z7096,Z503⟩,⟨Z1280,Z5193,Z7754,Z1280⟩,⟨(R Z2183 u122 122),Z5846,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3068,Z6519,Z3068,Z3068⟩⟩,⟨⟨Z704,(R Z4529 u96 96),(R Z7224 u116 116),Z704⟩,⟨Z1481,(R Z5366 u96 96),Z1481,Z1481⟩,⟨Z2361,(R Z6031 u70 70),Z2361,Z2361⟩,⟨(R u127 Z3259 127),(R Z6648 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z6844,(R u65 Z65 65)⟩,⟨Z970,(R Z4802 u96 96),Z7378,Z970⟩,⟨Z1871,(R Z5600 u96 96),Z1871,Z1871⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6194,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩⟩,⟨⟨(R u79 Z334 79),Z3763,(R Z6985 u70 70),(R u79 Z334 79)⟩,⟨Z1107,(R Z5062 u96 96),Z7667,Z1107⟩,⟨Z2104,(R Z5752 u96 96),Z2104,Z2104⟩,⟨Z2865,(R Z6342 u118 118),Z2865,Z2865⟩⟩,⟨⟨(R u76 Z593 76),Z4184,Z7119,(R u76 Z593 76)⟩,⟨(R u58 (R u26 Z1304 26) 58),Z5240,(R Z7810 u118 118),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2218,Z5865,Z2218,Z2218⟩,⟨(R (R Z3123 u116 116) u122 122),Z6556,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4574 u36 36) u100 100),Z7244,(R u15 Z735 15)⟩,⟨(R u26 Z1507 26),Z5403,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u102 Z2385 102),(R Z6059 u70 70),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3291 127),(R Z6682 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R Z6885 u70 70),(R u65 Z126 65)⟩,⟨Z986,(R Z4838 u96 96),(R Z7442 u118 118),Z986⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z5648,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u113 Z2634 113),Z6219,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z386,Z3813,(R (R Z7020 u70 70) u118 118),Z386⟩,⟨(R Z1180 u88 88),Z5101,Z7691,(R Z1180 u88 88)⟩,⟨Z2134,(R (R Z5776 u36 36) u100 100),Z2134,Z2134⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6435,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u76 Z612 76),Z4308,(R Z7156 u118 118),(R u76 Z612 76)⟩,⟨Z1381,(R (R Z5271 u36 36) u100 100),Z1381,Z1381⟩,⟨(R u76 Z2272 76),(R Z5956 u70 70),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3177,(R Z6591 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z757 79),Z4664,(R Z7269 u116 116),(R u79 Z757 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5440,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6083 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,(R Z6726 u70 70),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,Z6764,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4731,(R Z7304 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5467 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),Z6132,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z194,Z3691,(R Z6920 u70 70),Z194⟩,⟨Z1057,(R (R Z4865 u36 36) u100 100),(R Z7595 u118 118),Z1057⟩,⟨Z2025,(R (R (R Z5710 u36 36) u96 96) u100 100),Z2025,Z2025⟩,⟨(R u113 Z2739 113),Z6272,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3881,Z7053,(R u65 Z450 65)⟩,⟨(R u24 Z1201 24),Z5173,Z7723,(R u24 Z1201 24)⟩,⟨(R u58 Z2155 58),Z5828,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u63 Z3024 63),(R Z6488 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z669,Z4464,(R Z7186 u118 118),Z669⟩,⟨(R u76 Z1430 76),Z5314,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2343,Z6003,Z2343,Z2343⟩,⟨(R u63 Z3247 63),Z6631,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,Z6819,(R u1 Z36 1)⟩,⟨Z943,(R Z4773 u96 96),Z7349,Z943⟩,⟨Z1783,Z5497,Z1783,Z1783⟩,⟨(R u113 Z2533 113),(R Z6162 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3741,(R Z6971 u70 70),(R Z271 u38 38)⟩,⟨Z1085,Z4893,Z7647,Z1085⟩,⟨Z2066,(R Z5738 u96 96),Z2066,Z2066⟩,⟨(R u127 Z2834 127),Z6314,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4044,(R Z7104 u116 116),(R u15 Z529 15)⟩,⟨(R Z1286 u90 90),(R (R Z5198 u36 36) u100 100),Z7759,(R Z1286 u90 90)⟩,⟨(R Z2188 u122 122),Z5850,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u58 Z3083 58),Z6536,(R u58 Z3083 58),(R u58 Z3083 58)⟩⟩,⟨⟨Z713,(R Z4540 u96 96),Z7229,Z713⟩,⟨Z1492,(R (R Z5374 u36 36) u100 100),Z1492,Z1492⟩,⟨(R Z2370 u38 38),(R Z6036 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3263 127),Z6659,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3591,Z6858,(R Z87 u70 70)⟩,⟨Z974,Z4809,(R Z7389 u116 116),Z974⟩,⟨(R Z1894 u38 38),(R Z5605 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6199,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩⟩,⟨⟨(R u79 Z343 79),Z3769,(R (R Z6989 u70 70) u116 116),(R u79 Z343 79)⟩,⟨(R (R Z1127 u70 70) u118 118),Z5068,(R Z7671 u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2110,(R (R Z5764 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u24 Z2872 24),Z6408,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4212 u96 96),Z7123,(R u76 Z600 76)⟩,⟨(R u58 (R u26 Z1308 26) 58),(R (R Z5248 u36 36) u100 100),Z7823,(R u58 (R u26 Z1308 26) 58)⟩,⟨Z2238,Z5870,Z2238,Z2238⟩,⟨(R u63 Z3136 63),(R Z6562 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4582 u36 36) u100 100),Z7250,(R u79 Z744 79)⟩,⟨(R u26 Z1512 26),Z5409,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u102 Z2389 102),(R Z6064 u70 70),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3296 127),(R Z6691 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R Z6895 u70 70),(R u65 Z130 65)⟩,⟨Z990,Z4846,Z7470,Z990⟩,⟨Z1977,(R Z5656 u96 96),Z1977,Z1977⟩,⟨Z2654,(R Z6224 u116 116),Z2654,Z2654⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3823,(R (R Z7028 u70 70) u116 116),(R (R Z402 u70 70) u88 88)⟩,⟨(R u24 Z1185 24),Z5137,Z7698,(R u24 Z1185 24)⟩,⟨Z2138,(R (R Z5780 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u113 Z2953 113),(R Z6442 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4325 u96 96),Z7163,(R u76 Z616 76)⟩,⟨Z1390,(R (R Z5276 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u76 Z2281 76),Z5966,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u58 Z3195 58),(R Z6596 u118 118),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u15 Z766 15),Z4680,(R Z7275 u116 116),(R u15 Z766 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5447,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2454,(R (R Z6090 u70 70) u116 116),Z2454,Z2454⟩,⟨Z3357,Z6731,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,Z6769,(R u65 Z23 65)⟩,⟨Z903,Z4755,Z7332,Z903⟩,⟨Z1712,(R (R Z5472 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2519 49),Z6143,(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3703,(R Z6925 u70 70),(R u65 Z232 65)⟩,⟨Z1070,Z4879,Z7623,Z1070⟩,⟨Z2030,(R (R (R Z5714 u36 36) u96 96) u100 100),Z2030,Z2030⟩,⟨(R Z2750 u118 118),Z6280,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u26 Z465 26),Z3886,Z7059,(R u26 Z465 26)⟩,⟨(R u24 Z1207 24),Z5177,(R Z7728 u118 118),(R u24 Z1207 24)⟩,⟨Z2166,Z5835,Z2166,Z2166⟩,⟨(R u127 Z3049 127),Z6497,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z690,Z4492,(R Z7200 u118 118),Z690⟩,⟨Z1452,Z5320,Z1452,Z1452⟩,⟨Z2348,Z6016,Z2348,Z2348⟩,⟨(R u127 Z3251 127),Z6636,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,Z6829,(R u1 Z40 1)⟩,⟨Z951,Z4781,Z7355,Z951⟩,⟨(R Z1789 u36 36),Z5503,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2537 113),Z6172,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3747,(R Z6975 u70 70),(R u15 Z308 15)⟩,⟨(R u24 Z1089 24),Z4897,Z7652,(R u24 Z1089 24)⟩,⟨(R Z2081 u100 100),(R Z5744 u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2846 127),Z6324,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4132,Z7110,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1293 26),(R (R Z5212 u36 36) u100 100),(R Z7764 u118 118),(R u26 Z1293 26)⟩,⟨Z2193,Z5855,Z2193,Z2193⟩,⟨Z3088,Z6543,Z3088,Z3088⟩⟩,⟨⟨Z720,(R (R Z4560 u36 36) u100 100),Z7233,Z720⟩,⟨Z1497,(R (R Z5378 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2375,(R Z6042 u70 70),Z2375,Z2375⟩,⟨(R u63 Z3267 63),(R Z6667 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R Z6867 u118 118),(R u1 Z91 1)⟩,⟨Z978,(R Z4827 u96 96),Z7423,Z978⟩,⟨(R u102 Z1906 102),(R (R Z5614 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2594,Z6204,Z2594,Z2594⟩⟩,⟨⟨Z353,Z3793,(R (R Z6999 u70 70) u118 118),Z353⟩,⟨(R u24 Z1132 24),Z5083,Z7678,(R u24 Z1132 24)⟩,⟨Z2116,(R (R Z5768 u36 36) u100 100),Z2116,Z2116⟩,⟨(R (R Z2906 u116 116) u118 118),Z6416,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z604 76),Z4244,Z7131,(R u76 Z604 76)⟩,⟨Z1362,(R Z5261 u96 96),(R Z7828 u118 118),Z1362⟩,⟨Z2243,Z5886,Z2243,Z2243⟩,⟨(R u127 Z3152 127),Z6571,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4628,(R Z7255 u118 118),(R u79 Z748 79)⟩,⟨(R u26 Z1517 26),Z5414,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2393,(R Z6070 u70 70),Z2393,Z2393⟩,⟨Z3318,(R (R Z6702 u116 116) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3649,(R (R Z6899 u70 70) u118 118),(R (R Z163 u12 12) u36 36)⟩,⟨Z1010,(R Z4852 u96 96),Z7568,Z1010⟩,⟨Z1983,(R Z5661 u96 96),Z1983,Z1983⟩,⟨(R Z2670 u36 36),Z6234,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z406,Z3845,(R (R (R Z7034 u70 70) u116 116) u118 118),Z406⟩,⟨(R u24 Z1189 24),(R Z5145 u96 96),(R Z7702 u116 116),(R u24 Z1189 24)⟩,⟨(R u58 Z2142 58),(R (R Z5784 u36 36) u100 100),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R Z2961 u122 122),Z6456,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z621 15),Z4348,(R (R Z7170 u116 116) u118 118),(R u15 Z621 15)⟩,⟨(R u26 Z1395 26),Z5296,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2295,Z5980,Z2295,Z2295⟩,⟨Z3213,Z6608,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z786 79),Z4688,(R Z7280 u116 116),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5452,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2477,(R (R Z6095 u70 70) u118 118),Z2477,Z2477⟩,⟨Z3375,Z6737,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,Z6748,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4708,(R Z7287 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u24 Z1617 24),(R Z5458 u96 96),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2498,Z6106,Z2498,Z2498⟩⟩,⟨⟨(R u76 Z172 76),Z3668,(R Z6906 u70 70),(R u76 Z172 76)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z4857 u96 96),Z7573,(R (R Z1022 u88 88) u116 116)⟩,⟨Z2004,(R (R Z5671 u36 36) u100 100),Z2004,Z2004⟩,⟨(R u49 Z2701 49),Z6248,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7044,(R u65 Z434 65)⟩,⟨(R u24 Z1194 24),(R (R Z5151 u36 36) u100 100),Z7712,(R u24 Z1194 24)⟩,⟨Z2147,Z5817,Z2147,Z2147⟩,⟨(R u58 (R u26 Z2978 26) 58),Z6474,(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨(R u79 Z647 79),Z4364,Z7179,(R u79 Z647 79)⟩,⟨Z1403,Z5303,Z1403,Z1403⟩,⟨Z2318,Z5992,Z2318,Z2318⟩,⟨(R Z3227 u118 118),Z6616,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,(R Z6777 u118 118),(R u65 Z28 65)⟩,⟨(R Z914 u90 90),Z4764,Z7339,(R Z914 u90 90)⟩,⟨(R Z1737 u38 38),Z5490,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2526 113),Z6152,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3726,(R Z6935 u70 70),(R Z244 u70 70)⟩,⟨Z1076,Z4886,Z7638,Z1076⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5727 u96 96),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2776 u38 38),Z6298,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u76 Z496 76),Z4004,Z7071,(R u76 Z496 76)⟩,⟨Z1273,Z5189,(R Z7746 u118 118),Z1273⟩,⟨Z2175,Z5843,Z2175,Z2175⟩,⟨(R u127 Z3061 127),Z6512,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z696,(R Z4524 u96 96),Z7221,Z696⟩,⟨Z1471,(R (R Z5353 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2355,(R Z6023 u118 118),Z2355,Z2355⟩,⟨(R u127 Z3256 127),(R Z6644 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3551,Z6841,(R u1 Z45 1)⟩,⟨Z966,(R (R Z4789 u36 36) u100 100),(R Z7367 u116 116),Z966⟩,⟨(R Z1814 u100 100),Z5508,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6186,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩⟩,⟨⟨(R u15 Z320 15),Z3760,(R (R Z6980 u70 70) u118 118),(R u15 Z320 15)⟩,⟨Z1094,Z4903,Z7663,Z1094⟩,⟨Z2095,(R Z5749 u96 96),Z2095,Z2095⟩,⟨Z2855,Z6336,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z555 79),Z4168,(R Z7115 u116 116),(R u79 Z555 79)⟩,⟨(R u58 (R u26 Z1301 26) 58),Z5220,(R Z7789 u118 118),(R u58 (R u26 Z1301 26) 58)⟩,⟨Z2212,Z5860,Z2212,Z2212⟩,⟨(R Z3120 u122 122),Z6551,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4568 u36 36) u100 100),Z7239,(R u15 Z727 15)⟩,⟨Z1503,Z5400,Z1503,Z1503⟩,⟨Z2381,(R Z6054 u70 70),Z2381,Z2381⟩,⟨(R u63 Z3272 63),(R Z6678 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R Z6878 u116 116),(R u65 Z116 65)⟩,⟨(R u24 Z983 24),Z4835,Z7429,(R u24 Z983 24)⟩,⟨(R u102 Z1955 102),Z5640,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2610 49),Z6214,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3800,(R Z7017 u70 70),(R u24 Z369 24)⟩,⟨(R Z1176 u88 88),Z5098,(R (R Z7685 u116 116) u118 118),(R Z1176 u88 88)⟩,⟨Z2130,(R (R Z5773 u36 36) u100 100),Z2130,Z2130⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6423,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z609 76),Z4298,(R Z7142 u116 116),(R u76 Z609 76)⟩,⟨Z1370,(R Z5267 u96 96),Z1370,Z1370⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5942 u116 116),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3164 127),Z6587,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4658,Z7265,(R u79 Z753 79)⟩,⟨Z1536,Z5436,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6079 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,(R Z6715 u70 70),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,Z6759,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4720,Z7298,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5463 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2504,Z6124,Z2504,Z2504⟩⟩,⟨⟨(R u76 Z181 76),Z3686,(R Z6912 u70 70),(R u76 Z181 76)⟩,⟨Z1051,(R (R Z4862 u36 36) u100 100),Z7583,Z1051⟩,⟨Z2015,Z5702,Z2015,Z2015⟩,⟨(R u49 Z2717 49),Z6260,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,Z7049,(R u65 Z446 65)⟩,⟨(R u24 Z1198 24),(R (R Z5155 u36 36) u100 100),(R Z7716 u118 118),(R u24 Z1198 24)⟩,⟨(R u58 Z2152 58),Z5824,(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u58 (R u26 Z2984 26) 58),(R Z6483 u116 116),(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨(R u79 Z658 79),Z4444,Z7183,(R u79 Z658 79)⟩,⟨Z1412,Z5309,Z1412,Z1412⟩,⟨Z2330,Z5999,Z2330,Z2330⟩,⟨(R u63 Z3238 63),(R Z6622 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,Z6814,(R u65 Z32 65)⟩,⟨Z939,Z4768,Z7344,Z939⟩,⟨(R Z1762 u100 100),Z5494,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2530 113),(R Z6158 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z268,Z3733,(R (R Z6944 u70 70) u118 118),Z268⟩,⟨(R u24 Z1080 24),Z4890,Z7643,(R u24 Z1080 24)⟩,⟨(R u102 Z2059 102),(R Z5735 u96 96),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2806,Z6310,Z2806,Z2806⟩⟩,⟨⟨(R Z510 u90 90),Z4032,Z7098,(R Z510 u90 90)⟩,⟨(R Z1282 u90 90),Z5195,Z7755,(R Z1282 u90 90)⟩,⟨(R Z2185 u122 122),Z5847,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3071,(R Z6524 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z707,(R Z4531 u96 96),(R Z7225 u118 118),Z707⟩,⟨Z1482,(R Z5368 u96 96),Z1482,Z1482⟩,⟨Z2364,(R Z6032 u70 70),Z2364,Z2364⟩,⟨(R u127 Z3260 127),Z6654,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,(R Z6845 u116 116),(R u65 Z69 65)⟩,⟨(R u24 Z971 24),(R (R Z4803 u36 36) u100 100),Z7379,(R u24 Z971 24)⟩,⟨Z1885,(R Z5601 u96 96),Z1885,Z1885⟩,⟨(R u49 Z2547 49),Z6195,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3764,(R Z6986 u70 70),(R u79 Z335 79)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5063 u36 36) u100 100),Z7668,(R (R Z1124 u88 88) u118 118)⟩,⟨Z2105,(R (R Z5761 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u24 Z2866 24),(R Z6344 u118 118),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u76 Z594 76),Z4188,Z7120,(R u76 Z594 76)⟩,⟨(R u26 Z1305 26),Z5243,Z7818,(R u26 Z1305 26)⟩,⟨Z2229,Z5867,Z2229,Z2229⟩,⟨Z3124,(R Z6558 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4576 u36 36) u100 100),(R Z7245 u116 116),(R u15 Z741 15)⟩,⟨Z1508,Z5404,Z1508,Z1508⟩,⟨Z2386,(R Z6060 u70 70),Z2386,Z2386⟩,⟨(R u127 Z3292 127),(R Z6683 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R Z6889 u70 70),(R u65 Z127 65)⟩,⟨(R u24 Z987 24),(R (R Z4839 u36 36) u100 100),Z7448,(R u24 Z987 24)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z5650,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u113 Z2635 113),Z6220,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z397,Z3814,(R Z7023 u70 70),Z397⟩,⟨Z1181,(R Z5116 u96 96),Z7692,Z1181⟩,⟨Z2135,(R (R Z5777 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u49 Z2926 49),Z6436,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u76 Z613 76),Z4312,Z7158,(R u76 Z613 76)⟩,⟨Z1382,(R (R Z5273 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u76 Z2275 76),Z5960,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u58 Z3183 58),(R Z6592 u116 116),(R u58 Z3183 58),(R u58 Z3183 58)⟩⟩,⟨⟨(R u15 Z760 15),Z4665,Z7272,(R u15 Z760 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5441,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6084 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,(R Z6727 u70 70),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z6766,(R u65 Z20 65)⟩,⟨Z864,Z4732,(R Z7305 u118 118),Z864⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5469 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),Z6136,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3697,(R Z6921 u70 70),(R u1 Z200 1)⟩,⟨Z1058,(R (R Z4866 u36 36) u100 100),Z7601,Z1058⟩,⟨Z2027,(R (R (R Z5711 u36 36) u96 96) u100 100),Z2027,Z2027⟩,⟨(R u113 Z2743 113),Z6276,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3882,Z7056,(R u65 Z452 65)⟩,⟨(R u24 Z1202 24),Z5174,(R Z7724 u116 116),(R u24 Z1202 24)⟩,⟨(R u58 Z2156 58),Z5831,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u63 Z3025 63),Z6494,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z671,(R Z4469 u96 96),Z7191,Z671⟩,⟨(R u76 Z1440 76),Z5315,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2344,Z6004,Z2344,Z2344⟩,⟨(R u127 Z3248 127),Z6632,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,Z6822,(R u1 Z37 1)⟩,⟨Z948,(R (R Z4774 u36 36) u100 100),(R Z7350 u116 116),Z948⟩,⟨(R Z1786 u36 36),Z5498,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2534 113),(R Z6163 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3742,(R Z6972 u70 70),(R Z272 u38 38)⟩,⟨Z1086,Z4894,Z7648,Z1086⟩,⟨(R u102 Z2070 102),(R Z5739 u96 96),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2837 127),Z6319,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4048,(R Z7105 u118 118),(R u15 Z530 15)⟩,⟨Z1287,Z5205,(R Z7760 u116 116),Z1287⟩,⟨Z2189,Z5851,Z2189,Z2189⟩,⟨(R u58 Z3085 58),Z6538,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨Z716,(R Z4544 u96 96),Z7230,Z716⟩,⟨Z1494,(R (R Z5375 u36 36) u100 100),Z1494,Z1494⟩,⟨(R Z2372 u38 38),(R Z6038 u70 70),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3264,Z6660,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3593,Z6864,Z88⟩,⟨(R u24 Z975 24),Z4810,(R Z7390 u118 118),(R u24 Z975 24)⟩,⟨(R Z1896 u38 38),(R Z5606 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2551 49),Z6200,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3771,(R (R Z6990 u70 70) u118 118),(R u79 Z344 79)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z5069,Z7673,(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2112,(R (R Z5765 u36 36) u100 100),Z2112,Z2112⟩,⟨(R u24 Z2875 24),Z6410,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4214 u36 36) u100 100),Z7124,(R u76 Z601 76)⟩,⟨(R u26 Z1309 26),Z5254,(R Z7824 u116 116),(R u26 Z1309 26)⟩,⟨Z2240,Z5871,Z2240,Z2240⟩,⟨(R u63 Z3139 63),(R Z6563 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4584 u36 36) u100 100),Z7251,(R u79 Z745 79)⟩,⟨(R u26 Z1513 26),Z5410,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2390,(R Z6066 u70 70),Z2390,Z2390⟩,⟨(R u127 Z3298 127),(R Z6692 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z139,Z3642,(R Z6896 u70 70),Z139⟩,⟨Z998,Z4847,(R Z7471 u116 116),Z998⟩,⟨Z1978,(R Z5657 u96 96),Z1978,Z1978⟩,⟨Z2665,(R Z6226 u118 118),Z2665,Z2665⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3829,(R (R Z7029 u70 70) u118 118),(R (R Z403 u70 70) u88 88)⟩,⟨(R u24 Z1186 24),(R (R (R Z5138 u36 36) u96 96) u100 100),Z7699,(R u24 Z1186 24)⟩,⟨(R u58 Z2139 58),(R (R Z5781 u36 36) u100 100),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u113 Z2955 113),(R Z6444 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4327 u96 96),(R Z7164 u116 116),(R u76 Z617 76)⟩,⟨Z1392,Z5292,Z1392,Z1392⟩,⟨(R u76 Z2284 76),Z5968,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u58 Z3196 58),Z6603,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u15 Z767 15),Z4681,(R Z7276 u118 118),(R u15 Z767 15)⟩,⟨Z1553,Z5448,Z1553,Z1553⟩,⟨Z2465,(R (R Z6091 u70 70) u116 116),Z2465,Z2465⟩,⟨Z3359,Z6732,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z6772,(R u65 Z24 65)⟩,⟨Z906,Z4756,Z7333,Z906⟩,⟨(R (R Z1733 u36 36) u38 38),Z5484,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2521 49),Z6144,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3704,(R Z6927 u70 70),(R u65 Z233 65)⟩,⟨Z1071,Z4881,(R Z7627 u116 116),Z1071⟩,⟨Z2038,(R (R (R Z5715 u36 36) u96 96) u100 100),Z2038,Z2038⟩,⟨Z2755,(R Z6282 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z3934 u36 36) u100 100),Z7062,(R u26 Z478 26)⟩,⟨(R u24 Z1208 24),Z5178,(R (R Z7730 u116 116) u118 118),(R u24 Z1208 24)⟩,⟨Z2167,Z5838,Z2167,Z2167⟩,⟨(R u127 Z3050 127),Z6500,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z691,Z4504,Z7215,Z691⟩,⟨Z1466,Z5324,Z1466,Z1466⟩,⟨Z2349,(R Z6018 u116 116),Z2349,Z2349⟩,⟨(R u127 Z3252 127),Z6639,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3525,Z6832,(R u1 Z41 1)⟩,⟨Z960,Z4782,Z7356,Z960⟩,⟨Z1791,Z5504,Z1791,Z1791⟩,⟨(R u113 Z2538 113),Z6174,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3749,(R Z6976 u70 70),(R u15 Z309 15)⟩,⟨(R u24 Z1090 24),Z4898,Z7655,(R u24 Z1090 24)⟩,⟨Z2083,(R Z5745 u96 96),Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z6328,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4144,Z7111,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u58 (R u26 Z1295 26) 58),Z5215,(R (R Z7766 u116 116) u118 118),(R u58 (R u26 Z1295 26) 58)⟩,⟨Z2198,Z5856,Z2198,Z2198⟩,⟨Z3091,Z6544,Z3091,Z3091⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4562 u36 36) u100 100),Z7234,(R Z721 u70 70)⟩,⟨Z1499,(R (R Z5379 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u102 Z2376 102),(R Z6044 u70 70),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3268 63),(R Z6668 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,Z6869,(R u1 Z92 1)⟩,⟨Z979,(R (R Z4828 u36 36) u100 100),Z7425,Z979⟩,⟨Z1911,(R (R Z5615 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u49 Z2595 49),Z6207,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3794,(R Z7004 u70 70),(R u24 Z356 24)⟩,⟨Z1155,Z5084,(R Z7679 u116 116),Z1155⟩,⟨Z2119,(R (R Z5769 u36 36) u100 100),Z2119,Z2119⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6418,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z605 76),Z4268,Z7132,(R u76 Z605 76)⟩,⟨Z1363,(R Z5262 u96 96),(R (R Z7830 u116 116) u118 118),Z1363⟩,⟨Z2245,Z5890,Z2245,Z2245⟩,⟨(R u127 Z3153 127),Z6572,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4636,Z7257,(R u79 Z749 79)⟩,⟨(R u26 Z1518 26),Z5416,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u102 Z2394 102),(R Z6071 u70 70),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3319,(R (R Z6703 u116 116) u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3661,(R Z6901 u70 70),(R Z164 u36 36)⟩,⟨(R Z1017 u88 88),(R Z4853 u96 96),Z7569,(R Z1017 u88 88)⟩,⟨Z1990,(R (R Z5665 u36 36) u100 100),Z1990,Z1990⟩,⟨(R Z2671 u36 36),Z6236,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z414 1),Z3847,Z7037,(R u1 Z414 1)⟩,⟨(R u24 Z1190 24),(R Z5146 u96 96),Z7706,(R u24 Z1190 24)⟩,⟨Z2143,(R (R Z5785 u36 36) u100 100),Z2143,Z2143⟩,⟨(R u58 Z2966 58),Z6460,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R u15 Z622 15),Z4353,Z7175,(R u15 Z622 15)⟩,⟨(R u26 Z1396 26),Z5297,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2300,Z5982,Z2300,Z2300⟩,⟨Z3219,Z6610,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z788 79),Z4692,(R Z7281 u118 118),(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5453,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2478,(R (R Z6096 u70 70) u118 118),Z2478,Z2478⟩,⟨Z3376,Z6738,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34798 ok34798)
