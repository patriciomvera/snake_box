import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156242235408) (lf 57349) (lf 57349)) (node (lf 121506840682637) (lf 1116992771199516712) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504384708614) (lf 1004406083345154104) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1974511) (lf 81370840432660) (lf 1974511) (lf 1974511))) (node (node (lf 110510650499205) (lf 123157517459510) (lf 110510650499205) (lf 110510650499205)) (node (lf 88859811120685952352403462) (lf 9150666020136072118318) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 131405532684431) (lf 122609640210514) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056315) (lf 909835987386449990) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 1080973871396290576) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864371) (lf 1080987070233444438) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139091) (lf 828737104132898824) (lf 138003542139091) (lf 138003542139091)) (node (lf 3424537) (lf 1098976173398556722) (lf 3424537) (lf 3424537))) (node (node (lf 12282159239) (lf 1008926173499703320) (lf 12282159239) (lf 12282159239)) (node (lf 16711622839) (lf 1004413777510744084) (lf 16711622839) (lf 16711622839)) (node (lf 7852597349) (lf 7453331359479384997900) (lf 7852597349) (lf 7852597349)) (lf 3408215))) (node (node (node (lf 1204363) (lf 810737553593761820) (lf 1204363) (lf 1204363)) (node (lf 778263) (lf 1117004865827602472) (lf 778263) (lf 778263)) (node (lf 13490503816) (lf 122608163618876) (lf 13490503816) (lf 13490503816)) (node (lf 16309182643) (lf 828755800930844714) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403029131) (lf 963882483530252364) (lf 10403029131) (lf 10403029131)) (node (lf 129204361715851) (lf 1080987067951743028) (lf 129204361715851) (lf 129204361715851)) (node (lf 63228026216531) (lf 6936606350433440595976) (lf 63228026216531) (lf 63228026216531)) (node (lf 14020088513050675216444) (lf 1098993768806121554) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1543675923) (lf 702645113075236888) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 1004393985495842824) (lf 134702322573477) (lf 134702322573477)) (node (lf 1567320846287716428) (lf 1098953083654438920) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3457325) (lf 101162049732664) (lf 3457325) (lf 3457325))) (node (node (lf 101715094462613) (lf 810733698323677212) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001260109979) (lf 108862657781830) (lf 138001260109979) (lf 138001260109979)) (node (lf 1108016365720617126) (lf 990868890010124300) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309923))) (node (node (node (lf 11074117765) (lf 13423370280) (lf 11074117765) (lf 11074117765)) (node (lf 2214797329) (lf 927840484519739436) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 120952655151172) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147507) (lf 97867541381170) (lf 8121147507) (lf 8121147507))) (node (node (lf 24740957888517) (lf 123159933640794) (lf 24740957888517) (lf 24740957888517)) (node (lf 11745452199) (lf 1008918479199895610) (lf 11745452199) (lf 11745452199)) (node (lf 16376365266) (lf 9002677715489687502856) (lf 16376365266) (lf 16376365266)) (node (lf 1153058960071049438) (lf 91266444984358) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 10182728842672787832836) (lf 1008901984243531800) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9002857885867424645268) (lf 1004384090159480844) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778319) (lf 828752500785348620) (lf 778319) (lf 778319)) (node (lf 3391803) (lf 9002956967253887303740) (lf 3391803) (lf 3391803))) (node (node (lf 3959644171) (lf 1080973872201596956) (lf 3959644171) (lf 3959644171)) (node (lf 68723570810909) (lf 1004400584578973734) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040943787) (lf 9002758786880050085908) (lf 16040943787) (lf 16040943787)) (lf 3277173))) (node (node (node (lf 11208417415) (lf 963877534318641198) (lf 11208417415) (lf 11208417415)) (node (lf 1368227) (lf 123159127375916) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 122609103208522) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528440295481) (lf 103365099421756) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 918820095354028164) (lf 109960826781712) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 92487031301390908245950482) (lf 136354475868280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951430) (lf 6567806576947399835656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3350935) (lf 909820590197129258) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626117) (lf 8855274908481676066840) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107986675685179542) (lf 990868890211549196) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1925349) (lf 747674510937079820) (lf 1925349) (lf 1925349)) (node (lf 3227975) (lf 134148204068944) (lf 3227975) (lf 3227975))) (node (node (lf 33537319477261) (lf 15032746024) (lf 33537319477261) (lf 33537319477261)) (node (lf 140750106329248) (lf 1004418177033715754) (lf 140750106329248) (lf 140750106329248)) (node (lf 7449731119) (lf 9002839851673342902292) (lf 7449731119) (lf 7449731119)) (lf 3359103)))) (node (node (node (node (lf 155655) (lf 109964250251288) (lf 155655) (lf 155655)) (node (lf 121508719730829) (lf 123157785034792) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023060679) (lf 122607895183416) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852679219) (lf 765703207124287526) (lf 7852679219) (lf 7852679219))) (node (node (lf 7379382255801213173892) (lf 107214598537270) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035923583015338118) (lf 1008906384169156660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998018190) (lf 14966128728) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255135803) (lf 1098987171736354886) (lf 8255135803) (lf 8255135803))) (node (node (lf 44531361898505) (lf 1008919575892967440) (lf 44531361898505) (lf 44531361898505)) (node (lf 33538930286613) (lf 123159933059162) (lf 33538930286613) (lf 33538930286613)) (node (lf 120410684874907) (lf 846751502642413576) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359007) (lf 846777890921480248) (lf 3359007) (lf 3359007))) (node (node (lf 1253401) (lf 123155503874072) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 122605479329812) (lf 16711622809) (lf 16711622809)) (node (lf 1876133) (lf 846753702739410956) (lf 1876133) (lf 1876133)) (lf 3211609))) (node (node (node (lf 7158066364012550996100) (lf 837759151358033948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1319063) (lf 1117010363385823272) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 1004423675799896124) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727597867109) (lf 909820594223661098) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624270987) (lf 1117004870861127756) (lf 13624270987) (lf 13624270987)) (node (lf 1053944578863022218) (lf 123158725574710) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512451469747699730) (lf 8117197971152999383048) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1007679) (lf 1098999266364260444) (lf 1007679) (lf 1007679))) (node (node (lf 10134659219) (lf 109961363652632) (lf 10134659219) (lf 10134659219)) (node (lf 134702859493557) (lf 74773166587912) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709890977949) (lf 6272559594774731063308) (lf 123709890977949) (lf 123709890977949)) (node (lf 3408175) (lf 1098979471933505592) (lf 3408175) (lf 3408175))) (node (node (lf 101715094446217) (lf 9150368772665060474908) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126003273486450842) (lf 11006632016) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 13282196226605860044900) (lf 1098955282677825548) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260777))) (node (node (node (lf 1006706695) (lf 15033983016) (lf 1006706695) (lf 1006706695)) (node (lf 15100813469) (lf 109963377033260) (lf 15100813469) (lf 15100813469)) (node (lf 8043708269824413548682) (lf 134148203995204) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130803) (lf 97867541577778) (lf 16712130803) (lf 16712130803))) (node (node (lf 81000834017453136196747268) (lf 15033720956) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040452263) (lf 9150566947541339553850) (lf 16040452263) (lf 16040452263)) (node (lf 16376365204) (lf 828752500516913160) (lf 16376365204) (lf 16376365204)) (node (lf 17249018097) (lf 91266445148198) (lf 17249018097) (lf 17249018097))) (node (node (lf 10182836931263069331460) (lf 6862999526919656341528) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 93696104730989123407757334) (lf 1004400582834143244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 909817294078165004) (lf 1827023) (lf 1827023)) (node (lf 3522875) (lf 1098981670956892220) (lf 3522875) (lf 3522875))) (node (node (lf 12550643867) (lf 1008919576698273820) (lf 12550643867) (lf 12550643867)) (node (lf 12685107357) (lf 1004411579695415334) (lf 12685107357) (lf 12685107357)) (node (lf 16175161549) (lf 765693305882492948) (lf 16175161549) (lf 16175161549)) (lf 3424633))) (node (node (node (lf 13745036271623) (lf 837768497676632116) (lf 13745036271623) (lf 13745036271623)) (node (lf 125356406513826) (lf 1117024657037197356) (lf 125356406513826) (lf 125356406513826)) (node (lf 121509793849485) (lf 122609103339594) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528305946681) (lf 945859286847340604) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3154255887) (lf 109960826814480) (lf 3154255887) (lf 3154255887)) (node (lf 133602945179827) (lf 1008923977966075980) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 7453250292487068925960) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 1098971775352242218) (lf 3293449) (lf 3293449))) (node (node (lf 6641530511650192507012) (lf 963880281621315608) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 1098955282677751820) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925351) (lf 6789203536828359393292) (lf 1925351) (lf 1925351)) (node (lf 3195211) (lf 1098999263142936668) (lf 3195211) (lf 3195211))) (node (node (lf 51131384569869) (lf 109962840096808) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 1004403883919212594) (lf 680003) (lf 680003)) (node (lf 16175194287) (lf 846758099175309332) (lf 16175194287) (lf 16175194287)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 963877532842246168) (lf 1138821) (lf 1138821)) (node (lf 8117414157133615939724) (lf 119860189937704) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489772093634) (lf 122607895380024) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577896691) (lf 91270471516198) (lf 16577896691) (lf 16577896691))) (node (node (lf 900803498022609028) (lf 1116999922454822970) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 57727112241161) (lf 123158725558324) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434513) (lf 134148204068959) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846250171) (lf 111061681111114) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956877) (lf 1117015862554853392) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 1117024657305698416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675162) (lf 909801896486141960) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162407) (lf 101160439021624) (lf 3162407) (lf 3162407))) (node (node (lf 18143619751945) (lf 783712100156768284) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550665770) (lf 122606687911974) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047274535) (lf 990868890010025996) (lf 7047274535) (lf 7047274535)) (lf 3440987))) (node (node (node (lf 4630585349) (lf 123156242333724) (lf 4630585349) (lf 4630585349)) (node (lf 1269903) (lf 15033401384) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 122608834625604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13724936101522781798452) (lf 990885387516477482) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7453250302387237781643) (lf 123159128334414) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1351112876580225036) (lf 1008919578443104310) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 14430134419) (lf 6124985639985762959368) (lf 14430134419) (lf 14430134419)) (node (lf 2105591) (lf 6936804525309719674918) (lf 2105591) (lf 2105591))) (node (node (lf 12013723795) (lf 83571205537816) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 74773166686216) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305037) (lf 666609715228344332) (lf 15101305037) (lf 15101305037)) (node (lf 3162419) (lf 945859281344299068) (lf 3162419) (lf 3162419))) (node (node (lf 828750302635278484) (lf 1008905283046899740) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064504365) (lf 11006632024) (lf 33539064504365) (lf 33539064504365)) (node (lf 13282196226605860028456) (lf 846766899831734292) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3375473))) (node (node (node (lf 2617368583) (lf 98966985670700) (lf 2617368583) (lf 2617368583)) (node (lf 1319057) (lf 1116994970222805036) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 1004418178912763974) (lf 1679437) (lf 1679437)) (node (lf 16577880279) (lf 891813892295540792) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720901) (lf 1008889889078575120) (lf 86321394720901) (lf 86321394720901)) (node (lf 1974447) (lf 1116994970491748410) (lf 1974447) (lf 1974447)) (node (lf 48934106587159) (lf 90169080938504) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105585) (lf 7453313361573549899818) (lf 2105585) (lf 2105585))) (node (node (lf 99516339626131) (lf 8855247886883911794712) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 122604942295052) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214564941984) (lf 990882087370981388) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178821) (lf 111057654333508) (lf 3178821) (lf 3178821))) (node (node (lf 12550627467) (lf 1117015863360159772) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 1004423674323501094) (lf 516155) (lf 516155)) (node (lf 131957100675276) (lf 6789203541226405904404) (lf 131957100675276) (lf 131957100675276)) (lf 3219847))) (node (node (node (lf 9740061023700435124228) (lf 963877534721294388) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1368103) (lf 9150422825756193669166) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 14965997648) (lf 1695823) (lf 1695823)) (node (lf 136905775554745) (lf 1098981674178215996) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301985295) (lf 1008905282241593360) (lf 5301985295) (lf 5301985295)) (node (lf 6863008549520194945170) (lf 9150666036628746534988) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1549304248486510616) (lf 6936777487219280986120) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3326221) (lf 828760193877082162) (lf 3326221) (lf 3326221))) (node (node (lf 5838659591) (lf 109961364340760) (lf 5838659591) (lf 5838659591)) (node (lf 66524279136281) (lf 1004393986301149204) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990891) (lf 828739301813977100) (lf 1990891) (lf 1990891)) (lf 3211601)) (node (node (lf 103914386186389) (lf 109963242799144) (lf 103914386186389) (lf 103914386186389)) (node (lf 1459221259950268482) (lf 909824987639660594) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16040911023) (lf 9002857866071852417044) (lf 16040911023) (lf 16040911023)) (lf 878300893047848976)))) (node (node (node (node (lf 1138823) (lf 1116999920173121560) (lf 1138823) (lf 1138823)) (node (lf 778273) (lf 13422788648) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 1004411581171810364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880275) (lf 990883188493221926) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885804043) (lf 15034024099) (lf 2885804043) (lf 2885804043)) (node (lf 32438747504683) (lf 918833288352202804) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716465226540220432) (lf 6124949611188743929864) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 14020102025499227619420) (lf 11006705744) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10805715085) (lf 900805697581842456) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995749) (lf 1004379691844468744) (lf 103915996995749) (lf 103915996995749)) (node (lf 68725718605901) (lf 990866690986868744) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162411) (lf 909828285167910968) (lf 3162411) (lf 3162411))) (node (node (lf 31338296188937) (lf 123155771621404) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916399648923) (lf 122607895871544) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911015) (lf 7748542315054057996300) (lf 16040911015) (lf 16040911015)) (lf 3277149))) (node (node (node (lf 9463472261) (lf 10939105320) (lf 9463472261) (lf 9463472261)) (node (lf 1826959) (lf 109962840096812) (lf 1826959) (lf 1826959)) (node (lf 129206509478091) (lf 14965932100) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712114357) (lf 846774597486870578) (lf 16712114357) (lf 16712114357))) (node (node (lf 24740152582149) (lf 1080981571400237142) (lf 24740152582149) (lf 24740152582149)) (node (lf 11142112669538808283150) (lf 1116992771468492854) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16443482323) (lf 666607517010395144) (lf 16443482323) (lf 16443482323)) (node (lf 2056431) (lf 846767994779959334) (lf 2056431) (lf 2056431))) (node (node (lf 14161436819) (lf 123155503218712) (lf 14161436819) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 1004423672310235144) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008927827197264028) (lf 9002677717688710758412) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3359031) (lf 103359999246396) (lf 3359031) (lf 3359031))) (node (node (lf 1269787) (lf 900822190524940316) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 11006705759) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056427) (lf 90169886441492) (lf 2056427) (lf 2056427)) (lf 3506545))) (node (node (node (lf 11208302727) (lf 136352529055788) (lf 11208302727) (lf 11208302727)) (node (lf 319523) (lf 131954818023468) (lf 319523) (lf 319523)) (node (lf 51132458688581) (lf 1099000917913403462) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577650871) (lf 101166076330040) (lf 16577650871) (lf 16577650871))) (node (node (lf 702640716170477700) (lf 900805697044971536) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439284441139) (lf 123159128375374) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038389123694614) (lf 1098968478159634440) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3219847) (lf 7453331375972059414570) (lf 3219847) (lf 3219847))) (node (node (lf 10537345173) (lf 8855256894083166552088) (lf 10537345173) (lf 10537345173)) (node (lf 135801968418983) (lf 122604942393356) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 6789149493632830849036) (lf 942183) (lf 942183)) (node (lf 3293509) (lf 990902974870585418) (lf 3293509) (lf 3293509))) (node (node (lf 1286173) (lf 98959536521256) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 1004406082405629994) (lf 1548449) (lf 1548449)) (node (lf 7584211023) (lf 7748434233061047418900) (lf 7584211023) (lf 7584211023)) (lf 3441021))) (node (node (node (lf 84122371432583) (lf 107214464319540) (lf 84122371432583) (lf 84122371432583)) (node (lf 30239321546759) (lf 9150503890549486485550) (lf 30239321546759) (lf 30239321546759)) (node (lf 43435743043599) (lf 134148203995216) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153058410315284664) (lf 115459727441988) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892722831) (lf 918844284810657808) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 1117015866715603022) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 50033349713947) (lf 801715507442368520) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195157) (lf 891810587452407858) (lf 3195157) (lf 3195157))) (node (node (lf 12282175639) (lf 1008919576429838360) (lf 12282175639) (lf 12282175639)) (node (lf 66524279021593) (lf 1004406080929234964) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990819) (lf 8117396131735627300876) (lf 1990819) (lf 1990819)) (lf 3162451)) (node (node (lf 88521223348365) (lf 98964368425000) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940561512599404548) (lf 122607492595762) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129856913489) (lf 9002902902068126203924) (lf 62129856913489) (lf 62129856913489)) (lf 109960826740752))))) (node (node (node (node (node (lf 155653) (lf 123158389719056) (lf 155653) (lf 155653)) (node (lf 103914386137229) (lf 109963645501480) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393167559) (lf 122607895085112) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105585) (lf 1098959680724140052) (lf 2105585) (lf 2105585))) (node (node (lf 110511187370117) (lf 123158390030390) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005875364007) (lf 1080959576402952238) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998051014) (lf 1099000918718709842) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389615707) (lf 108862657658950) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892968591) (lf 1117002668415320080) (lf 13892968591) (lf 13892968591)) (node (lf 33538661834773) (lf 1117015867252473942) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733373595) (lf 846751501300236296) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375389) (lf 9002956961756329164850) (lf 3375389) (lf 3375389))) (node (node (lf 14429642887) (lf 9150566928849641881624) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297241) (lf 81370236452884) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047258181) (lf 846753701128798220) (lf 7047258181) (lf 7047258181)) (lf 3424599))) (node (node (node (lf 1335435) (lf 878300893853155356) (lf 1335435) (lf 1335435)) (node (lf 516111) (lf 112158508154920) (lf 516111) (lf 516111)) (node (lf 13490503816) (lf 1004418178241675324) (lf 13490503816) (lf 13490503816)) (node (lf 9224480056519836713138) (lf 846770199440359466) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 981896882039767116) (lf 11476770955) (lf 11476770955)) (node (lf 837765199679471754) (lf 1117015864970772532) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618214931) (lf 630578719186059272) (lf 50033618214931) (lf 50033618214931)) (node (lf 1056879) (lf 11006705752) (lf 1056879) (lf 1056879))) (node (node (lf 3422724115) (lf 83565836828696) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 1004400582565707784) (lf 134702322573461) (lf 134702322573461)) (node (lf 1567303803656044572) (lf 1098953083654569992) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3506477) (lf 1098979471933440056) (lf 3506477) (lf 3506477))) (node (node (lf 101715094462601) (lf 109961632120860) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260044443) (lf 122608835395654) (lf 138001260044443) (lf 138001260044443)) (node (lf 62129454243881) (lf 76972793921548) (lf 62129454243881) (lf 62129454243881)) (lf 3342691))) (node (node (node (lf 11074183301) (lf 117658683621416) (lf 11074183301) (lf 11074183301)) (node (lf 10805813401) (lf 981883680853491756) (lf 10805813401) (lf 10805813401)) (node (lf 120410416439435) (lf 122610311200836) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121147479) (lf 945853789289201714) (lf 8121147479) (lf 8121147479))) (node (node (lf 42334217805837) (lf 131956429316208) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452175) (lf 1008919578711539770) (lf 11745452175) (lf 11745452175)) (node (lf 14765670548) (lf 747687707224096776) (lf 14765670548) (lf 14765670548)) (node (lf 8658067577) (lf 1098969576328691750) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182836931263069331474) (lf 8855220865286147522584) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1499191) (lf 90169349496844) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 846766899294863372) (lf 1843423) (lf 1843423)) (node (lf 3440955) (lf 103361073053756) (lf 3440955) (lf 3440955))) (node (node (lf 6107389979) (lf 1117002669220626460) (lf 6107389979) (lf 6107389979)) (node (lf 68723570745373) (lf 1004403883113906214) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846250187) (lf 6789167512429386874900) (lf 16846250187) (lf 16846250187)) (lf 3309941))) (node (node (node (lf 13355901063) (lf 123156980588590) (lf 13355901063) (lf 13355901063)) (node (lf 1400995) (lf 123159664312364) (lf 1400995) (lf 1400995)) (node (lf 51132727140365) (lf 990902975072010314) (lf 51132727140365) (lf 51132727140365)) (node (lf 70926621122649) (lf 891816091318796348) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 918820095555379332) (lf 918813493921382416) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 92487031319405306755432466) (lf 15034024060) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999917328870719638) (lf 6789167505832317108232) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178761) (lf 9002920928561263624234) (lf 3178761) (lf 3178761))) (node (node (lf 10537312389) (lf 9150422813661565763608) (lf 10537312389) (lf 10537312389)) (node (lf 1107986125593821334) (lf 1004423672578670604) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990885) (lf 6567806579146423091212) (lf 1990885) (lf 1990885)) (node (lf 3260743) (lf 120953259130968) (lf 3260743) (lf 3260743))) (node (node (lf 33537050976269) (lf 136347495268392) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 1004423674591936554) (lf 565315) (lf 565315)) (node (lf 16175194347) (lf 846758098370002964) (lf 16175194347) (lf 16175194347)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 918823944382414872) (lf 155659) (lf 155659)) (node (lf 6936696433977169445004) (lf 1116994970222805032) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118210990497927) (lf 1004418177973239864) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986896947) (lf 801732004143317030) (lf 7986896947) (lf 7986896947))) (node (node (lf 900799099506311300) (lf 123157785894970) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981061849222) (lf 900822192135553076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 134155384815704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315739) (lf 111061680914506) (lf 16846315739) (lf 16846315739))) (node (node (lf 44531361882121) (lf 1008923973939544080) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524332597) (lf 1117024664016584816) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407790235) (lf 8117414143935113560072) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408159) (lf 846777891995222072) (lf 3408159) (lf 3408159))) (node (node (lf 13745439023113) (lf 9150666008041444212760) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116994424628740248) (lf 1004423673115541524) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16443547813) (lf 9002857861673805905932) (lf 16443547813) (lf 16443547813)) (lf 3227993))) (node (node (node (lf 1089541) (lf 109964250284060) (lf 1089541) (lf 1089541)) (node (lf 1319055) (lf 1117012562409111592) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 122608163815484) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727597867061) (lf 93469494870058) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476885643) (lf 112163273277516) (lf 11476885643) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 1080973873946427446) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668770955282) (lf 630578721601978376) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 909407) (lf 134151425392744) (lf 909407) (lf 909407))) (node (node (lf 10403094675) (lf 918817891967893528) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 122604673859592) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853197) (lf 6567707499954620760076) (lf 14832853197) (lf 14832853197)) (node (lf 3457327) (lf 990893080071340088) (lf 3457327) (lf 3457327))) (node (node (lf 101715631349897) (lf 6862999529118679597084) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126003273486385306) (lf 14966620240) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 13282160193960349040680) (lf 747687708029403156) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309929))) (node (node (node (lf 1543577607) (lf 131952334995496) (lf 1543577607) (lf 1543577607)) (node (lf 10805780625) (lf 123157516566572) (lf 10805780625) (lf 10805780625)) (node (lf 8634004080183119200394) (lf 134155384815684) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712130791) (lf 1098976176620077106) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720907) (lf 15033983100) (lf 86321394720907) (lf 86321394720907)) (node (lf 16040452239) (lf 1117015865373425722) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 846766899026427912) (lf 1761367) (lf 1761367)) (node (lf 17249018081) (lf 1098969576328986662) (lf 17249018081) (lf 17249018081))) (node (node (lf 86321931657363) (lf 900818891721572376) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957927) (lf 1004403881369075724) (lf 101717107957927) (lf 101717107957927)) (node (lf 140752589668572) (lf 90169349373964) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309885) (lf 111056043720772) (lf 3309885) (lf 3309885))) (node (node (lf 14698127515) (lf 1008923974744850460) (lf 14698127515) (lf 14698127515)) (node (lf 103916399665309) (lf 1004413778718703654) (lf 103916399665309) (lf 103916399665309)) (node (lf 16175112397) (lf 765693306419363860) (lf 16175112397) (lf 16175112397)) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 109964250480692) (lf 22541666230281) (lf 22541666230281)) (node (lf 125355399856260) (lf 900818893197967406) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758980237) (lf 1099000918181838922) (lf 13758980237) (lf 13758980237)) (node (lf 66527500640313) (lf 103365099585596) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5301739535) (lf 123154966347792) (lf 5301739535) (lf 5301739535)) (node (lf 102816485367955) (lf 1008926176989364300) (lf 102816485367955) (lf 102816485367955)) (node (lf 66526426882073) (lf 765686708812726280) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 6936804531906789441586) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 123158725328920) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 1099000914021089292) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990887) (lf 6936777489418304241676) (lf 1990887) (lf 1990887)) (lf 3244363)) (node (node (lf 85837127663781805736280084) (lf 123156979630120) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 1004406082942500914) (lf 1630403) (lf 1630403)) (node (lf 16040943823) (lf 7748479269057321205780) (lf 16040943823) (lf 16040943823)) (lf 100066497421366)))) (node (node (node (node (lf 1204357) (lf 123155503144984) (lf 1204357) (lf 1204357)) (node (lf 8117414155484147122316) (lf 15034023976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7896134315035445444742) (lf 1099000916973879352) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846332147) (lf 909818395200405542) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 112163609403468) (lf 1138699) (lf 1138699)) (node (lf 57728185999369) (lf 1080973873812209716) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843418129) (lf 134155384815720) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846119099) (lf 115459727442000) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956873) (lf 123154967003152) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740197) (lf 122605479125012) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029609626) (lf 74772159954952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 101160975892536) (lf 3309863) (lf 3309863))) (node (node (lf 31337759285257) (lf 837755296490520604) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 93469494992938) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449927719) (lf 76972793823244) (lf 7449927719) (lf 7449927719)) (lf 3490139))) (node (node (node (lf 1409392645) (lf 123158389817372) (lf 1409392645) (lf 1409392645)) (node (lf 1826971) (lf 1117024657037197352) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 111057050353732) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712114419) (lf 93469495066666) (lf 16712114419) (lf 16712114419))) (node (node (lf 1155085) (lf 981902379597906006) (lf 1155085) (lf 1155085)) (node (lf 164930771066892) (lf 1008923976489680950) (lf 164930771066892) (lf 164930771066892)) (node (lf 16309248211) (lf 6272559592575707807752) (lf 16309248211) (lf 16309248211)) (node (lf 2105583) (lf 7453313359374526644262) (lf 2105583) (lf 2105583))) (node (node (lf 14161207443) (lf 810731499300421656) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460773) (lf 1004418174752014344) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101304989) (lf 666609716033650700) (lf 15101304989) (lf 15101304989)) (node (lf 3227955) (lf 7453376421863937851452) (lf 3227955) (lf 3227955))) (node (node (lf 828746454143238280) (lf 810733703155580956) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064504349) (lf 14966620248) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925227) (lf 90169886146580) (lf 1925227) (lf 1925227)) (lf 3441009))) (node (node (node (lf 4765048839) (lf 117660831105068) (lf 4765048839) (lf 4765048839)) (node (lf 15100813457) (lf 112163608428588) (lf 15100813457) (lf 15100813457)) (node (lf 44535388921925) (lf 122608834773062) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577880247) (lf 909828290805055544) (lf 16577880247) (lf 16577880247))) (node (node (lf 112709673787525) (lf 9150269686876188377104) (lf 112709673787525) (lf 112709673787525)) (node (lf 1974417) (lf 927853686846767180) (lf 1974417) (lf 1974417)) (node (lf 48934106488855) (lf 90169081004040) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105569) (lf 828755795293700138) (lf 2105569) (lf 2105569))) (node (node (lf 10537312403) (lf 810731504132325400) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 1004411577950584844) (lf 135802102669479) (lf 135802102669479)) (node (lf 140752589668512) (lf 90169349570572) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195205) (lf 120952453726276) (lf 3195205) (lf 3195205))) (node (node (lf 14698111115) (lf 123155772309532) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 122606687420454) (lf 516151) (lf 516151)) (node (lf 16108044492) (lf 6936777493816350752788) (lf 16108044492) (lf 16108044492)) (lf 3375485))) (node (node (node (lf 9740061028098481635332) (lf 981891933230809140) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 30239724216359) (lf 123158725509166) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523139655) (lf 122610311200848) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303956283577) (lf 108862657577028) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956875) (lf 900819990696345616) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 8043744299713359953998) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 189124053770264) (lf 801715505026449416) (lf 189124053770264) (lf 189124053770264)) (node (lf 3490065) (lf 828760194950823986) (lf 3490065) (lf 3490065))) (node (node (lf 5838921751) (lf 1008918476918194200) (lf 5838921751) (lf 5838921751)) (node (lf 31339638497305) (lf 1004396185324437524) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925315) (lf 7453313345080875483148) (lf 1925315) (lf 1925315)) (lf 3244369)) (node (node (lf 121506572230805) (lf 918833285130780712) (lf 121506572230805) (lf 121506572230805)) (node (lf 1459208065340948484) (lf 1004413779524010034) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040714415) (lf 909808493555908628) (lf 16040714415) (lf 16040714415)) (lf 819744752043212816)))) (node (node (node (node (lf 1204359) (lf 107212585271320) (lf 1204359) (lf 1204359)) (node (lf 221207) (lf 963882476215304232) (lf 221207) (lf 221207)) (node (lf 1646790) (lf 909830485197799484) (lf 1646790) (lf 1646790)) (node (lf 16577880243) (lf 91270471811110) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033517067) (lf 15034024131) (lf 5033517067) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 1008919578308886580) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1513271052884099088) (lf 6272523563778688778248) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 14020102025499227619388) (lf 134151425392720) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10805715081) (lf 1008892088638734360) (lf 10805715081) (lf 10805715081)) (node (lf 103915996995733) (lf 1004384089891045384) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133398229021) (lf 74773770665992) (lf 51133398229021) (lf 51133398229021)) (node (lf 3244331) (lf 909828286778523704) (lf 3244331) (lf 3244331))) (node (node (lf 48932092846089) (lf 1080949679992406044) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001394393267) (lf 122608164307004) (lf 138001394393267) (lf 138001394393267)) (node (lf 16577781959) (lf 8117477196528920117260) (lf 16577781959) (lf 16577781959)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 98966985670696) (lf 10000343173) (lf 10000343173)) (node (lf 999887088542466190) (lf 123156979630124) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 113813212455051) (lf 122609640030276) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443547829) (lf 97867541282866) (lf 16443547829) (lf 16443547829))) (node (node (lf 24740957921293) (lf 1117010368419266646) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594852390) (lf 123158725607482) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14832787605) (lf 666607517547266056) (lf 14832787605) (lf 14832787605)) (node (lf 2056415) (lf 8117414160427787976742) (lf 2056415) (lf 2056415))) (node (node (lf 7748434236364146507923) (lf 1116976278525018136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 122604674154504) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826911) (lf 747687707492532236) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 990895278289190972) (lf 3424567) (lf 3424567))) (node (node (lf 3959660571) (lf 9150422815860589019164) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 14966620264) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925323) (lf 1098968478964940820) (lf 1925323) (lf 1925323)) (lf 3539313))) (node (node (node (lf 13355786375) (lf 878300895061114926) (lf 13355786375) (lf 13355786375)) (node (lf 352291) (lf 136352864600108) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 122609103142986) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150697582724241866934) (lf 990893084097871928) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7526974222789667537028) (lf 1008892088101863440) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 30240126951443) (lf 123159665246294) (lf 30240126951443) (lf 30240126951443)) (node (lf 135804116164807) (lf 6936723444023752441864) (lf 135804116164807) (lf 135804116164807)) (node (lf 3285391) (lf 909820588183814186) (lf 3285391) (lf 3285391))) (node (node (lf 99516071190661) (lf 9150404799263056248856) (lf 99516071190661) (lf 99516071190661)) (node (lf 828762948696850582) (lf 1004418175020449804) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 942187) (lf 6936723446222775697420) (lf 942187) (lf 942187)) (node (lf 3342661) (lf 111057654382666) (lf 3342661) (lf 3342661))) (node (node (lf 15944730714125) (lf 100059182366760) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105533) (lf 93464864260138) (lf 2105533) (lf 2105533)) (node (lf 7584210991) (lf 9002812830075578630164) (lf 7584210991) (lf 7584210991)) (lf 3473789))) (node (node (node (lf 110510650499207) (lf 837769597188259894) (lf 110510650499207) (lf 110510650499207)) (node (lf 88859811120685952419553314) (lf 1008919577906233390) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405532717255) (lf 134155384815696) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905708437688) (lf 11006574660) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11745222795) (lf 927851484065415184) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 123159127752782) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 9002812823478508863496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277077) (lf 945853783786160178) (lf 3277077) (lf 3277077))) (node (node (lf 14429659287) (lf 8855364980474223640600) (lf 14429659287) (lf 14429659287)) (node (lf 12416639157) (lf 122605479165972) (lf 12416639157) (lf 12416639157)) (node (lf 1597603) (lf 828739304229896204) (lf 1597603) (lf 1597603)) (lf 3195219)) (node (node (lf 103914654638229) (lf 109963377033256) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630279) (lf 1004423675128807474) (lf 1630279) (lf 1630279)) (node (lf 70926084153425) (lf 9002920916466635718676) (lf 70926084153425) (lf 70926084153425)) (lf 109964250185744))))) (node (node (node (node (node (lf 286725) (lf 878287699444989976) (lf 286725) (lf 286725)) (node (lf 121506572181645) (lf 918836583665713192) (lf 121506572181645) (lf 121506572181645)) (node (lf 127007486189767) (lf 1004411580903374904) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990771) (lf 81370840498196) (lf 1990771) (lf 1990771))) (node (node (lf 110511187435657) (lf 1080971125167358006) (lf 110511187435657) (lf 110511187435657)) (node (lf 819750800901554310) (lf 900819993112264756) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 999912930287337614) (lf 120952655151192) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389615675) (lf 945864784405479494) (lf 8389615675) (lf 8389615675))) (node (node (lf 7600842263877932630150) (lf 109960827469840) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299827) (lf 123159664623702) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139035) (lf 7453331357280361742344) (lf 138003542139035) (lf 138003542139035)) (node (lf 3490077) (lf 97863514914866) (lf 3490077) (lf 3490077))) (node (node (lf 14429905047) (lf 1080987066072694808) (lf 14429905047) (lf 14429905047)) (node (lf 12416622745) (lf 122605479264276) (lf 12416622745) (lf 12416622745)) (node (lf 7852564549) (lf 7748479264659274694668) (lf 7852564549) (lf 7852564549)) (lf 3490135))) (node (node (node (lf 1597579) (lf 819744752848519196) (lf 1597579) (lf 1597579)) (node (lf 86441664369572614215221262) (lf 123159127375912) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1646728) (lf 122608163684412) (lf 1646728) (lf 1646728)) (node (lf 2007157) (lf 93469494771754) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 123158994116684) (lf 13624254603) (lf 13624254603)) (node (lf 1053944579064422562) (lf 123157382922292) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12470512453668972421186) (lf 630578719991365640) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1056863) (lf 134151425392728) (lf 1056863) (lf 1056863))) (node (node (lf 5570207763) (lf 810731499300388888) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447589) (lf 1004403881100640264) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101305051) (lf 738671712144621580) (lf 15101305051) (lf 15101305051)) (node (lf 3522861) (lf 990893079266000952) (lf 3522861) (lf 3522861))) (node (node (lf 88520954912905) (lf 123155771654172) (lf 88520954912905) (lf 88520954912905)) (node (lf 846779546229620890) (lf 111061681037386) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66527500754985) (lf 1098955282677628940) (lf 66527500754985) (lf 66527500754985)) (lf 3178857))) (node (node (node (lf 738671712145571973) (lf 117660831105064) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10805813393) (lf 123157382332460) (lf 10805813393) (lf 10805813393)) (node (lf 129206509461643) (lf 6980100164) (lf 129206509461643) (lf 129206509461643)) (node (lf 8121147447) (lf 97867541446706) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000833945388945089052676) (lf 136354475212867) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 9150512904345811009594) (lf 16040452267) (lf 16040452267)) (node (lf 16376283284) (lf 765702105733611528) (lf 16376283284) (lf 16376283284)) (node (lf 8658067569) (lf 909818389563260966) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182836929063844724740) (lf 9150368770466037219352) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 122606553497612) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 90169349275660) (lf 1827035) (lf 1827035)) (node (lf 3473723) (lf 1098981670956761148) (lf 3473723) (lf 3473723))) (node (node (lf 10537361555) (lf 109961632776220) (lf 10537361555) (lf 10537361555)) (node (lf 11658617006051033448476) (lf 1004406082137194534) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 16846250155) (lf 6936741465019331723284) (lf 16846250155) (lf 16846250155)) (lf 3252619))) (node (node (node (lf 13356032135) (lf 123158389964846) (lf 13356032135) (lf 13356032135)) (node (lf 1466531) (lf 131956428636204) (lf 1466531) (lf 1466531)) (node (lf 51132458639373) (lf 1004423676739420234) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528306077785) (lf 909830489828311100) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1171471) (lf 123154966315024) (lf 1171471) (lf 1171471)) (node (lf 102816619602099) (lf 1117024662405972080) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553951382) (lf 6936741458422261956616) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211529) (lf 93465468338218) (lf 3211529) (lf 3211529))) (node (node (lf 12147990677) (lf 918844285347528728) (lf 12147990677) (lf 12147990677)) (node (lf 1515577) (lf 76972794044428) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 6789167508031340363788) (lf 1876163) (lf 1876163)) (node (lf 3293511) (lf 1098999263142838360) (lf 3293511) (lf 3293511))) (node (node (lf 51129237020685) (lf 8321859624) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 122606955855914) (lf 581699) (lf 581699)) (node (lf 16175194343) (lf 7305757411287486660628) (lf 16175194343) (lf 16175194343)) (lf 3408255)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918841536568459288) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8117288054694580748428) (lf 112163608428584) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023109831) (lf 122607895248952) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255332403) (lf 828753601907589158) (lf 8255332403) (lf 8255332403))) (node (node (lf 900803497552822404) (lf 123158390063162) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31338833174537) (lf 7527109350565335220276) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434573) (lf 122610311299164) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315707) (lf 945866983428735050) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035172900632860393480) (lf 9150566924451595370512) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 131956428734576) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675210) (lf 846751503716155400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490079) (lf 9002857885863061717048) (lf 3490079) (lf 3490079))) (node (node (lf 31337759301653) (lf 1116976278794076184) (lf 31337759301653) (lf 31337759301653)) (node (lf 1531963) (lf 122605479460884) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 909804095509397516) (lf 1892455) (lf 1892455)) (lf 3277145))) (node (node (node (lf 872488965) (lf 918841536836894748) (lf 872488965) (lf 872488965)) (node (lf 1826977) (lf 131956428636200) (lf 1826977) (lf 1826977)) (node (lf 50033081278475) (lf 1099000917242314812) (lf 50033081278475) (lf 50033081278475)) (node (lf 13724936103172250681444) (lf 945849391242690602) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624369291) (lf 963883583041880142) (lf 13624369291) (lf 13624369291)) (node (lf 33538124898317) (lf 1117002670965456950) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698602707) (lf 9002641686692668473352) (lf 14698602707) (lf 14698602707)) (node (lf 115457138689183988937637950) (lf 6789167522324991524902) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013707411) (lf 123155503185944) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 1004411577682149384) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832853149) (lf 6789068428839538032652) (lf 14832853149) (lf 14832853149)) (node (lf 3506479) (lf 9003002001051137835064) (lf 3506479) (lf 3506479))) (node (node (lf 6789122479188201341064) (lf 900818891990007836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126002723126591642) (lf 115459727548498) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13282196222757368004648) (lf 801730903557947412) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3342697))) (node (node (node (lf 2617319431) (lf 136350381572136) (lf 2617319431) (lf 2617319431)) (node (lf 1319065) (lf 1116992771199516716) (lf 1319065) (lf 1319065)) (node (lf 8634058123378647646346) (lf 1004413780866187334) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712130775) (lf 846777896021753912) (lf 16712130775) (lf 16712130775))) (node (node (lf 112709673787531) (lf 136352529088632) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071952929991475342) (lf 123157785575482) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106587207) (lf 90169080840200) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105593) (lf 7453286339975785627690) (lf 2105593) (lf 2105593))) (node (node (lf 99516071190675) (lf 7527082313574408159256) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 1004406080392364044) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709958095008) (lf 945846091097194508) (lf 123709958095008) (lf 123709958095008)) (node (lf 3350935) (lf 111056580591684) (lf 3350935) (lf 3350935))) (node (node (lf 12550627475) (lf 1008926173768138780) (lf 12550627475) (lf 12550627475)) (node (lf 12685058205) (lf 1004418176765280294) (lf 12685058205) (lf 12685058205)) (node (lf 131957100675276) (lf 765693307493105684) (lf 131957100675276) (lf 131957100675276)) (lf 3539321))) (node (node (node (lf 79790579942186610048679940) (lf 918841538447507508) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1026919682161262724) (lf 900819992709611566) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14832738445) (lf 122609640030288) (lf 14832738445) (lf 14832738445)) (node (lf 113643749955258445950943288) (lf 990895283121127484) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301723147) (lf 7527055287578597376016) (lf 5301723147) (lf 5301723147)) (node (lf 133603213615283) (lf 1117015866581385292) (lf 133603213615283) (lf 133603213615283)) (node (lf 189124053770326) (lf 765686709349597192) (lf 189124053770326) (lf 189124053770326)) (node (lf 3522827) (lf 828760192534904882) (lf 3522827) (lf 3522827))) (node (node (lf 3691192343) (lf 1080973871933161496) (lf 3691192343) (lf 3691192343)) (node (lf 31339772715033) (lf 90169886367764) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892547) (lf 801717704855011340) (lf 1892547) (lf 1892547)) (lf 3260747)) (node (node (lf 85837127663781805736280076) (lf 1116988373152940072) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 122607492431922) (lf 1663171) (lf 1663171)) (node (lf 16040943791) (lf 846758099712180244) (lf 16040943791) (lf 16040943791)) (lf 89619861667856)))) (node (node (node (node (lf 1335429) (lf 123155503407128) (lf 1335429) (lf 1335429)) (node (lf 8117414157133615890572) (lf 131954818023464) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486430125394151096454) (lf 103360468910140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443662547) (lf 91270471614502) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885787659) (lf 113263121031246) (lf 2885787659) (lf 2885787659)) (node (lf 1333122668064743462) (lf 109963243388980) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1513271052884099148) (lf 5460866824533992112136) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 1130536563082215610) (lf 11006574672) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 88520417976457) (lf 1116971880747565072) (lf 88520417976457) (lf 88520417976457)) (node (lf 101716973740181) (lf 14966620223) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956382669815962) (lf 74772696825864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326247) (lf 990893079265837112) (lf 3326247) (lf 3326247))) (node (node (lf 48929945329673) (lf 109961632088092) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558541550600218) (lf 122606956347434) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6912794663) (lf 7453376395475658784780) (lf 6912794663) (lf 6912794663)) (lf 3539291))) (node (node (node (lf 4630618117) (lf 1116999920441557020) (lf 4630618117) (lf 4630618117)) (node (lf 1237135) (lf 136347764326440) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 122609103093828) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662517) (lf 1098971778573565994) (lf 16443662517) (lf 16443662517))) (node (node (lf 24740152582155) (lf 123159664943190) (lf 24740152582155) (lf 24740152582155)) (node (lf 1433647) (lf 1117015865104990262) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 6936642379230459625480) (lf 14698569875) (lf 14698569875)) (node (lf 2105567) (lf 828753596270444582) (lf 2105567) (lf 2105567))) (node (node (lf 12013756563) (lf 819738698689380376) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460757) (lf 74773166751752) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709890863261) (lf 666609716570521612) (lf 123709890863261) (lf 123709890863261)) (node (lf 3309875) (lf 9002902924058358759484) (lf 3309875) (lf 3309875))) (node (node (lf 828750302635278472) (lf 1008906382558543900) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570860085) (lf 120957285687388) (lf 68723570860085) (lf 68723570860085)) (node (lf 7181262891) (lf 90169886244884) (lf 7181262891) (lf 7181262891)) (lf 3457393))) (node (node (node (lf 9597689991) (lf 15033720876) (lf 9597689991) (lf 9597689991)) (node (lf 1843361) (lf 117661166649388) (lf 1843361) (lf 1843361)) (node (lf 51132727140427) (lf 1004423676470984774) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577781975) (lf 101166076264504) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479126669) (lf 702640709391581200) (lf 112710479126669) (lf 112710479126669)) (node (lf 16107552912) (lf 981896882375311436) (lf 16107552912) (lf 16107552912)) (node (lf 103367511432038939215151174) (lf 990882087102545928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 828755795830571050) (lf 3162371) (lf 3162371))) (node (node (lf 12147925139) (lf 900819991233216536) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669463) (lf 909804096918732812) (lf 135802102669463) (lf 135802102669463)) (node (lf 843877) (lf 1098968478428069900) (lf 843877) (lf 843877)) (node (lf 3227973) (lf 6979977284) (lf 3227973) (lf 3227973))) (node (node (lf 14698373275) (lf 9150666010240467468316) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 1099000915765919782) (lf 516143) (lf 516143)) (node (lf 15705342156) (lf 7305712375291212873748) (lf 15705342156) (lf 15705342156)) (lf 3391869))) (node (node (node (lf 9740061028098951421958) (lf 123157383241780) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 25841275035655) (lf 1080973873409556526) (lf 25841275035655) (lf 25841275035655)) (node (lf 61028331806795) (lf 6980100176) (lf 61028331806795) (lf 61028331806795)) (node (lf 140754200477940) (lf 111061680865348) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 9731956871) (lf 9150404794865009737744) (lf 9731956871) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 1008923978100293710) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1794139) (lf 801715505831755784) (lf 1794139) (lf 1794139)) (node (lf 3522833) (lf 9002839868166017318962) (lf 3522833) (lf 3522833))) (node (node (lf 10268893331) (lf 8855355973274968883224) (lf 10268893331) (lf 10268893331)) (node (lf 66524279119913) (lf 1004400583371014164) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925283) (lf 828739302619283468) (lf 1925283) (lf 1925283)) (lf 3260753)) (node (node (lf 103914386186381) (lf 123157382332456) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940561512599404548) (lf 122607492530226) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8855513644349823500462) (lf 81370840334356) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 878301992559493136)))) (node (node (node (node (lf 1335431) (lf 85764591607836) (lf 1335431) (lf 1335431)) (node (lf 221199) (lf 981896874993221672) (lf 221199) (lf 221199)) (node (lf 13490503816) (lf 1004413780195098684) (lf 13490503816) (lf 13490503816)) (node (lf 16846315731) (lf 1098969579550310438) (lf 16846315731) (lf 16846315731))) (node (node (lf 80396297311661228071944203) (lf 136352865214584) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 90068884532267569981440010) (lf 1008923976355463220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1513271052884082704) (lf 6567671468958578475016) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 114852675792889672658288700) (lf 115459727491154) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 720655664502898824) (lf 8855139800492854706200) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702859460787) (lf 90169081061384) (lf 134702859460787) (lf 134702859460787)) (node (lf 68725718605853) (lf 1098953083654373384) (lf 68725718605853) (lf 68725718605853)) (node (lf 3375405) (lf 101160975990840) (lf 3375405) (lf 3375405))) (node (node (lf 84626873552489231146975240) (lf 1116978477548240924) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 102816351084699) (lf 11006632004) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781927) (lf 909804097522712588) (lf 16577781927) (lf 16577781927)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 100066497314856) (lf 11074084997) (lf 11074084997)) (node (lf 2214830105) (lf 837768490630152236) (lf 2214830105) (lf 2214830105)) (node (lf 129207314784459) (lf 6376063044) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117027414004498612) (lf 891810593760657458) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 42333143965709) (lf 117660831416406) (lf 42333143965709) (lf 42333143965709)) (node (lf 11142328850567594852366) (lf 1080973874214862906) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443400341) (lf 8117233999950018412552) (lf 16443400341) (lf 16443400341)) (node (lf 2023663) (lf 909818389160558630) (lf 2023663) (lf 2023663))) (node (node (lf 1220629) (lf 6641611576436974796824) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1098953083654496264) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778331) (lf 765702106002046988) (lf 778331) (lf 778331)) (node (lf 3506487) (lf 103361072988220) (lf 3506487) (lf 3506487))) (node (node (lf 6107144219) (lf 918844285615964188) (lf 6107144219) (lf 6107144219)) (node (lf 33538661785629) (lf 134151425392735) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925291) (lf 6272640663966070390804) (lf 1925291) (lf 1925291)) (lf 3178869))) (node (node (node (lf 11208351879) (lf 878301994572759086) (lf 11208351879) (lf 11208351879)) (node (lf 417827) (lf 13422788652) (lf 417827) (lf 417827)) (node (lf 51132458688525) (lf 1004418179181199434) (lf 51132458688525) (lf 51132458688525)) (node (lf 2039929) (lf 101166076461112) (lf 2039929) (lf 2039929))) (node (node (lf 918813498284261508) (lf 9150287701274697891856) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 63225878454323) (lf 123159933681754) (lf 63225878454323) (lf 63225878454323)) (node (lf 118211661586583) (lf 747672310303211528) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 7453376411968333201450) (lf 3293443) (lf 3293443))) (node (node (lf 10268876933) (lf 900822190256504856) (lf 10268876933) (lf 10268876933)) (node (lf 1107986675685277862) (lf 76972190007308) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 106994141370981130044981282) (lf 747674508521160716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162439) (lf 6980042832) (lf 3162439) (lf 3162439))) (node (node (lf 33537051025421) (lf 13422133288) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515681) (lf 122606955561002) (lf 1515681) (lf 1515681)) (node (lf 7449960495) (lf 6936804515414115024916) (lf 7449960495) (lf 7449960495)) (lf 3506557))) (node (node (node (lf 110511187370119) (lf 918841538581725238) (lf 110511187370119) (lf 110511187370119)) (node (lf 88859811084653856798556166) (lf 1008923975952810030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 1004423677276291154) (lf 113813078204559) (lf 113813078204559)) (node (lf 140754200477880) (lf 11006705732) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13892706443) (lf 981894679593959440) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286643) (lf 9150666037728258162766) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357895706) (lf 6936804508817045258248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293461) (lf 1098976173398458418) (lf 3293461) (lf 3293461))) (node (node (lf 12282159251) (lf 9150512885654113337368) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974297) (lf 1004411578487455764) (lf 101717107974297) (lf 101717107974297)) (node (lf 8929278100447367282850) (lf 846753700323491852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277139)) (node (node (lf 121506840682645) (lf 918834384642424872) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736550504854511682) (lf 122607492726834) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1657395039200723048) (lf 81369766690836) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 918841536031588368))))) (node (node (node (node (node (lf 90119) (lf 89620398538776) (lf 90119) (lf 90119)) (node (lf 121508719730837) (lf 963872580610506792) (lf 121508719730837) (lf 121508719730837)) (node (lf 113812943986823) (lf 101161445752888) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852679251) (lf 1098959680724336660) (lf 7852679251) (lf 7852679251))) (node (node (lf 684626317392527492) (lf 100066497888310) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981531652258) (lf 7527091336166825705524) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998050958) (lf 122610311200856) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332443) (lf 990900780679266374) (lf 8255332443) (lf 8255332443))) (node (node (lf 1187857) (lf 1008918476381323280) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 1117015867520909402) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 846751502105542664) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522845) (lf 1098976173398753330) (lf 3522845) (lf 3522845))) (node (node (lf 7896026202252887867526) (lf 1117015863091724312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622837) (lf 1004418175557320724) (lf 16711622837) (lf 16711622837)) (node (lf 2007269) (lf 8117414146134136815628) (lf 2007269) (lf 2007269)) (lf 3178841))) (node (node (node (lf 1597587) (lf 878301993364799516) (lf 1597587) (lf 1597587)) (node (lf 1319067) (lf 123159664312360) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 990895278490615868) (lf 1663051) (lf 1663051)) (node (lf 68727597867123) (lf 891806195714146346) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476787339) (lf 1080976073842098252) (lf 11476787339) (lf 11476787339)) (node (lf 1053937981793255562) (lf 9150422830154240180278) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470404365078690807826) (lf 630578720528236552) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1007711) (lf 120957285761116) (lf 1007711) (lf 1007711))) (node (node (lf 5570453523) (lf 819738698689347608) (lf 5570453523) (lf 5570453523)) (node (lf 103916265447573) (lf 1004406080123928584) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709890977997) (lf 6124985642184786214924) (lf 123709890977997) (lf 123709890977997)) (node (lf 3359023) (lf 101162049798200) (lf 3359023) (lf 3359023))) (node (node (lf 101715631349909) (lf 1116978477548273692) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126003273486450858) (lf 122609103831114) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 66528037642281) (lf 76972793987084) (lf 66528037642281) (lf 66528037642281)) (lf 3211625))) (node (node (node (lf 1105927) (lf 15033720872) (lf 1105927) (lf 1105927)) (node (lf 1319069) (lf 98964368425004) (lf 1319069) (lf 1319069)) (node (lf 8634058124478226456770) (lf 14966128708) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7986667575) (lf 990889785562988594) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017446539126980612) (lf 136354475827320) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745419407) (lf 1008923976758116410) (lf 11745419407) (lf 11745419407)) (node (lf 134155184259220) (lf 801730902752641032) (lf 134155184259220) (lf 134155184259220)) (node (lf 8658034801) (lf 91266445082662) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182836931262867980292) (lf 6715425574329711493144) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407855638) (lf 1004393985764278284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 891802895568650252) (lf 1827031) (lf 1827031)) (node (lf 3506491) (lf 990895279094595644) (lf 3506491) (lf 3506491))) (node (node (lf 10537361547) (lf 1008918477186629660) (lf 10537361547) (lf 10537361547)) (node (lf 12685107381) (lf 122606687125542) (lf 12685107381) (lf 12685107381)) (node (lf 15772246187) (lf 7453250299084138692628) (lf 15772246187) (lf 15772246187)) (lf 3375481))) (node (node (node (lf 1122313) (lf 819754099167117364) (lf 1122313) (lf 1122313)) (node (lf 98967120789636) (lf 136354475212844) (lf 98967120789636) (lf 98967120789636)) (node (lf 14832738507) (lf 111057654505546) (lf 14832738507) (lf 14832738507)) (node (lf 66528306077753) (lf 103365099520060) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973575) (lf 1116971880478474256) (lf 1140973575) (lf 1140973575)) (node (lf 100617462112403) (lf 1008919579919499340) (lf 100617462112403) (lf 100617462112403)) (node (lf 1108007568553853078) (lf 765686708007419912) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260681) (lf 93465468403754) (lf 3260681) (lf 3260681))) (node (node (lf 12147925125) (lf 927851484602286104) (lf 12147925125) (lf 12147925125)) (node (lf 31339772813353) (lf 122604942589964) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876131) (lf 7453250294686092181516) (lf 1876131) (lf 1876131)) (node (lf 3162443) (lf 134148204068952) (lf 3162443) (lf 3162443))) (node (node (lf 51131384569877) (lf 810743593928343592) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 1099000916034355242) (lf 614467) (lf 614467)) (node (lf 16175194319) (lf 7453331363877431509012) (lf 16175194319) (lf 16175194319)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 963859940656201752) (lf 1106053) (lf 1106053)) (node (lf 8117414157133615939732) (lf 113263120072744) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393151111) (lf 1004423675531460664) (lf 118211393151111) (lf 118211393151111)) (node (lf 7718199347) (lf 846768000417103910) (lf 7718199347) (lf 7718199347))) (node (node (lf 900803498022609030) (lf 1116994973108994106) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57728185999399) (lf 963880283500363828) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523155985) (lf 1099000919389798492) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846250203) (lf 111061680980042) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035389081661512728588) (lf 1080987065535823888) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524299797) (lf 136354475245688) (lf 64325524299797) (lf 64325524299797)) (node (lf 8191345281055680184474) (lf 9002857859474782650376) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522847) (lf 909828284765208632) (lf 3522847) (lf 3522847))) (node (node (lf 48929945346069) (lf 85764860084252) (lf 48929945346069) (lf 48929945346069)) (node (lf 33539064487979) (lf 1099000914557960212) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274567) (lf 76971183210508) (lf 7047274567) (lf 7047274567)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 963877533110681628) (lf 1409359877) (lf 1409359877)) (node (lf 1269911) (lf 136354475212840) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 108858027065412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13724918087124272316468) (lf 93469494935594) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13624500363) (lf 123159128072270) (lf 13624500363) (lf 13624500363)) (node (lf 164930771066922) (lf 1008918478931460150) (lf 164930771066922) (lf 164930771066922)) (node (lf 16309215443) (lf 738671711876186120) (lf 16309215443) (lf 16309215443)) (node (lf 2105595) (lf 7453250308979743342630) (lf 2105595) (lf 2105595))) (node (node (lf 14161191059) (lf 1116976278524985368) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 1004413776705437704) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733389981) (lf 6936642381429482881036) (lf 121510733389981) (lf 121510733389981)) (node (lf 3522863) (lf 891816085010546748) (lf 3522863) (lf 3522863))) (node (node (lf 720660063086346376) (lf 7527082315773431414812) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1548349) (lf 122609640702034) (lf 1548349) (lf 1548349)) (node (lf 13282196226605860044840) (lf 828752501322219540) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 10939760680) (lf 4764803079) (lf 4764803079)) (node (lf 15100813465) (lf 109963645501484) (lf 15100813465) (lf 15100813465)) (node (lf 8634058124478159274122) (lf 122608834707526) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130743) (lf 101166076166200) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479093899) (lf 900803498021683216) (lf 112710479093899) (lf 112710479093899)) (node (lf 1433745) (lf 9150666026733141884986) (lf 1433745) (lf 1433745)) (node (lf 65426915254355) (lf 909817293809729544) (lf 65426915254355) (lf 65426915254355)) (node (lf 17248952545) (lf 9002812842170206535722) (lf 17248952545) (lf 17248952545))) (node (node (lf 10268876947) (lf 1008905282778464280) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669491) (lf 76972189843468) (lf 135802102669491) (lf 135802102669491)) (node (lf 1153045214564941984) (lf 90169349439500) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3547567) (lf 990902974870536260) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 1080987066341130268) (lf 14698111123) (lf 14698111123)) (node (lf 103916332548252) (lf 122606687289382) (lf 103916332548252) (lf 103916332548252)) (node (lf 16108044516) (lf 9002776801278559600660) (lf 16108044516) (lf 16108044516)) (lf 3187075))) (node (node (node (lf 9739988966106397196292) (lf 927848737702264884) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1026919682161262724) (lf 9150404811357684154414) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120960038027404) (lf 6376063056) (lf 120960038027404) (lf 120960038027404)) (node (lf 113643749955258445145505848) (lf 103365099716668) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5301723143) (lf 9150368766067990708240) (lf 5301723143) (lf 5301723143)) (node (lf 102816619585683) (lf 123158993535052) (lf 102816619585683) (lf 102816619585683)) (node (lf 189121973370904) (lf 9002776794681489833992) (lf 189121973370904) (lf 189121973370904)) (node (lf 3293453) (lf 7453313365971596410930) (lf 3293453) (lf 3293453))) (node (node (lf 5838675991) (lf 1117002668952191000) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136297) (lf 122606553563156) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892515) (lf 9002812825677532119052) (lf 1892515) (lf 1892515)) (lf 3178833)) (node (node (lf 86322065875085) (lf 819754091852234792) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 1004411580500721714) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 846758100785922068) (lf 16040911055) (lf 16040911055)) (lf 810737552788455440)))) (node (node (node (node (lf 1597573) (lf 123158389784600) (lf 1597573) (lf 1597573)) (node (lf 270363) (lf 136352864600104) (lf 270363) (lf 270363)) (node (lf 8486466154191170060422) (lf 122608163520572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443662515) (lf 91270471680038) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033271307) (lf 119860190797914) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 1008918478797242420) (lf 1400875) (lf 1400875)) (node (lf 1513254010252525584) (lf 738667313829609480) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 68727329235005) (lf 120957285662800) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9731940489) (lf 6862891440528599253016) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025331) (lf 14966128703) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810525) (lf 74772696924168) (lf 1810525) (lf 1810525)) (node (lf 3424553) (lf 891813888269008952) (lf 3424553) (lf 3424553))) (node (node (lf 48932092846101) (lf 918820090991149084) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399648939) (lf 122607493218354) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040911047) (lf 909804095912099852) (lf 16040911047) (lf 16040911047)) (lf 3244381))) (node (node (node (lf 4630683653) (lf 107212853706780) (lf 4630683653) (lf 4630683653)) (node (lf 1826967) (lf 810743593928343596) (lf 1826967) (lf 1826967)) (node (lf 120410416455883) (lf 6375997508) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712114405) (lf 828760198977355826) (lf 16712114405) (lf 16712114405))) (node (node (lf 24740957888523) (lf 123159665205334) (lf 24740957888523) (lf 24740957888523)) (node (lf 25841409253391) (lf 9150666024534118629430) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 666607516205088776) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056439) (lf 828753596807315494) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 109961363685400) (lf 14161240211) (lf 14161240211)) (node (lf 134702322458773) (lf 122604674023432) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832738461) (lf 666609717644263436) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 7748542341442337062972) (lf 3424565) (lf 3424565))) (node (node (lf 828750302635262088) (lf 9150404801462079504412) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33539064438813) (lf 122610311790684) (lf 33539064438813) (lf 33539064438813)) (node (lf 1958123) (lf 90169886310420) (lf 1958123) (lf 1958123)) (lf 3482023))) (node (node (node (lf 10134560903) (lf 15033983020) (lf 10134560903) (lf 10134560903)) (node (lf 1335331) (lf 15034023980) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 122608834904134) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781943) (lf 945857087824085048) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479093893) (lf 702640709660016656) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 123158994157644) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 90169081135112) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3187075) (lf 828755796904312874) (lf 3187075) (lf 3187075))) (node (node (lf 99516339658901) (lf 1008906382290108440) (lf 99516339658901) (lf 99516339658901)) (node (lf 100617327796375) (lf 76972189941772) (lf 100617327796375) (lf 100617327796375)) (node (lf 942181) (lf 6272640659568023879692) (lf 942181) (lf 942181)) (node (lf 3260741) (lf 6980042820) (lf 3260741) (lf 3260741))) (node (node (lf 8043618171440365453450) (lf 1116978477817331740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548473) (lf 1004400584847409194) (lf 1548473) (lf 1548473)) (node (lf 16107995340) (lf 801722102901522452) (lf 16107995340) (lf 16107995340)) (lf 3416479))) (node (node (node (lf 9740061028098951421956) (lf 123158390014004) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 56628003282983) (lf 1008918478394589230) (lf 56628003282983) (lf 56628003282983)) (node (lf 61028197556295) (lf 14966128720) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153058410315284664) (lf 11006509124) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745239183) (lf 900822189719633936) (lf 11745239183) (lf 11745239183)) (node (lf 8929061900174174208146) (lf 1008926177123582030) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398278219) (lf 801715506368626696) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178773) (lf 9002857882564526833714) (lf 3178773) (lf 3178773))) (node (node (lf 10268893319) (lf 9150503878454858579992) (lf 10268893319) (lf 10268893319)) (node (lf 66524279119897) (lf 1004403881905946644) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990851) (lf 828739303156154380) (lf 1990851) (lf 1990851)) (lf 3293521)) (node (node (lf 121506572230797) (lf 1080962874132037672) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459221259480481796) (lf 1004418177570586674) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1974385) (lf 1098959680724041748) (lf 1974385) (lf 1974385)) (lf 837759150552727568)))) (node (node (node (node (lf 1597575) (lf 89620666974236) (lf 1597575) (lf 1597575)) (node (lf 778267) (lf 123158993141800) (lf 778267) (lf 778267)) (node (lf 13490503816) (lf 103360469008444) (lf 13490503816) (lf 13490503816)) (node (lf 16846315699) (lf 801734203166572586) (lf 16846315699) (lf 16846315699))) (node (node (lf 9597722763) (lf 927853686511222860) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 1008926175378751540) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 6789032397843495747592) (lf 1728595) (lf 1728595)) (node (lf 14020102025499227422780) (lf 115459727622226) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1204243) (lf 9150287705672744402968) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 122606553464840) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725718491165) (lf 74773770731528) (lf 68725718491165) (lf 68725718491165)) (node (lf 3391789) (lf 990893079265935416) (lf 3391789) (lf 3391789))) (node (node (lf 84122774184073) (lf 85770228793372) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260109995) (lf 14966620228) (lf 138001260109995) (lf 138001260109995)) (node (lf 15503777959) (lf 76971720179724) (lf 15503777959) (lf 15503777959)) (lf 3162467))) (node (node (node (lf 10000375941) (lf 102265520603176) (lf 10000375941) (lf 10000375941)) (node (lf 2214830097) (lf 109963242799148) (lf 2214830097) (lf 2214830097)) (node (lf 120410282221707) (lf 14965997636) (lf 120410282221707) (lf 120410282221707)) (node (lf 2023543) (lf 909824992270172210) (lf 2023543) (lf 2023543))) (node (node (lf 42334217707533) (lf 123159933378650) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567594819598) (lf 109963646042170) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443482261) (lf 666607518621007880) (lf 16443482261) (lf 16443482261)) (node (lf 2023647) (lf 91264834371622) (lf 2023647) (lf 2023647))) (node (node (lf 29139004497941) (lf 900815593186639896) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 1099000913752653832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778327) (lf 801730903021076492) (lf 778327) (lf 778327)) (node (lf 3359035) (lf 1098981670956695612) (lf 3359035) (lf 3359035))) (node (node (lf 3959644179) (lf 123158725361692) (lf 3959644179) (lf 3959644179)) (node (lf 68723570810925) (lf 134155385208948) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040943819) (lf 6936723450620822208532) (lf 16040943819) (lf 16040943819)) (lf 3195253))) (node (node (node (lf 13355835527) (lf 918841538044854318) (lf 13355835527) (lf 13355835527)) (node (lf 1351843) (lf 123158993141804) (lf 1351843) (lf 1351843)) (node (lf 51132727140421) (lf 111057050468426) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528440295513) (lf 1098979475154960440) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 918820095555379338) (lf 79167790317584) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 92484965266054652776169490) (lf 131956429357168) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804116066455) (lf 747672310840082440) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326211) (lf 909820589123387434) (lf 3326211) (lf 3326211))) (node (node (lf 12147957909) (lf 1008908581313396760) (lf 12147957909) (lf 12147957909)) (node (lf 1107986675685277846) (lf 122604942458892) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1892581) (lf 747674509326467084) (lf 1892581) (lf 1892581)) (node (lf 3211591) (lf 134148203937872) (lf 3211591) (lf 3211591))) (node (node (lf 18143888187405) (lf 112155286667304) (lf 18143888187405) (lf 18143888187405)) (node (lf 2105529) (lf 1004413778987139114) (lf 2105529) (lf 2105529)) (node (lf 7449927727) (lf 828743701202665492) (lf 7449927727) (lf 7449927727)) (lf 3539325))) (node (node (node (lf 84122371432581) (lf 963877534855512118) (lf 84122371432581) (lf 84122371432581)) (node (lf 88859811120682653817520134) (lf 1117015864568119342) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717199) (lf 115455701016658) (lf 131405532717199) (lf 131405532717199)) (node (lf 140754200461496) (lf 134151425392708) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 11745222791) (lf 123158725263376) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579221) (lf 1008926177660452950) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439179) (lf 828737103596027912) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326229) (lf 9002902918560800620594) (lf 3326229) (lf 3326229))) (node (node (lf 14429642899) (lf 1008923974476415000) (lf 14429642899) (lf 14429642899)) (node (lf 12416639129) (lf 909808494965243924) (lf 12416639129) (lf 12416639129)) (node (lf 1876069) (lf 7305757406889440149516) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 103914654638221) (lf 123157516566568) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736546106338197510) (lf 1099000916571226162) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1657395039200723024) (lf 990873288056635412) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 963877532305375248))))))
set_option maxRecDepth 524288 in
private def p27439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ea26ac53f09a9136629f84d889af14fc26b442f87ce10ba219c3e7086512ae1f484aaa09f098c82745538a86154a2a7c5430a9d408e1309022a017151c805426784be099a14dc5b505353f661f68fd89fbf18847ef4fd187da3f427d5c3e31f553f1e1248fc69f5309947d4468987a21a227e9c3ed1fa53efe1f28fbea0cb010c7c4426984be09a2245c54909150a8e13182a2854f098c15342a584c60a92286c5450a19113e1f6844e88930fb4224444787da111a7bac2651ee912162a484848907152424144898a921222145c26105150a1e13082868553098c15442f184ca0bc217ac26505e912de1f784b6850b0984142441787d6105a274c54709d1139e2a384e689cb151c27242f984ca0be2179c26505e50bde13282f68557098c155441987d6106220ac3eb082910461f5841088270fac209444b87da112a226c3ed089913862a384e089c7151c2714f798bce3de228ac5450a2914462a285108a1f151428745138a8a144a2a6c5430a99152e2a1854a8aa3150c2a8504987d64122820c383208140be2c48fcca02f098c80b457b8af640ba7f1c58b1fc53e9e2a38fa6842b099410a47018f961c02831c159035d1c2e3858224a0c300dc1fb505f9ff20fda82ec1252069416e2b5863c8e2f1f2c38b47858e7a1e743c2473b8f961cea82cc05d047509b61428287001e157c1365057806e415631783f720a71d643e15051824640d2827c2c3014e0a9a826c6fd0f85412e02c806508414126032859f0831411e07f80fb00510fde1f183f6a08b005c2b28f84a08715b400f8288a083193c81fc17906bd40f612f803d2046157c7c247078e9e1c1a0d6c24b0359178e2f285e30af934360bc835a8f931f2c3e44cbd9a1a32ac0f18cbe995340f465481e703d23252654ccbd03c632a281eccb519420794685503b80b240e601d8086a06f1cc43a8503587c600dc0a28ff907ed40ce1f784c4a06325bc0358902a05f15b400f828aa05b00f402c80868a9f093c2a74cdb99b632c40f18c98a057005c00f8086a053408481150278036021a812c2f900520a7c0e883aaa047016414550218b3a166436042e184ba0b8280fc5891f091ba63d5879b0dd1407612581b4a0370d840bc8181011940660e48210a02f171c05782a8a02b1b0c315869c84df097c2c5832104dd404e12c804d05013d3e2c185ac8be317c42f6857c89e3133427845538d9e154a529cf4f12d526f647c89bd0176294a7a7cadb1a6b13ac57048d3923e234c05d893a9a5b34d40cd81951a5934d66bb81931a6924562c183f6921b118c23084571e9d237648688dd0a3a24526e1cce31b86065476a5011808605a2807c6b70d5e19f2806c6c50d39402e0bd84e4a013089c11781ae8537096c04d829a9fff097c7ff50078c2a130a3acc79b0eb14016113822f0369400e2c5863c8dfb1e6c37e42678082099a800c3790c5d3ffe020826e9ffb161c31e4ffb87c611940f28fab1f823fe63ad86ff8e9a1bfa7fbc5690ad61a527fac5610ac61a527bdc59f1ef53fce35c86bb0806120a243c54301f2121a7f8c6d304aa0f827f7c5db0bfd3f8e12f83371fc53fb639886f69fd70fac2a4854708313fa63698fe09fcf06540a247318f9e1cc27f2c25f06563f8e021826c9fc3150c12a8552836f03e408e41b3836608a40db4fdf827212da1a3c3d3068d3f76372875287eb00c41fa4fdb87d6017c08184189fb3029422447278fc61c9a7ebc24d1fab05ec0da40e38b7e17d206fc0df0022038a144c26105113f4e052844a9ef709847bd4f9d8a92040c7ce4fd1814a11327e7c5bb0ba13f360208f849f9705e4126837f03691a2634481c307253f2634885e30d813f1e2a185330a9d3f161368fc38086132210ac62102720bd2109c213044e08527e0c3070246051a7dfc59500a61002372c7d10dc919fe24f84c08cf719fc358867a9f7b1b5c3a843f187c60fc27ddc039022e03721fcc3e307f13ee612181b09f6f0ad408385f705a93ed60ff811501b13ece2b38561054d1b6e36d87c10c613ec632c818506bd3ebe2c48e588ecf1d9c3e787509f5b06940cf823a9f57161401b83f89f53187c34982f69f4f19640c284e48df71ebc37d409181460362047c091001e023a7d2c5430aa53e8e7d18df1065a37727d1c333064a37826edc3330632376a7ccc691074d001600280031f313e8605182c1054d3e7e0b480211f22046406c4f91825604a411d47119f221c42135c25f005616241354f9d8be6121a7cdc5490be6122a7b8c26506463dc27ccc60905c11c562a484868dc31b8438a47658f361d927cbc7cf0ecd3e5619b875d8b163e0a36bc6d70eb93e4e3ae8f918f9e1e9238cc7cf0e313e3e3af87689f1b05ec11d4af389ee1334579477d8db61df27c5c58f07fd1e9e2d686d98db21e9a3afc6d90ebd3e2612f832b04cd3e1e12f82669f0b097c13547338f9e1c4238dc7330f8a1c6a7c1c25f04dd3e062c885ac8baf05fc0c180288ba7175c2b085d29eff06040be80289efb05dc0ba80289ef701941454f798a8a10dc24342238446087434283950d3e3dde39f87e30fa53dd618a812d05e93dce05d810c9ee304b430b82f49edf08a411782109edb08ac118821085fb0bf47b78f711ce10bf67b6830b05fa392a7b8c3011c713dbe7268f6d9cbe0c1471b4f6b891a2b621f9c3e307e5) (q (ReplayFast.packedGroup 6 0x45d63049166a2e72b6424788fea2e316ec7e8516f8cea2bb28b6c19b00e50ff62c783fca2d713fc7e8516980b6105a8b3c6650c5d459609c862105f1413615282a30ac240060088f848e6b1824091904d05c21cd439886fd0f7a40040a2504d86da0dbc0a2904d0c5d458e04a80c8a2c3010c3ae44018b1e013c200515f8b1e3d3a8aec60f024e12a28adc197028945663d1862ea2af004c7c151558c1218ba3c2c78509ad454e01e875ca2a3057c0d8514f80b20a1254ac3d10d0a1c3a545cadf15b2124447f49ad935a2a541dd8a8a8c37187c30d41ed817a08fc0f6514d845e14528a5c0d5048a08428a4c04d006201cc8a3cfdd07e545163658678a28703cc07a8028a28314cc83ac6cb20e944fe03f8079005144f60dd8685072544ee12a854c86931b2c7d241738c8e05cc1a4513987860a6485951378e761d0a89ac51f21430eec85051339efe00a4173835ea2630dc40b68645069104de0c284e8826704dc099823aa25f12b4270512d82aa00a2895c1650415071e1089019038e0aa2894c1c90796082a893c1c90475432e08085e72195435e0e483aaa0c7090c6ed906296170a9c2f590d692232c2c488849115f144962f981030911448e0e3908b81fa422a881c1732205448618f90bca23f028c87fc5bd054d428e87f81d521460eaa85bc23f0d8a02f485b511d829e0574014511b8072036288cc4ad09c9445e026827ea22b12d426147478e8e07aa889c9d10a3e2bb2888c03b01111a2616c8688a21f04b4178510d830a139a885c17b09cd088e14c8222a2034404884c4ad0d6e1442883c3ef07da143a882c6171ff9376e29b822f02ee05d484690a91bb5440e3238346a20312b428784e5087e175a87fc43f03a6144a87ec01b02d143ee21b90f6a1f3073c11d50f78d5e1acc28990f584621c52879c6850d062b22878c70703d91d1e3828746a14306ec34290a103d943be01f80d8a1db08c428950eb895a3e9a874c03507f2439e06390e58de21d6a871c6d90ea5437e1098f6d0422437c08e50e180f600a286fc03b00f6431a86ec03b1f8a00a286dcfc5010d436624f84c2a1af171c38a50d584a6154a869c4370a9a152c11386af0a25420e12a86d3210543460bc81b0a19f162c13450a3854e0a8c2e390a29f673e1c13480111f654336129854ca197101c24450c988d6174a551cfe91545043e2ec80eb021d42c60dd90b0a18f07140e38028a1630eec85850c5838a054c10750c38ca21b0230dc61b0d8143062f082bca17f091c80c50bd80863e0a85dc691075542e635b84e4a16f03a42ed810ea16b1ae41d550b3837642c63428394a15f1b3c2a850ad8b7a0a927c6c5471f1942ae7bc8437020203f428784b5005142a606b81630419429e7bf8360a14b1a4c28a44fd8d8a147c0de868308521a7c84884fca147075428950a18d3e1c1e38387dea13f05e41b0509d80b20a227f0c6cf1fc1426e0e58512a133167c20b42498492153284bc231023942560de851d0d0613f2849c2490a661532848c74d0fb9423e057846ea11b090c0ac820ca11710ec0585089886e3e723e8c6850fa2176c14c821d8f621c9c39f821d0579088e342869f04461f4c39382bca10f092429a8550a10b094c841c5310aa1420621b907f83aa1a4c289507d84a63e9283dc03d1f0541e636a8750a0ef094c2a850758492154210ec21d072941ce7e2808aa0e31a1434f42bf8bc20afa837c77d0ead41b634184faa0d7116c73b506988da037a833c24f1f4940a606a820ca04b1a0c34f4ffb8eb21c227f7c58904d13f9e05380af0e293f1602a805704751bd636e87088bff08943cf410f821e17fc37a87ba9f83179c2444fb5807203647d0c019010d3e7e2c290549f1712ec7d34f738486418a6edc0cf0051245620184e68fd300f47c347e78272188417b47e584ca40923f1c03f1f3d1f8613090288faf097c7e247d5805e3f9a3e8c6c51fdd1f3e11f8f728f9700c448a43f587c60fd23e2c0371ff50f961f28f8a8f8300e47da47b7806e3f023cec64b0ce91e6e1988dda8f27098c7d042df84ba0b7a15ec3d505790a7612d829c886b0f9c21a43fd87ca0ff2200c3e508010d261e9834884ff096413f427b84b209ea13ec25904f90a0612c8280857f0f5415f42b987aa0ae2218c3e708610e461e8839085770f5415d42e384ba0b8a3a7c03707e512a61f484a887ff0f941ff44a587d21292253c3e9094d13f629e84fc8ddb1d3c376409d8e9e02723a4c74f0e911cbe3a7872e8e4b1d3c39246f58e9e1bd2112c79d04491c163ce87048e9b1e743c946f38f3a1bca006c74d00191bc63a686f08dd71d3437546dd8f361b723bbc79b0eed1bbe3cd86ee8f6b1edc3da472b8f6e1caa390c7b70e411cde3e587368f071f2c3c147af8fae1f523a0c7d70e811c7e3eb871e8e1f1f8c38746df8fc61b7a3c7c7e30f1d1dfe3f1877e8e7f1f8c39f47398fc61ce23d1c7af0f811e663d787988f1b1ebc3c647978f8a1e5a3b9c7c50ee51dae3e2876a8f131f443c447718fa21dc22aec7cf0ab91b563e786d48ef31f3c3bc46ad8fd21ab23d0c7e50d591e7e3f386ac8e1f1f84356455d8f3e1572386c7a30ab91c263d0855c844b1c3411246ed8e1e089236fc70904490276376809c801b1b7c00646dd8dba003236ac6d500190e4e1e88392872b0f441ca44fb8a7a) (ReplayFast.packedGroup 6 0x31dc0198c81024a311c7d5875b0dfe0514917c2fb1fde2eea63bc44918d2115c63b5223a44600d46235223992603bc2a38545244648bc640812f02be12dc2b190bda17a2eea917c5170cfd488e5c68c4703ca1124634845d0f8a3eac5fe875b24561bfc6408125028111262a185470a8a152491c8be524463204224922f171a04bc25b856b0ae2113c00c80a51fd62d9c916841b14ad11262a385450a9211242238021247715c425b522fa45e2d9c2a3854507da488c6408fdf17fa15242dd8467089e311c64680210f8a12dc30a8c92a39347243ad522f8a8a45c2911c545244645c45b35223a44648bc5c652398a8a152491bc0af0b8e113a918c61705ed48be2a2854923d616ec2288467089e311c6468093015e00d45f283f30eb61bc491680c903d24892916c2ad244b30ac8f68bbaa447049401991eb08a2119c6238c8d243f07940a092178df61d5c1f940ef81de32228b0c01901b140562a385451fbe12ec5fe8307171903be62380ef1926161435f86b50cea150c2a38545102e48944c382fb0cd2304413d8b8d098a164e81a8fdf242d09ee1958bba81df311c07791610a6e1144917851723de2c5c2a185470a7615142a48625097e12e45c68c81006e049426684cf18ae41245e9891b0e9e1d443ad87570e661bfc3c68145078225e44c084f30d061b0c80a87d90fa61f24387866d0bc2164c1ba836b04f503be2a1897323d631a42a18549243d03b607680ef0da9487e90f842912f1487e2a1854513014586917916124611ebe3d7869aa2c348b464685430a8a488c8b0822d046648dc615820f077e0cbc90f523787ae458291ac22d046647c4133820ca467162c7ff52318a8624e2917c543131148b69168b8d22c241945dd522d991a150c2a2922322c208b4119813d041e48b41928bbaa45b04f4649921f060e2ff4263922b8a8e15148fd52298042006c0968feb17fa15a48df844f09ee31a2913c46507f148964c4894f0c56261a8b0c5430d6a1afc8b08677192630444c386691911458664685430a8a4584911c91b130214744c45161a2c2487c1168233079a0594107521f8a86253a8b0cbbb191a488c17d858b243e0bec8b0522385f6150c48d8bbb0b163ffc5b381e5217a2e32900cbfd24022eea910c267177547be2a1854723de25fa90fc22d0466083490ecfff1775486e8f58c68a18303c4860521782462ff28e1c5470a8a150c57f854915ea2ba47ec91c2a3df08dc11691ef242e06c290cc03d04dd485e0af8c110a86151c54e86b50a86151c35f867d16060dd45135215806e2eec8328b8ca4233fe40a051ff8f121d4a8f7d211084a47fc22891ef035232245c68c470e9e484e3ab878d09dd48462a1854715b547fe2a1854715d2150c2a3854923fe2bd2907c45318ed47fe8f58c6923fb150c2a3854508522bfa8f7c5430a8e25fa8e1c42918d12c668fe8b191fc62d128afc41b01192c668fe8b5f16ce160c5b5866523fe0bec8af905523de2d1458c8b4ca2bf151c2a286050c0e2d6c5a4c12f096d2c6617d858323860c7c5a58b49163218248af862f241b1e8c3d451fd96be2d9c2c186b50d7e2d0401b83f70eae1d4c3d186d923fa2dac33a866522be2c645a5920f15460c3c906520fa2ea2d241898b44a3fb2d9c8fe86390b0e09a45a252098b5248162fb85cea3fb2d0401b858307ee1d4c36c91fd22be2c645a5920915464814906cb4d23ee2d12905c3b715a147f65af866b169647f4904c32d1689481e2758a9ca40b2d041818b451692400e30b9002a4070c0c0a35201825a40428ffd1f11689470e17d832b065a0c4c5a08b6b169200dc304812307ee1d443ad87570e621bfc8e151fd9fde2d128fdc3ef1fbd47e61a182e0a3ef16248fac32504d12c661498b45163247ce01e901e96a72d4c8248b46a3e3162485e51ef806e2d145a091ed8b120cc485e51eb8a8a15248f4c5bb088d479e02d8412a2bf160c2a3854922be2d4c8248f81168d479634981d5075500162c287bd0f861cc43ac800507ed478e306868505c542660329098a3c31b2433e51dfa1c616aa8eec5830cd60a3c2d65097844e425a8edc58122cd094e1298348a34b025c22e91a4a3b3199427651d78b7a17528eac2c121fd474e2dd844aa3a3163c02783fea343163c8d051cf86960a2a8e6c591222d472e2c785aca3931bfc0a241378cb204da8e3c4110832471602d8424a3871e8c17187b723830eec31851bf824e183c25551bda2f21e7a8ddc19500e545ae2dd85d4813311a48b5405184b20264028800ca3731cc417051b78dc21d6a8dac55905c146ce0c99034a363004c01080dca35f006406e51ada0de12a2036c04d032601b28d5c1d901b146a62b185710ba9469e333862ea2e311ac8b851a589ee10ca8d1c58f009e16ac038849107fd468602791a08dd301c437485aaa34311cc1ff519f88e62b628cec473012e10c27c7cf8f0861466e0928144a33300c41fb8fdd00e1465e14980310eb61d4c37586d900e60dc47a751958dd601ca8c9c00f1f0946462af85690ba1463e2af918d8ad217528c5c5f70ba546262dd8fd2a30f1d5c3049158a30b013c0395183809e064c0395181812a031a8bfc38f149d0aae2e380af05552bb65768ae8a2fb16d42184aed95da13ac4b951758b020c1c8ba517b8efa1d8a8bcc54101e208928bbc6390ce9))) (q (q (ReplayFast.packedGroup 6 0x3fac62647498d7608cc224c3ab23da2e9a19bc6bb046616d419b8c3b09ee46943b6877d237e2fb413c83ab23da2e7a19bc5b508ba160c01a83f90ea23e5c8d28fe3175d09e630b812d06460bda077c6bb04662f745ef8be117c6160c01a84f7244a1d443bc91bf17ae185c096832305ee0eac8f68b9480d302cc2c3846f23ad01465dd805101de162c19b8069171a32240cb819518222cec196907a80d301a4623827916ce00d402884bf191a11241f987570f32148a19bc069188e09e45b3803500a203bc0c481d90e922e3425e84bf066e40446408c8d025a11245fe83f320de46fa3a4c06904f22d9c02880ef0a86151409f81e318560ccc54f406980a21d746468c8901de12fc5c68197182209e45b3806903c61d22034c0510eba323464480ef097e2e340ca8b3b097232040928c4704f22d9c01a806908b60fcc3ad86ff028e0bec8a98bba8f23004c813475d988e09e45b3803500d2116c1f9875b0dfe01442a3854509ee32041f78fdf097a18545fe8b8d096e048c0f28013028e0bec3ae406980a2151c2a2854918d201a46408615096e00842c9c5bb089d01a663480690e763232034c27916ce48e45f28c47006a11241f987510eb61bfc3788069171a112413c8b6724722f9404a8c47006a014407781890a8a15242dd922d089e0324008802103b207a40b48335185501a6224827916ce025412d8c47006a0f8c02880ef03ca04940a380c50daa0bec0348bbb22a62cea13ccc8904f232342c98537238609e464680ef00a212fc5c68195167612e486c459384f23234253c5430a8a11b429c427980a203bc0c485450a9211242c987510ef209e42538aa5097a00fc64084cd0f22315c9148168954b129c077827909d611242c9875b0dfe145c62385470a8a2e342618037032e0fbc7ef8c1117fa048c5528c2b03ce480a552c05101de150c2a28329162e04fc54f851d15492c5e028854313a218dc90e44a781de11242c987570f32145c028822d0466076429184a7171a083c0cb819518222cec19480390ebb1d745dd44a780a2151425e8c8109ee45c463442798892164c3a887791f2e01442a28279097a32048b88c6909ee129c252800b0ab610ca3c8c0510d6a08b419a832f07c1164e62380510e9e2e345dd833704cd1126623845108b2486a13cc5450a2e130c2a380510c2a12dc0108b8d07de3f7c5fe812304ba311c01b83e3046e150c35f854915ea2b6c57f841b2092471c5e983630ad22acc2278c69085a1b5413c8a2687ff014c2ca83fe84f7183c2544051988e014422891eb241e31a2028cc47191201445dd8037171a00d45b38c930b0a1ad435f867507e21d5c3d19215182219a413d830b08922c5a13dc62f1546182418f8bfc80a3324c2c283f90eae1e8c028860704f648bc317427b992601442c9827a8e77119c8f5459381de181c2c283f90ea21de40928593095109ee64980ef0a86151c5c6873b0f22322433484eb182209ec54e47918e76324c31580ef0a86151c64484eb16091cee5c68c9300a2181c63b858507f21d5c3d1875b0de218b4317873b0f212c5e17d80ef03120c049004791971a323458b8c93202a30443c883c10e912c5e35a85430d7e45ba3c8c46d08ce2d9c634809701920efc3a4c3d718551cee2a2854909ee1474634923923d611ac2dd844f17ca2d9c049922d0191014663b8c930b0a0fe43ab87a30ea21cc43ad80ef162e1ad42a185470a761afc2a28c8107de3f7c5fe860900a22e3409784bb096e322433a8c8d0ac61cec316862f0a3a0bec4e8923517751cee6468c930c1203bc275873b05f642f239dc5430a8e18c454e851d02ca272a028c6090dfe16141f183070f6e048c318862f047a06f48f182e305c2147427d83bb02da1e443ca873b0e921bb48988051216531de07786b50a861afc2a28c890cea2c1c2a185470a8a13ac57f459389d63222251c05b1fd511261018c2a81df311c644859309462d9c2248c6901de47bc11b8547045a151463b8b8d035e00dc86c83ef1fbe12e45fe8c8d024611643a7875b0dfe487c0a250d98b0e320426184cd08da315c02d918d1fd531de2518b6721b203ba2c9c4a316ce150c2a28c77191a11b42c982050a711b6e36d87568b27324c623858509462d9c2a38545171a487c26283ef0b25487e17d922098ef311c28b84a316ce112463480ef08b231dc86cc15f244131de6238c930a8e15145c684c7006e3eac1f78fdf0eb62ff437f8123060e0512251c4a3188e00d42248c6918ee323422e85470a8a436464083ef1fbe12f45fe8b8d0246487a86cc0ef18ee311c01a844918d2323422e91ef046e151c35f854909ee43640af8c89099a315c82483f30ea21de48df8bfd1ee2185c1b083831ff931de6238c7705f612fc2c380ef23de08dc11684b9190232240d881af099a315c02d8feb0ad60e2431e4c77897e2e340198c77097232040929223a42e0512251d22309463232912c45b07f14056185922489474054649844918d2025c07791ef0d6a150c35f854502be057425d8c471902322433a845b006a16141fc8751247a128c91f8b070a8615143158b08a47f150c2a28a9ea47b15242a391ef099a315c8248bd304b2112463483e70daa011c7f5855f1f062eea80acc930a8e15145c6803318ee48f41f78fdf202a2ff4623812323923eaa91ecc93171a) (ReplayFast.packedGroup 6 0x5c446e8bab173e2e6c1fc83d70ea21d6c3a98b990dae1bac36c8293234601c45d1804d20922e4246ec0510d6a1afc2a291ed1f2a47c46168c29065619dc600866711b92dce8718f4e96e3438c1fc4b15804205a2589c67d1ff91a1e2488a608c5b04b40b443ff88e60ffa2adc3b3238113e687183f689570fe4224d0e5019110ce224875285b7160c1fc406986623e1a006c2db00d2003407386410d0e01440b884bb175e10cc10383d7097e2e645df84ab154a181c82a82fb06020f3c1cb8b9688671a1c25d8baf00a205c45cd84bf0ab62efc3ab86070f4610cc31783bf0c5910ce3328bb284bb06a4043400d85b60144073800d02e3160c2c08b9f1fc6312a073c02b006a407c5cf400d85b61a1c006846108b6316a006c06905b62c4c3ad84330ea21a1c3ab87a30ef2014432086f1097e0f8c25d85170a762e5c5df8baf162a2e9c12e81270c1e46fc04b84f9001a12a406480c701ce05c411f86df17661c0c33281eb060a18ba597c5bd05512c4e3cf855b186a115c61c479f87f21a1e5cf86418086407a2add22507f2118462d44ab8a8e15245cf8bbf175e2e9c5ca83e30b0600d4303922504b616d43a8855d094316442c78475972241245d14433897e014435a85430d7e19d421991f1177e2ecc3328a66886748ac17d831f062a2e7c5df8baf154a160c01a860720a90b6e0288b81012e0b6c5bd8583006a116c1fc87510dae3e5c5c2847307fe10c45b885b516e60b0487f801107cf407c5b742db96f62e0422d803500a2160c1fc8b7d0a92151c8248b7105b61d4c36c875b0de21d447cb809716ce10cc2d585f707ce10c42d985cf0b122dba219c29116de47cc58d43e7970a2de405982390a8608b424880c5018e0f0c5b78ae31226407c040811c85b72e0422d803500a2160c1fc87511f2e1d645be806905b615242a3904916e2096404b83e716ce10cc38484310d0e0ebc3a986d90eb61bc422d80350b06025c5b38b130a2e150c2a3853b170a11d425585ad0b561b1c32084910f3e1c3c062874d0fa606f427d869f09422c12255c28f165d10ce22d803500a2160c1fc87530ee20b6c5be85430a9216d42158b7308662e1424b89c901762982219c5470a9214dc8eb855f238d0b6e5bd8051171215242a38b7d20922dc404b8b670b0600d422d83f90ea21d4c7cb87790db210cc8ee855b0b662ddc16d8b8f0b0e12e45c384ab024e471c5ba856b062e18f45c6c65d24110b6e0288b890d6a150c35f85450c4a199433a8b0680d301a416d84c896cf151c2a485910b1e2dc48248b7c965f2ddc8fb8b6e954b2a94333866518192a96645866b18251f5e03580c48f4b151c2a485910b1e19fe5e3904918610b6e33f806900a21ad435f86750fae30d46258c3f0cca0b6c5b38bc70f4a164412c86650b020f9c27b8c3b153e2a943028563165d2d9e6258c3f0cca16041f385470a8a15248248c310b1e1e9427b8c3b07de3f7c54f8bed154a18142b1825d165f15743de862f05f641ec5cf47a58a86151458342db80a2312c61f8665012e0f9c35f86b50cea150c2a38549165600b416d8bc72092108457042db987e312c33285810a8e151412c8591052201342d687a50f521ccc36a87a3239a13041f78fdf153e2fb430282db0c5d1f5e034867f00a2160c01a92270ea21b5c5b387d70cce19946068b2f171a2cdc148804d23322eee0858c70971b2ecc01d8f88965f01442a38549179e412420d8b8b179e31845a48b3723a211cc63847d7806a160c91387530db22cbc3eb4b8b8a8e15245e7904918a52d9e0288b670b22163c58b4b6780a2322c01a8583244e1d4c36c87d70cd6304c2608a9f0ac63f945df4b49807606a459dc05901192cbe2c185590b22163c58b80350a8e152491387570f4618b434b8b2f209230648f68ba2965f2f148f68b90962f151c2a48bd520923162552c5430a9210ac57c4a9f8a8e15145a447d78fae13024d3c12d05ed1f5e2a38545025e12dc2b885630b06482233fc06900a2151c2a28c8f0b02269c621867f18fa0fbc7ef812f17f6321c25b86090cca158c82a82fb0fae2eda33fc0690cfd269e01a8c428edb2f448248c548e9316f42e7406981660144116823300d22e2c5c0820d08ba025c3b689a716f6160c01a92270ea21d6c37880c903d21d245bc49a796de18e4199832d16f22ddc0f48b890cd6269a3b6c069153e1db42c3826916dd2a7e2c38b79055a2dcc5b782690b7a161c35d823306420ea480082a88edb0ccc5b7475d89ee46fa3a4c7791f2e11741e78749170e13dc8d291bf0b6a2dd41cb8b728e93161c35d8547046615141f78fdf0c2a0eb45bd8ffd04c616f42c1803507f219742be85cf0ea616342fb84498db216a219bc58b01df0ccc7c1406980a212f403480ef012a096c19b8c8718fa319462183e90b6a160c01a845b07f21d443ad8779089209e45fd81270c1e12a4006855d099a011c2c68feb18a9112635d8233075647b45db433780a212f403480ef012a096c0598233047202c435d833718ba318461a8583006a11941fc87510eb61de43a4855b0eba2fcc22482788ebb12f462e83e918c2150c2a38549024e46fc254800d099a011c6268feb07d641242b78bcb009a2cbc01d802908de054c4e3851d15dd1d263bc83e9012a096c3a4827917e6049c30784a9001a157426680470b1a)) (q (ReplayFast.packedGroup 6 0x160c1fb875b0dfe04f45e485430a8e15142668bcd07de3f7c5e084c90246185425b801300361e4c5908bd5206a0bec9198b9097ab34d409f863915212c860918141031206540468b208f27145c09e8543045a08cc3c94bc982e62e2e1fd841a96cf008400980d896a700dc5894b47978245d45ea4793968e0834388c1e5137d0bce35d823300b20d2c8e782850ad60bcc1eb82c1075512862c5870c850300bc8c1417382e6160c33f417389421c4423a8171005e151c2a4867f07c61f2c3ad86ff179241240b9879316a6162c25c8b8b17a206541404b5382e61e4c33f83e309421c443e587570f462f7458b41738cfe0f8c25087110f961d5c3d1847502e22d9c5ef8b5317c22c5c8ba817297c319fc250871108ea05c45b38b8b032a40d417d8be097bf11d45ef832117c3433c23a4bdf893e11d40b8813d098905ce1f187cb0ea21de43988307236640d40c5817297bb11d40b885470a8a0fbc7ef8b5322ea2e2a140cb67206a050417d81e51ffe0a025e4c4a10e2211d40b8813d046e150c1168b8b170f06bc2108785832a25aa23ac5470a9211d233fc5470a9219fa0b9c60f05c212a40b986470f092d9e0928123170e1e4c3108b5289432d9c2504bc38abe15a42e74b878a8e151408f8125096e1e4a5b3c5470a9241248f98b90965b04f413c4b1382e22e42250c4a1174523761a58f74894312842af870d807a3e12250c4a309422d4c915870d0f261b845d1817124322c5c18686671862181c2c190568b4704948ad44a189462f2402c82370d7e0b5c250835f051512862518bc9204612845d187a5162e0c1c3d28b170b02168a3d2c32d22a5168e5e486090b461cc43de91671715169601c8117011512865e4800d11ae237414043238b1a16442c785a50e22128c5e4832311ae12845a98bc30dc2106c5a444a18b1a16442c785a50e22128417d870d0dc21e945898b168e1b128c59643238b22163c2d2871109420bec2c6832320f6454c2b18b17061a0c1c3708b8716a5169625082fb0b1e16442c68237045a019c5b3870d0526169419186e102e204f40ca81af17ba3fac5e4842105160e044b74bdd82e204f42a38545001e006c7c185630b162f5e25b84c48e1b16342c8858f17ae1c345e44bd796ce0c8c2a485472092019c11b822d02e204f40ca81af084224a25e1c4a105fe2f0a5c3cbc906960bd400d91ce96cf163c2c88b8a96a7151c2a48b868f4b12841868bc28943163c2c884a11715168e1a1834b17de048c17044a18b1e16442508b170f4a168c5e14b2d979201648e745a38cca15542ac90568943163c2c885550ab216342a3854509421e4c1f78fdf097a18545b387a5096e00dc08f801b07ee40d47f58751032a2f245968bef0e62168a43ac6e50df1168e8fc902289432d4c2aa85590f4a128425f8b67024a00dc81a83f70ea21d6c3bc86ff0952051c27581d90b460cb419145a38b1a150c2a2887510ee2a8c31b86330afa14e45eb85a30b922a825ebc54313e9128624f84c3027a12825a9cb53178705c41914b8797de41245e04b53846e08b409e81b10b1e16445c586e1032e1afc35a867d0cd6150c4c347938a8e15245e6904918a11d9601c808c8ebb0c8483d47118a8e1524596904916411c362a38549082247147f546e18a8e15246029049178512860b8832300a10a062a3854916a509f646b8315025a48ac13c8171001a01442a18545168a2efc5d7803f22e22e9c19182810b7a028c88f82a9056a0e5c5cd8793172209f40b48205176e13dc34b8b0884fb0c8c2c081a917662c7c3328291009a16b4388827c8647151c2a484a0850315148b88ba7172a16d412d858124562ebc30383e9007e0c54096855d0e121c343a887650dc20a04101816903522c7c3e58b9e850315148b88ba7007e0c5409686bb04660eac88782f706860d2c2b58b91050209fc1488b1f0352045c043805b17460ffc5d54281808e014c7f58ba284f3235c0b8800d00a2151425e8baf168a45c425f8ba7173e2edc2c1845907e21d4439987790eba2e5c13c8f7117ae0d2c5c8859105021aec119911f07ae0eaa140cf7106962e441a1832304ca0ad48098281163e011c0d4811720562e1a5ebc8d706462c4e30b86b50d7e2c4a5e5c00d07cd2f162a3854923cd2e2608b8086970f00fc35d823704661afc09682791ee200a41b080a303520eac10181689683150c2a38b19a40e253a46ec1a9022e40ea46bc17116dd1e7e2a28549014a113a1f3cb1916a105c60068641205e2d02073c0431f0900362a28549001a48e42dd844f00220f9c0738171203e2e520b8c8d70a8a15242dd844f0032024c00891eb08a21cec028817105b61d6c3ab86f10f1a23748c080c5055a076480f91eb08a20b6c3ab878d0b0615142a485bb089e00840088b1f17361e7c1eb816917320bec18d8335172e2efc304866720a92376083901f163e021c3cfc189176606a4279866b173105c62288b9f188647b460b82ad03d2458c378875b08a201440b8879e91af47ac228873b0166014411c822d0466019c08e88dd0de21d6c16d8b9f188630e48f6810b182e084415681e911ad23762a285490b76113c04991eb08a21cec46e810b175631cc8f68c2116fb0ab40f480c891bb02cc8f58239045a019c08e85450a9216ec22780930022114439d80510a8e460406282ad03b2) (ReplayFast.packedGroup 6 0xa6415d50b3a16617f293bc1951bb949d606680d31efd49ce1148235023949c618d84c889ab190c26a526f87d61072383c13909891a7e383869ea233446429c5267839e499a78cc45b1e3146fe2cb91be98d30bd42bb8f7c872708bc11a80b11ef9086e634821b072542c605e90a08f4302f42478d828e830b643d08741191d014e029827e9eef3ddc85845298a52426a7afc6ff0f5929ee07580e914f53c8e79086651e453d7678e8f5f0cce3d7292ac2e524aa0ea25ebc52b17ad486e35e921b188d49b62758a7ca4d704bc2605269876a26e26fecd171bfa3c72904c6b90d7a4822889d113161d499e25a8514a4cb185c17a526381f212126fec1931bf949866358a529dd73c346ee83071dd548869139220a4bf1914559525d837a06ec564525b8a3e147457552598142027c11d405f80be10522e0c5c1054d495e055823aa4ab08bc1af4f658cce3d92929c52b0a193dde7bb9070a4a31704152522f8a5a48ba927c517098d49368e3841aa49715ac2b885f4a04f0e9c81383a8895f12bc2725249896610dc2865247807e05a2922c5b70b9d490e06a92418a6e084a91fc26104ca0d723a3cc8f077606ec3a3523d8b6e174290dc4032435311e2f78c46a45f12cc62e522d8a624332914c4e509c2060c20a522787de0fac270485790aa215c2be52258c421312910c5d709cd487e16b8622a43b12bc805521b895e138290cc24f0aa54856082823aa41f029c15352098a2a08bc27452078d0606f434e87078e0e07aa901d13903761c2e3a0870aa4030e5c15251f994ee123c53d51ef817a268a8f5c2e51f61478e0c28362a3bb06a421251d18d661af433a51cd870219da8e2c3c705f20cf28e1c5310a95135e32184d6a3830e7411d51bf880617d28d9c18506c146b61148fa4a26344c45335167826a459a878c1bd21e240928d3d0e307e14696030828aa33b0e24047510f8142443a8c1c7e706c51eee494813f13291c9639287baa2f307541d6516f80ca0a227eecfdd00ed4436030910ca2cf0e6417b51638a5612b42605161854e457e0088019011917fe322816d0bfd456e0079160a27b3a6c1808e4093b30ddc4ec513189d6298a887c1f501b144361a8828aa1f30dc41bc89daa1bf04b417a50d993b6278c1b889228413082406f50d39f2205a285ec15f068142de01890b69ff73fec7d550b780e23f741fa446988d23f4a859c7c90f6542a609882f4a14700dc3048f9ea0b3016c20a50578c12048c17140c9a3be0fe2005c147001603225c3c123170d415600c82a6a04f02ac1534735861a1cd280ac581234d2df604a8b7ca02700dc912406d851a01b2808c6932145376e1148ddaa003124c85b47d187721f427ffc11722353fae2c385ce9fbf00d49124f958b0641827c4c59123b93e161ea91789a6b14dc854426d84be09b2649c2912399323e1dd913c8f970f8c3e54c8d827a05c25e9c79317a5322e2c183f4991316141fb4c8789fe1132640c24521bd31de07e848498d719648864c698c8a0d1a62ec1cb0a21315e031841298ab017c11d4c539b6e0c0c7224c51a0420a2c0bb90589023186c17b480f901e20442be4c4d8a7e2c0a188c2d90621311e2f5857c9857149c8694c298d721c52610c0ad0a06113260cc0a3055130462a290f897fb091c1f04bf38c7219ea5f2cc6b24722f9a5c3c60905c12d6e1838b9684f709ec13c4b478c1e049c8d644a98ef212a2179c4cd22b909ee5c3817307f62d1c5ad841b04f648ac90c82f3024a2eba5f0c31705e90bce2c1813d0f2640d417d82370a8608b4179427b96b62d1c5c3858317c240d417d915304f52f8608f8bd517bd09ee0b983fb17c2106c5ad8793168e01645c38583006e0fdc3a987710eae1e343a887790a862eac5cb812304f612e45ea8bb70026117c04584f31426041c2d3849c97c32d6c5a38b870b062f845fc8123206a0bec8a98bb297c32d1c90c8bb285e70bcc0d8896a84f72ebc266827a97bf04940918bf68d5313ec35486de97bb0dfc0d84bd58a8e15145afc615096d2d6e3c98b4702e60fec2a3854503122d6c30a84b7002601648af4b5b968e2e1c2c1803707ee1d4c36c8b5b16be0c8c2d485ab06f230343d28bb296bf2d6c0c4813d09862d1c5c38583006e0fdc3a88f970bee1e4c0b98b1316be31c423085870e76173c63085b323392d6e0c48b47170e05cc3c983fb0a862f745ef84cd18fa2c4c5ad841b18da11845ea8ad70a6e26fa5efc17307f6150c2a3841b15b52f7609e8b898a2e130a5a3c13d17ba2d1c28b84c30a8e151430a84b700262f7c59b8193181a2e245d94bdf8a8a18542a384b70026065c0ca8b2517122c7a5a3cbdd168e12e4643819516712d1e5ee817307f610842a1854717be06545a38b3297bf2cdc0c98c0d178e2eca5eec13d045a08dc0d7817307f610842a1896a970f05cc1fd82370a8608b461f8bdd027a2f7c5c38b2a97bf12845cf4bdd82e22e7a5e7c6170c792f367fc81469793162c19982688f8f161c3a4477f8efe1f1a5e3c58b065a09a25e0c5871ffa2e462b885ce962700e45894b898b160cb47c14b53976e079c5cd4b21972e0c0c5cd4b1380b22e223c9cbcf178e2c4c5a98583179205cc2a1854707ee1d5c3d1879317a22c845e68b47899a2b6a590c5470a8a0fbc7ef84b9168d1e4e5e485430a8e2b6c28b8b5302e6)))) (q (q (q (ReplayFast.packedGroup 6 0x1af43cbc23509d11e2e24184850d7243b23c3c50d0a1e1ae487a477b83aa42923bacc3308be318a3b9c45308aa31023b3cc6708a631123b1d20909051d7e345868f0af9148e2f38714893703e424444358d7a11ec274442f80b6140a1fec03507f104a61609106812304a42288b3d0b02150429e83fd08da11ac264803f012230f462f8c8507e24bbc3a88757020e3e5c3cc842f0a46024c8d540918b02150497b877b186631043c3878b1f2e1dcc3cb8435092e2c745ed810701210ff60948451167a16043b1849b0ebe0ff23b1c12908a22cf42c08763187a2d74977810b166a47cc5d84763825216ec2288b3d013215043bd878b0ee6481424a43fd88a2160429e846f0a5614c424d92f707fa2b745da8c2e893730f45ae849b18bd02460ec80908ebf1d8c3bd45298b7615f2243c32504cd04a60948486893700d4624876707f104a659e80990936118422f845315a645ac63185d50ebe14a40948c1a8a53150429482088ebf1dd43c6877b0ebd04a62c087bf15aa04a462f4ad5806e2e948908b7e8f7f16045f88609060a317c332877b0c5e1e263c487be95a745ac5aa476f8c021b023afc5bb18bd126e59e85810a82174c2fb92ea890f121c3af8b4f0132126c3b78f97175a31245d0449b8132126c0858b2923e62e7224dc5410936125c2fb84570ba216ec619475f81322b4c3af85d4886b150429e809b0b6a10d23afc5410a7a16cc2dc85bb0b7a30cc5ed809b086a1da43af877107fa30bc56a80df1773045c2124ad595aa30ca5dac5410a7a14fc57f840315ed2b562a085d30bee125424d8455020e31041048c1521ae2b542018a6115f60ee45614ad58a7e2b1c53183b916092b4e04c85410a7a17542d985bb0b7a30cc5ed809b086a1da43b890930a82037c294c1072316126a243cb9d090e40bc5a744878132121c5d68ad6890f150429e85d50b7216dc2dd8c3308ae2b4c56a84870a5226f25d6c457174345ac6194b6d861a40525a1c6c925911ea63c687a8963b14f4291477b8a7e476204cc0990b122e72234c0a5022b00fc06e4099967a2ee404c8589022a117c5da41298a7e199497a83f6822b15fc08a409997722cf42bf809908c2045697b8589176102665dc8b3d0afe2d0c04c906f094a00ac01880370ef61df43af875707fa0fc422884530b12159c2b285610a762c745b68ba1174a016c10280a508d200a4094811481332cf45dc8b430ac215fc2c48bad01322e942298bb125ef14fc33283f125eb47fc2764b438b122d0a975d2eb092931262a0853d18914bce201841aa5e30ad416a4bb98b122ee2837c3f720de1292977c54125db125c975c75507e1140e01e808c822b00e47e8847d014a140c11d811501b51296303853d0a7e12923b1c78d0ec5324604f80a50e290ff62a0853f07f9312604b842e967b2cf46244bbd825e00a259ecb3d17792da63aa8496967b2da48f98b3c96d31504975902f16d2118424b87710ea6322c64852eb821640bc5b452e98b22324c1b885aca03b01e480e4071805a01c28cbc591009a1d448cb8733222d153e365854e9fcf179c7f390fea5cf124454d5173a2e62b5a972d25105561c52971c64f0d81019603292e28a9b093c2a651ef817e47ba971c59f08294b86482806b12e14b7e32a84e6a5bb0fbc2589046a5b726540358918a5b3280c96bc06b12b9283630e86190d81259632886c10c3a13a247cc96511f201ac506449d893a1d563b98754a5ab184c30886c0a4931a2c92452d382a6058c82352d182a2058482342bf81e20afa606cc0d04754b3e32586490af94b362de8c18a597190c275866ea593193433a52c788062454962c2350911135e0b784eb09ad4b0e1e68bfc80ef100c89240758c9a139a000c077000201d2919c33324654b062cd86c0a57f1b2c2a84b5f89922d7c26152bd8ae615942e74c6984ca05d40bc8c68a577016c04550f1847e0f0c05d90f0a57316e42e75183830a31ac7d391072305052613d80508287093c1a440038292000c0a1406d805e01b2257c651095d400e1909002a45f00c4644521d8d1648ba8d9c651243945be32c91b2a20f167c8b75101a20e4402855d10721554ade2d38adea56b3a8c1478e16a26344c449c4e19851e3862959c46508be35d2958c01300360232957c015003a0232956c1a304754aae5178a2709d624b2524d01708dd28e6524827314714aa602c92929b2f11646cb52a79a8a078c6d94d499a96114c6a452a59a760ab470452a38b0a0fc294cc0371b6926d613989b499ab4a6466a45998b320a1a655c609006a3e7a64cccab051e3262950c15f03653ac667e8eb105223c2a8bec09b22f9389671282ad1a894a7e64b929d855a331294dcd53052234ea94ccea70522386294bc5851d55384e74882911c254a561a0834b067d330e94a8cd719860a3c6645295a52a0a4c1468e1aa52b38341488e5ca5271664144529180623e7a947c6071f3d4a3673e8e1105223332945c6070c614a266658e6f0522383a7b5c15f035d3b1e7b58ad69d6b3ad4149828d1d8d3ad679082911d6933fe7908eb5052233fa941d28319a14a1e75b8f2705223402942ce3305223822941ce99052238526dbcdb703263962071c47b01c54a067be81b49fbb0fd40188fdca4ff00dc7cf527d8e8a1cac8604f6b9ed62b7a92fc64324bd49ee2738a52a4f3) (ReplayFast.packedGroup 6 0x2b0c014803b0102130c48485170a562b9c8588afa833b14fc2a0809915ea110c29e8af7033a12bc25684a5116222bc22084090ebe024410fc4b30a2906762a080990a7e2bd4221853d15ee12b47d38ab1043e129445888af088210243af81ed1392024431286a704320884352822f0a22145428b842515f6019c34c87d90e02067409f8a9b0c6a12ca221c54101322b62220c5410132106c56c421f86da28920f6c0990a8214f457b852d012202642a0853d15ee2d940e584a5116222bc0f6918d043d07b60f6853f0a82026457a88af0a7a2bdc0e584410886091c1084443839607ec69a91008883091c10641ed8a820264048853d15ee2d940e581ed094a150404c88b1115e14f457b809115ce1dcc10f85691fa61dd210fc75f0966144a0f6c0990a8214f457b81cb0a7e2bd423584ad0a1d0266252821f0d6207b4913847f0132110c27484410d661abc2568b4f08f507b623f821f0a3e129410f81ed08fe2d7487b451f8a5643ea274c47f1856087c36780910a4a1ed487b447f843e14f429f8fe915fe110c56e4441843e1b4c23f853d043e1ac435980910c2a14fc57f84e9088111fe10f86af0d66024430a847b086e15c404886d10f1511ee2418b290e2911063cb8488843f02447f4821f08821854308847b0f7e100c56a8b5509c911ee04884410c2a087c29d92d508f62c72220c0910b0e087c23f851f1fd214ec22084ad163a100c44c451f87de0fb41f587628883311c04c8b9d0ebe15f422087150c461b0223fc47f043e3fa4048853d097213a458e447f843e3fa4048853d0a7611fc45f851f0a52103423d92d5096514a67f4847f0a7a106c56e451f9fd214f423f88bf1182087c04884a50a3e1efc2418615188d147e7f4847f0a7a087c274c40315b911fe10f847f095a1e1a23fc21f1fd2147c118847f221213a228fc4370882087c04885290a3e184c2b786ab8ace17522b7c4b30121147e10f80910a7612b4288822f086a4b542c3821f0912100c294844107da3fa459a421f9fd214fc58281ed1fd214fc45a88b70a7a2bfc048821f1602147c2b79249086e161c62390f50d5515be7f4853f043e2c045748493121603e42b78fe90a7e087c29e8aff01221ed6220878b8b0e173228fc53d0a7e2bfc2f7851f086e2ba42498adb1216101424d451f8a7a14fc57f87b50f15087e0f68fe90a7e22d445b853d15fe02442c3821f139648740e586ab14c6147c2b4809114fb161c2ea4a638bce14fc11587b509111d9e1c08bfc8d571d7c2be84410a25147e69a90aa843f02442c381ed1fd214fc0ec821f0d56147c3b383ce8a3f14fc45a88b70a7a2bfc613851f15d23de421b82310f16144c3af87b5880a2b6a3b3c1d90a7e0ccc531876715d20b4c28f80c301be2d823b3c53f14c62b1c29e8aff21123de453e80fd05320a8c5c946ab8a7e02447f4853d15fe179c3da858703da22d445b907f210211048c7857c83db3fa429f853d15fe14b458289cb03da087e1e18a6283db02447f4853f0a7a2bfc29686ab139614ac5748b050a2e1894353821f0d4a1a743ee870503da242c07c87668f6b14ec96a46ab9fd214fc29e8aff0a562ba458280910a2e189435386a51602124c34c890b0fb603e43da856f144e1aac62686371f9d1aae35586a50b4e17f25b2c6130c2a317259ec1d50d260ea248ac389049a0f823b3c5e70e2a161c233916a8d172b5c47f849315bd188e35b84db165113a611a853b0d8213a41f5840d0806024444c85870ebd13a62748507090515be38a84a50bce48f2294c5ef081a1222259c3ed0b0e14a2252c5870121110e35986b1258d02662b5856f081a2e72048cfe916ca129448a8099167a14fc04884b307d6100c2038405116a1d7c26084c51652145c296813d160a272c3458441088615f43b38623259e2c0c3158a9d02ce44b23b3c53f116a04f4353821f04321a94096802902ce2a741e0869e8d1714fc45a82190ef61c5456386bd188e487c3a344b381222d9448a84b3088631da259c915013212945b2841d0a7e2c7445b88b5098a1d9c34584c10a562ba401d84b309123f0435e8b010c46124c09690e1121512ce01d853f116a22dc25947678076311c2418489088612ce07c8101223a021a048cb65094a245404c853b0a7e0fbc048841d095a22d425a84b3188e120c24484430a1213fc11590dd099102461f78b65094a245404880990a7e100c20288b50ebe12cc623857d08821c5411885130a561d9c5744b7f839e00a25b2c5410a7e2bd448a8091095a13042958ae7188a1d9c230918916c912962a084a515b110f621e9252894b245425284ad16fd2e7662384830912110411a92df0af92dfe29f8ada96bb11042ea44a58a7e129456d4b55845e08d46148514894b245458e84a50d7a1ae423d914d09c9129648a8b55046a1c54221817f163a103c1f58091167a31fc252877d0eae024459e8c45113216141fb802b00512d5658e840d07d6245404c84e50d6e19445948715169f110459ac8990af92ca6118847d0a292c7627184e1046a1af424449158a7a3fa445f854115ee14fc57f88c1122a026458e8bb524364b142714b1d9fd22b5629e8adc922b3fa429e8add0a7a22fc2a08af70a7e2bfc1f78099176a486c2418489046a02a448a8ad38b76113248ad2df122a1af43288483087215f23dfc483090a)) (q (ReplayFast.packedGroup 6 0x57c193831b027a0fac1f683ef026e2f8c2698835100a209c1b888331dda35a477785310d53116c41644d397c61aa463e84d31dea35a430380351f3e199477944d3878e134c3348e4a8d532f8c7768efd0cd20f1c269c819119a224411e874689a3009c00b816917e221c2078c3af0aee009c00b83ed07de321418d862d10460bdc3bd88730f1e06f429f813d10d649bc04287f1047e03c40f5870309a61b7c26886a88f1f0f54619885a8d530fac1f78e8489a71e3c29f84cd09a61aa2642c3eb18fa133471e4c7f87d60fbc77d84cd1df11e1e819821f8aee009c2b284bf18fe18f410f82f50702193c2b2857323c2173a10fc787043d31fe194831d043d1e1e2bb856507de0ca431e8be310e231fc2668e42843f38ec63e821f1b5a0fb471b8d3f1c7e168c7fc878698ff0fac71e4c7d87de390a63bcd4f055a38ba639c5370ba9319e11986c098cb15dc2b2863c913b0fac20d889c98c7081c0b4471b8c9e0d7214dc127071e0b8c38d829a98bf057c262486f83920e92078c0eb01e221bc5e6885a98bb15942b985d498933ea428640f181d203c43f88c4910dd313638c829a9083042c696457b989a49bc631857b18ca317c4208ec9051a31747514c5f90820a4c1488eb718be385a632d26f1082337c68f828f19a6317c6804c6398c641146694c63989a41141bd926f1cb221041498ea298bf15947f2832d206531762b283ef1e4e3f9419684c4989b49bc6268cd3189a210461990431c2e0a447514c4d8aca005c7c1485f8bb6176442f8bcd113d165635b86af0cf1014e2ca805298930fac1f69262899f133c27d42238772088a622c3eb07da2ef2607cc0f1195310e1a9828a9883089c1f04c3d82b2130a5fdc5770aca0fbc2618bfb098130ce16892bc985f40ac9374c29804e005c1f784c3098218e40b44c27870e3fc260dcea91c8e0c0472d4c15918222341dd9206981f20cc28e88c097f7059431e4bf187d60fbc0bd84e297c719349134bdb877641c25e8c3eb08352f362f983eb07da040c2454bbd8bce120a5dbc1031f3511062c28440976b07140a8820e9763091c1e6820e87070e0c868492193ae0de44904bad975a36ec1828dac975b0c0c1878e4a974b119c38a4ba187763dda5cec17906fe0d842cd865922d12e4e1bf8d0c8433280c10c8a1896ff166c326916896e7140434a4b658b6e16e436047b5a4b2485230ac5bb16c6161c30a87b509850d5e1ab91c096c712d45b0c467099109261028248827322bc09c8fa696bb1af4359867c888b03f42224b559d46199c7524b4f8d9a1aaa4fbca3306ee27da59cc4b109890a9e15382a30b8a0ea259ac59b0c9a10621fec46107f92ca61019246963b00d48734b01883215a42274af78cca3b0a574c53909fe1312573d2670a712b6e235918895b336e41818e4895ab0fac20491b30af92b0e2478a24956300dc1fc4a9b8b0616440644a639cba199472f46158c2a12ca222c4450e2924560918bcc9217094c0a180869213193433e48bfa0be000a45ac9dd11d201ac49b48af8cb2478a348cb7319151a2634883ac876b0ed416c8689226e440a44cc32d06423ec243ac04d10e9110e221904890eb0a348b6480da3de23a22e3c0af0b8e0a9a405c6cd12291fe615180fd25c91efe803863c8f6b119c2ea479f82924b523cbc54721851e2e30d82f8896b132464384c4839f073c25a850e8f0f116c1f94775858e0a2226fc4df08310e661cc82f88ee700ec5de472987a605b4376471f8e3e1ca2392c2af0e4a17f23b6c58323311d9e14382850ad2415210cc3b504311d8e366876688d311ac23447398546029c92b470186f645ba355c3810c9e19f2353c6a715460de44f946a786e60ddc51046a5901a202c01446998d3241ac745469988ae118473a46238d7a4aa41b046138aea1aaa308c5cd1ae235d42298d728b9b173478884571e1d17362308f188adf118401a83f90a53439406244a58b2611ba23fc583252d11ee2b985650b99110e7d38f7a85cf31ac883916e84430b9c1ad40b7a18e082a020cbb7008247cc59c4041976e05c4017847b044201446398c4307c612942c18c8b0ea21d6c3a986d70dd61b6405b91a3008205cc04982590da902de62180b7176e05c4017847b00a231cc1488fcd02e61584221879f18c901060288c43094a322c3a986d90eb61bac3a887330dae160c5db80b7008205c4017847b191a31cc1168233216e468c039810702e64ba406c8c0f07ae083a05bcc7316c6042c1168067047204741198bb7191a08340b8802f08f6088402885470a92310c1f184a50b06322c85b87510eb60a443788bd108fe412420f87f911b202dc36a44a598e611842528b628a3f47cc08e451390ea01ca274c5430a8e152457a44a58a8a152422884531fb2319223fc0c72302025c5f1923918c90fd687383f488f7151c2a4804d009e1db2221c45308e60b6c7de83e488833f7c829928a844304940918bfb245631f210fc0371b59086e1eb8e3884330dac16c86850d8618ac10c87d30d35086639c873f0435067631b86330af9026618e8fb081233fa425280990a8214f457b88b1115e14fc57a8441088610243af840b012212b4212819d12f246cc041821f03db074c5bf419d8a7e150404c8af5088614f457b84ad0882102c0f689c9116222bc10c86a5084a06740e981d5039e) (ReplayFast.packedGroup 6 0x36c89d88b681b7009406d8c2901d613ac44e40eb97a2202206dc02517f6009483a86aa804b1aac075821f21aa009400b853101b5087e1a3821e81b714cc06d421f843e14cc29880eb004a005c12980da843f14cc10f85311151087e14e821f01d613ac2988027003e009400b80db0d4a1cf4449429d89fa14cc44d83eb083a0a7407580251f750a7627e81d90a6a0a7227ec3eb07de138c11492270d6203ac0128fa511363ffc20e429b8c1e0a6a268c2430416122e11781b081d74114075447b89e647fc1f9442987de13f2075c0eb0d550e0e1ea8c3310c903c62ec85db11622f3443240eb97a203ac298889281d703ac1a3921901e10d1e228847a81e3122c07885311126149486a8c45112e0e0c44a87fb085202f41a3448b8a6211ea1a3c3eb07da0fbc6ca84cd1b3103c61f590d50e0503ae10f80f101d61aa41a3429d8a6e20ca075c6ab17e2009c00f8025002e03ac29886a481d70a74298823d07d6489c35e83ed07de138c11a848b045e1adc28a83d304521ac45f188a91146227c455853d037a1b0c341855320fa229c3fe885f01d617fa078c3eb043e489c1f683ef09c608bc35b851501e21144268863f0ad91346268821e8adb0fac1f784e3045e489c35b829d17c60b5c2bb8565106615b431e8877098a0b6410383a9111915b6114822f09a70f3489543838a6620aa10fcfe9116d050e0af8385067103c60a1821f0706087c26980f1068f20cc29b88a481e303c410f84d3068e20cc34e85770aca15cc2b688c711961b7c43b83bf10ad1b7e0b2863920651a762bb85650cba13ac40b81590486082c819822f0c7a0e140d844d38a6214cc269880509d620d44158253185d13f631c8c5e843f3fa410f44fb8da641f210fc21f09fa03c427d87f10aee15942b9856d0186215a1a3c3470e32116c3c344fb8f1e06f427588170cba145c1f583ef11961b0c36f87190f0e00d41f9875b0dfe13ec25f815f10ee18ac7a084cd1e6913ee34185770aca40cc3fa86250c7a1a7417d87dd028a1d3409284fa8dbf15dc2b285730ada0f0c42b44fd828603c445b88bd0a62228427e87ff21aa11ea27ec4fd11724004619886089fb1b7c27e853111411b7e1e1885289fb31143d088ac843f050c07883ed0d56087c45d86cb0a62149445088bd11661b7c40788ad085213f46c088b9017a43543ff480f979a41f462288610ffe400445c46df8782309c438421f901e1aac0ec814301e23fc410f83c310b207642bb8027002e202c1c3838102d20bd436f81e30fe1087e2bb8027002e233440583870702206c43c816905ea087a407c6ab01e2009c00f8025002e0d1c38c878708b614c4454880f097e18e443687f5027e202c35247f587d60fbc3fa480f83b2009c00b83ef098a3fc4405838702d11fd66f284cd1bd51fc61f787f1099a35323f8c3eb1a8d1e1e1f583ef0f0d1e3e1f583ed07de23043bd852b111a229446583bb068e1c6422d87879e621334797473d810a49ba38cc3eb07de35fc2668d848e0740ac20e46ab87d6106c44d463f83b214e21a3c3eb07da0fbc79984cd1e6d050e07884d1244e18fc1f583ef026e2fc435884e30452050c0b5829d068e1cf411a83ed0d7a122c11786b70a2a205c46088b10d5620cc11e81bd18663e1443246ab8aee009c1f685372256229417a84291c7d1aa629885331059134691386b107d60fbc8d684e2853b0fac1f784e30452489c35881371106154c83e8fc70a6222143fa882710fa22248008c3310b9050e1b283e081e303c417d814317c62fc426885770aca1aa20a1c0f105f615dc2b281430cba0a74354c63d2065134e127855308f50a7607884bf02860a741eb857705f6009c17a84d30cd238da269c57705f6009c17a8ef50d520dac43f429d85f6005c103802702d212fc1bf84d3053a22f43158e5f06ea2112269c37f1866410c6864383916e14cc417414387ae050a10fc837117a04fc36f414381e20bec2bb80270aca15cc2b6821f09a6050c17a829d1176203c32786ab049a0e0a355c4bf228a22da14ec57705f6009c17a8565053a18f41ed86aa853b15dc17d802705ee0e5c1c69167004a005c1f784c502d231a414e8703099a3a82381c3eb1d110a76381801f0aca00942b983eb07da39cc7408ba31c4e351c2c2809708b616d47ef87510e323e5c14e917d056a11c42e7824d05a64852381c3ed07de133473c8e8d1a9a38b42c2845b1fbe1d447cb917d08e63a4a0a1cc8502851aa61f583ef1e06133477f4143917615cc2b6821f0aca15dc4078143116d134e29b8c5c843f03c417d85770aca15cc0c484d1206618f410f8c7305f6062426884d318fe1b7c09f86a90a6220ca36fc3eb07de37642668dd48d530fb40cb813f1ad21aa477744d389a604fc7f4883289a70fbc1f6857705f6009c17b877b0312134481985650c7a0bd43278625075e145c26988331182232c11e920723c21b1446144d385f6062426890330aee159431e802705ea193c29891e108f51346013801718c5087e07882fb0aee009c10f8b4f05e9087e078821f105e450445b421f83120bec013801703b204fc0b48dd106e62112078c21f0f0e081c28b80f109a20c9c26983af027a15cc2b6815f0aca15dc407882f0dbe19ec45d46df847a145c45b8525116622f40de86830d861a7a269c787043e081c28b80f109a2))) (q (q (ReplayFast.packedGroup 6 0x4400c80ab010e06ac956427f8072436a120d10718d5075607e81010dbd06fe0968b2881d7100414980ea82db0be417a831d23c904de0ea869323ca0ea42e382150ef502e601280b881d346d413f40b9909e03a409b883b038205b409b883b017220f441c87ed038206fc132802304c2098c00a81d9017603641e38385107e0a646b18d57068a3592074c807026e20ec0e080e902db0f3440f40e98fda09040b68839037e03a409b883b07aa0704011801503b202ec06c85e1078e480c41f4137826e0d94012826504c20fbc1bb8369109a1c6c41e43ef826e00941b2857907de0dac33d884c826f1e54012856d038206fc36883d7026e20e429a86468f2b008c00a80d9004a070412f87ed1072207c05d83d71a810fbe132826107dd191e12f82631c41184e121908d02b2122a2bcc5790c26191c3ca457985f615e47fe47a1853249f489c4795804a211a3bfc567035d14be29781cb0efd1e3e0318c548f0f1474878477f848a40a23b9ce71060e38e23b5c10100511d7e121822f0416032c06885668b63441c7ce80648b5f124447245558b6215542d7474d805e46ea2cbc5972581005e00b8772833b005c0ce4743802e1d7a0f6c01703d902de00b80b68e83005c969473f802e431a39ec017259d1cde00b92d08e6b005c853472f802e4a02393c01724e90e4e00b83928e3b005c6234719802e3202387c017227d1c1600b91428e07005c89946f5802e418a36fc017223917c600b85f08d9f005c6ed45e3802e43722ebc0170bc515f600b87e48ae7005c7bf4567802e3df229ec0170bad00a600b80288a4b005c2be42b996322a8a15ac54508ea2ecc5d38bab175e11cc579427588ce47a212bc61d0a0212da012c02504ae07040df82b507b20b542a9885484af00940e083db20fa21520abc527219902e6132826106fa3432012c275004a159c0df81c104be008c1318015078e055c29e80d9017209cc3f9887b104a0a6405d8d3c8173008c00a80250ace06fc0ab80d903820f1c12f826104c6382469d82990a4900960e083d70ace07041d781bf056a099412f802304ae09841318d0d04ea0b5466182b9004a3ffc1e485730fe6219c3f5888710f60a6405c8e328ae706fc139825f04c2098c7068e0906ce15ca012c26104be099468681bf04c622041398e0d1c1234ec1b387ef0ae602ec01288208acf1b2c00e825f0ace15d413080151986085c04346cb87ae0702356d28519891aae28884a48d5300d41f946a5851e0142351c64d23c11a8607c8ba48d3b0a348cb46478d96470a0abc38502ad0bbe0e682ee89bf166c26f4399826a0e622f5c177203908860be8220841311b410444458bd6111231fc091170518a60488c368c4f024459845ff812231d22fcc091180d17b60488ba88bc302445ab45df812231e22eec09118dd15ee00b82b5037e411a1e9c3d30bfd15de5eb84c88ae706fc434829910a105be07c871482db0994130816d02de20f445788428adb4bc40df45658122307a2a8c76b22f9153e36791c28a831cbc3ca41c18ace15d410b81c089fb08a41f041c189fa070229ec26504c22e4a29ac299107d149641480bb0fed14362a982d48573007400a82b889fb06fc15a8fe105a9135e132826310720f0c1dc883f004a207a0e0c8c903822154132826307860ee444580251061070642a880104be008c00a84d701b2070441844d7837e099412f8263004a222c267c2991c4510a695a8e5887df201c686883c872b036c66141bf837e0b441c8c5670aea173a16ec5f90d590af694d8c968573486404342758ace15d410bc2d30b9d055e132825f02ae0f3419c41c18176350a0dfc6132106218a086c5ed059902e6074868505320abc391871d0e421bcc393873f0fb60af415c839507221a8c2ee85df04ea0a4410b81bf03820b7434d810d0b0202e437a421d8532176c10e85fc87db1adc35883c718820ea2177c2ef0759001630480050c5d0fae01b85850e690e0e1488e16868f4b2c3bf84d686232b8c4df851d15b9093e01b824e853b00dc092824fa4220fda10fcd831e7607946f441eb8d9219d209bc3c917f903c631486271ff5009e2a0802681d73e4c8e54025879221ba00fc37306f22a8a00bc0250ae6159400b801f17a2173c169808a804b00942bd40db87ae4a22013c5e1237900961f583ef004e138c1148025244e1ac42a888cb004a0fbc0138bf107d6138c11492270d62154440b8be3118e130409b84c31ee204f431283ed0d6e143411785770aca1b0c5fd8c0f0c7a20cc19a823d07523052013c02507de036c075824f0a9e20cc26084c30852189409e887711960f0407888c3004e303c460868303d61c143ee86a083d706f40f5823f05a6200a013c02501b6093c2a788cb01d620cc214887707820fbc261813d098218942bb802707da1dec44682f72082220c16c8c8f0e861cdc1888367109103c601280db049e153c465842910ee0e0c0758833043e14fc2bb802707da0fbc07886c5053a1dec286888d05ee1a0482088830c8e1d0214ec02501b6093c2a788cb0d8a03c40758833085221dc1e083ef098218941c1821f0a7e303c46081bd0d0640343ee87d30e9a133c387421f81b6087c45b424f81b60fbc01284c302be3194260421f87de0094261815f098215dc2b2824f257e18f2075c0db004a0fbc61e40db804a) (ReplayFast.packedGroup 6 0x14c0b8830d00a20bec0f28c4b0fd203bc59f41e586ca1afc029817105fe014417d86b50cfa1fa48018b2317da03be34e87ca80a72ecc001804100a612e40f280ef0d4a07aa0f2c0ef06e60d9411b85430a8e08b40f281b112fd0796596805381de0dd41b286b50a86151c35f86791606079417d800300822ecc25d882100a607ae5d784cd08e903be0f581e5000601045df80ef08ea12ec5d783650d6a151c35f8bb30cf213343348a28849f2a9402841eb829203be07783650d7e08dc5d9822d03621ad42a185470cfa4aaa0f2cbbf061a2dba077cbb3165a208417d805380a219ac09e800d0006010425d83650d7e08dc1388361045a2ebc5a28b97007e0814096862d05ea06240da856b173e128c7c48ba30f5213c2001c003191a04f43488b9e8007145c264805300a2235c001819703d6114428b85470a8a2ecc61f8b5f105e1fec01b811f05fe1d6c37f814703ce0cdc612405391ae1a5c28b85470a8a13245af8013023e2e642c580ef0d2e1afc11b814904e20d840f5845100a2300c3fd875b0dfe00dc60081e7028e0bec18187fd17d1000e12782b516561e4c0b88c8d056a1a5c0f58517046e1afc27b814904e20d843fb80b303ca00cc00186f70e661d74029880f08dd014e0a480510d2e300c147803d1862014c1a2826f17d91d7627b814900a21a5c15a879302e21fdc0f28c03051e1afc11b827106c200cc00186f70e662f143ae8c310f8a2fb23fbc4f70f26162c15a8fcd16a113de3c98171191a0ad402886970a2e08dc35f8c03098e312c915830d06be2fb43048b6d0f7a1cc45c3834509ed1e4e5cf82b5856a00dc348c17100a2160c0f584510d220fc23aec6970d7e08dc1b083210ff9050617a801304dd000e0a08003023e048c09282fb17aa49945fb42b580a2160c0f5845107f21d4c36c82b5191a1e4c3fb882d0eba3e24417c517098648ac5fc475d8b16093c34b8b250eba2fa2416c17100a2160c0f5845107f21d6c37f8697024640d40a082ff06060794600923316951fde28b84c88fd70c1c82847c5868a014a3c9cc8d0a2e052426444f7a07a1e4a15ac0510b0607ac22883f909ee052415a87c489ef1a5c5cc80510b0607ac22883f90ea61b6427b46918d2e2e643a986d900a200345a282b509ef3e245d942b58d2e2e643ab87a300a2151c2a2854902922efc400901510422e5c56d91fb0569093e1278171173e00c402887f705260c8c0f5845109ee1f2c34891490eb6199c3f547f7849e05c434b8b988fd72c5c3759184849f04f4416882f2456014434b87eb18062fa42c18123049e40d40f281e7060e2d2c6008c1324662e623f5c1eb027a20b4417922b005e019c028845105021b9c37586fb0eb61fdc09182ff02890a06149802f00e60a043f5482f8d2e07ac228924f181613dc61d482d827a127c5c44829982620a45c7482b82162eaa3f9cfab0ea21cc409187f29053064c59f47f38c122e1c2c28fab0fe61d5c1b89158904f209c01b80311635209e5bd802f165520965d7919b16dd0cde0f585170a8a15249198336800b16141a28004904700dc911482186022efa40dc77905e5205e266880322f645723dfc1a90f7d2026007828a8feb158c5c847f18d6a1afc8bb46978d2e1fc41eb8697102e1974028832317a607ac3fa8451173e2ecc2c183f10ea21d4c36b86d90b5a1e5440488d7001a12f40d4803b168a2ebc08b8803010e016c5d148098a2e04f440484c324562c8240bc82311ae205c41080510d2e1fd42c3882510132024915881a904b2f3c5904823965a1a5a410c0510d2e1fd417d832f062e235c40dc1eb08a2145c5cf8b9716a6160c1f880371229206601b88be902f1a5c19485170b0e09e409e87be901f145c2a385450a9210945af805b00422c02404c1eb08a2145c5b78b9f175e2d4c0928807806e485c0a34803899a3efa1fac10b07e91dbe2a285470ede47ec5d748018c0e18244008bae8d2f1fd402887c51006235c4028bbf0d2e0ebc28b84c117361aec2a1823324562a7c5cb83a90ae22b3460c838f17291a5e34b880587ae2e6a401cb9f177e07ac2288517027a131c3fd922b0eb62e5c37f87b707ae2d4a3e2c517177e2e7c5a2800d027a1f142638801a4562e5a252c021096d0cde2528011066d1ffe593819518491ff62c5861722ae0bd23facbc70fe91fee2c18ab08fef2c8c6458bec8feb145c64684c88fe73eac01b91c88fdf06540cb8b248f2b0a4458f44f780a2052422cc69d191507ae2a1845903d62a5c28b82330fda1e520f5c2fb08b2145c0f5858709ee1e5491a87f50a861fcc3f78aae8feb1aec11991d707591fce11b86bf06c61fc613881488fdf150c56082d9172d13de3ca85450a8e47ec2a491e905f6150c22c8aeb0a2e48d45d384f7175d07ae2a2854923d21e5417d85430a8a116457585d30a2e48d45d384f7175e48ac3b7815912e62ecc0c485470a861afc0f58aec8fdb05945d847eb809a05ca3f2c01901151e5622c85430a8a2bbc575851d138d1dbe5b78b5b177d1c6e2b885630ba1116622c85490a8a1dbc223871a8ef7013402781728edf1dbc22cc45508b230e23b7c5bb0e37316c22f8c348c8f045c2114579801e46ba2b6c6070c1230ec9158bec89fb4a947074099865202621f6c37b07da49541af86af09f914d6301876e880317242e5852487df)) (q (ReplayFast.packedGroup 6 0x2c7c04e8bb303362e7c017813d00a62ebc412812520ba079437b855703d612a204ec09d018a2eca04ec09d018a2c7a04ec14102e2049c12780c5013a09e40b8824f04da03142a18b6f032a261a04ec141024e05c4127827b09d609f42a1826d102615144c0854912f2205432180c500a6000c02086bb0466209c5df8b6f173e12e4194831717be07ac412898917360ea45cb9035009a1bdc37c86c312be0e3c2c186d501da1b940e1866d085a0ad404e87cc84fb031413c427b82e2093c13680c50a86151c4bf819516de09e61978bbe84db08dc1168f6a849f03140298003008208dc2a18547045a2a8c58c81af097e2efa093c05302e2049c551866500a1049e13c815f028209e418a8327027a09b406280530a8605941278b97173e2e6c0938031245e3e7c2c287510eae199433187310ef21e8c17182f322ba156c1a3891a84f30314136827900a62dbc0178195104a1bf43e191db00a109e60628003008212ec9158275972e2dbc5cf819504b509b60628800849f000c0208baf09762dba11cc5370ba505c606286b50d7e19d413c81950006010425c805100a62e7c5d782790b0641720a0cb99018b093c062814102e2304c0018041047208dc1168233097648ac5bb8be9181a300c3f7825b8b0a1faa127c0c502e22c9412d8141047208dc35a85430a8e08b411986bf0cf23034955824f04da1b84148805084db1afc06286b5028205c433c8053154609b4592424f818a0504127426d846608e411b822d181a302c6098c03098a00c4644831f0ea2206c5f4417184da096c0a080c50d7e1ad433c805102e20a4c5528193125d09b612d8141018a1ad42a185470d7e014433b8b3714a64aac147842107f605ca12dc0c5046e08b40da4141828201420f2c28d00a6000c02085450a92066c43a91490dce1bec2d18b8504ea114c5c041418006010425c80c500a609ec0b88c8d028230fc6018827165630ec0cb85a3051e1dec289414184f6000c02084b9047208dc116823302821dec3e582910eb61a74375874d1819050601b8053164a2ccc59b8f891ebe168a062c171191a08dc1168233035e47dc81783e70416031460b8c3f1656078c0ca8425123103160628c8d046e08b40d786b50d7e05042a18547037f109452940c580a2160c8178c8d23ee0f9c2a485450006010413a882702e2309459b8c6103c6116c04b83f90eb61bc45dd80c482832f1c33a405380a60bec7f740738e762e9a029c14100a601cc0f282fb027a2e5c0df826c80a7014c11b822d04b606ba136c00d1689096e140807280a701cc02981e505f6000c0208141040e00ec0d4862d172d05060a084c505f6000c02084b904f2096c0288149064609b45d78bb3173e00dc2c183f70ea21d6c3a986d70dd61b644018ba304fa1e5458f877b0e9909b6029847500e5096e0f2807300a611d45cb407384b609b40288323029201cc0a081e505f62e5c5d7827917662e7c01b858307ee1d443a986d70db2200c5d1827d8946157c2b48b8d179d09b60398b1f00e62ecc028825b02920a443bd80730006010425f88d70e9a1bac3ad87cb173d096e12d8073177d096e12d80731735096e039805303ca0c3c13e8b968283000c020849f097212ec3b7407383ca000c020826d00e612e49158bfe80e709b402981e502822ffc3d28b2300a205245f686bf046e09c41b182910ef60c8c0298c8d03ca2dd401782fb0b061f2c3ad87530dd61b6403985ad031219741c541418d7608cc0a083ab04da13c40b880330b16014414e8c8317ce2cfc62583e9024a096c04a877b20f21f2a2c5c2fb0fd113c635d823302820eac13682fb053a099c5b5429d85f6162c2784141828209b464682fb045a08cc348820b00a205c48678691052e0bec5f28b6b053a1fa459f429d83c61dec0198097190604941f48c4b0b06116c3e587510eb60a7436a86f10fae20720a0cc8d18462de41f481250d2e1a445a69239183a025c0298c8d16f209b461687a5164e00bc30b82fb00a20524191877b0522096436e8713222e0d0c0a0469784da30b42c582fb0d7608cc1d584f084db05c4187826d169a1a4617d826684db15142a38c8d0d2247ec0b8830f1846049430383e900a2160419182fb006609b45ec825b012a1a9438486dd0ef61a5a352c003008215142a485b504ea3072136c171061e305c0b8830f2472307404b803300a2160417d901304da1a5e3f48b2684db01443bd87510a8a151c0298c8d0d2247ec0b8830f184604941f482fb0daa09645e9834b058209b2348c1e517d60c3c5ba405380a60bec348826917310aa601082a88d2316240298b9889ef1e3427644f1a2ae48c20f2c1e5060a0c0c13c8b8f191a2efa0f2c2d700a6079418384f118022c8461687a5164e00bc0288149052201343ff80730dd61d6c3e58c1689e307941eb805100a6000c0208307182612e46058b99047208dc116823304f613c46028817181913c60299233169600cc2c5827b00a60bec11c82370d6a151c11682330d7e1524606867d0c7a15ac60184a30832160c1fb8b250fde011c3ad8291232911d62c591f483cb079414088d6866f003c87e42b5809a20ac037428180a632341eb8b9884df000c253804083cb05c45cd40ef801e0a22029c05305f601446468171061a03bc0a48c4b1f2a1d6c37587e906ca20a41408b3e81df) (ReplayFast.packedGroup 6 0x61432c80510746014a400c9f912620ddc51a47ff9d460a4c669425784ae13123fec23703860cfa3fdc5b90ba9061e32681868fef16ec38a435f8ca60d7a3f8c653207d1ce611a822b03611c4e39c87128fdf16e434a44b18962138a3f5c94124da29fa3f1c03f036519be363866e8fc31b0c58643ad8eaa0eb23ebc2370f9b08ec262474d80a603b6076874c8f8b055401447b588a6366a3d4c5870dc1131e8b284c68f3f04c428546938d2645e23cec27b0d291e5e87f85bd241e0ad23cac039221e09fa070c24f01c11e4e11b8ffc8def006437b478f88761c521a3c6cd068d1e2e03082848f13397c71b83071b5d1aee7c38269001e1aea3bdc12705151dce02981270ca60a2a3b7c35300a51d767bd8099209104ee09d80288eab16e43a6c68d0a491d1e3cb86550a491cee20485a08e7334b464a8197194d1c4e6968c9e8e170b5c20a46538cae194c2924709833a474237ec6710ce6014a37cc5bd0a491bde01081868ddf39fc3328e7c8dd31e7c7fe46e780a60eb40e1865a8dcb070c7ba469d83361a72370c27b0b9d1b5636a86e11e9219a47a146e18cce19ac7a246dd818602fc46c46d59e1a3c2c3328f088143028406c46c18cb609ea35fc5890e911aee2af828a8d6b167462146a586162a8a34ec1931bd91a5e67e92771e111a460e183590d0709ec2924201846208ac10741f7840207dc028467f892e1d541f94679830e014231ac6350681163e2c780c98b060322336c1ab0346093a331c58323be0ff2317c04d0b221ba230dc30d1ce1037612780dc8bc7478433d85870e79170e39f80508b5b04b401445a38232044402845978ace3ee22c5c0ad00a114460f68510801700cc37e86ef001515b609881868ab714f427145578b7a48022a4c64d2451151e05680a903d5142e0e182f4889f142c2e1844e8a8b1c1401484b7019a10fe0f6843f0161150e29a80508a77044c028453583a2144e0e6802889e302b422644e98e0a0472254c17900a1129e2ed92788947343c0858f3e87db1dcc6d842e585ca0f1c1f6443d895a10f2246c1bd0d8a0f0c28e8479a04a424483644778af60b32030c06100ba01421fac03108c20fd223ac5811f010e761ce8050885b1234530442b8b0a41821f7c307170d0fa63db8ff919110f9e0f7805087a700ec1404357815601421a3c64f23990c8e12381c90792082a09cc659030a460c09c80290e0a074402842e385c60bce179819b032a36ba179ccc9032e32ba171cdb719a5000e001878e85b7000c86d427f800609fa16bc0030b2d0ad600183ee853b000c29a42818006434a13ec0030f6909ee0018b6484f3000c1ab427580061ce2137c0030f1509b6001896484bb000c408424f8006496211dc003141908de00192d48467000c839422d80064b8a0f5c0031f5907960018c508387000c30d41738006449a099c0030265052600185e28283000c7e2412780064082092c0030fc103b60018fc8813b000c7c8407380061f8a029c0030d810146001823a808300ec12e402f9f3a2c2a006c5810c5e48342d64003805e000c00688d68007000c020820504dd00be5e5800d8006010439d802f01da47cc04e805100e6049c0298003008200341478b99176605245df8141024a201c0ec84a707ce078c4024149813a00dc028807305b61d5c3d180531002476a006c00d013a00dc028807305b61d4c3b8812700a605cc0a48473177e200493f85a7092903b60768ba680e700bc8f98072824f027401b812700a2063e2c183f680e7003404e8453000601cc020417195862392093c1710cba049c04e8053000601042a1854700a2160c0768bbf09722ebc82e818925562eca0b8c7530db2027402883231e9d049e3a986d9013a01441918f4f0cca00bc8f98bb2801b31c40068127099a31b40068127013a014c0018041097212ec9158c7b17ea2e14304825b09d649fa0a0c003008212e45d7400d989e003401784a30abe2d647e68baa801b01440b9809d0b0600bc01a800d07ee1d5c3a987a30db23e240a084a30abe30245d5907b0f4a0c4c63d917517e905065d1805102e602742c1803507ee1d4c36c8f89180a1d5c3d1800d005e014c35a86bf0f4a19d462c866522ea2a8c1898bee824f13a4093800300821cec62d4127800601042a1854708f211dc8fe8127028205c45768537046e150c2a3853b0d7e1514581897f15fe2c144e586830d8606f411e83d31566063c1bd835e831f08f42a385450a862bfc0de80030a760b5c1728ac707a21d1c647818f0e1505c60a08237045a0e148a8414180a6150c2a38a9c824f014c2a185470fe22a7204ec09d187d03b68f9802e818b2aa41398a72813b0274625856d00a603140c480510b021994317878909e5031604e86b50a86151c35f8549018a2bd44bc84eb0cea2be2062cc39013a312c2b6802f00a6000c02086b50a861514076867f18620964251858d0f3a01442c08665118a18bc58387bd0aba10ac06240ed8006010423980c58e7630d204ec0c5013a000c0208237045a12fc0d840c5818a00ba04ec02f013a03163d28b9e813b30fc60185430a8e02740288149051e4aaa04ec63900a61ad435f8b410cfa2a8a017c0c5000601040178b6f097e031458f8bb3013a014c5df88010cd24a445cf402f818a2c7c5d98003008204f401784b9245609d45df402f818a))))) (q (q (q (ReplayFast.packedGroup 6 0x284c5608aa5142619ec26690cf198612fc17186cd05b1133626686930e13231c00f896f06ea252a349c709219e13345528a531426330c27184bd05c625aa271cfa71ef61384271859d234913365098ab112d50b664a5900f16ba19f411b822d115a049c3268955050e3dec00d89690582394493284cd1c6e395c16c84b70d262572558c709219e2b0c664806b156223fa561ca4b15222b061b9896a9563330c80786cd169e0b3c42f4a4b93ea24b41b48b4f13fd060e1738285220e0a1c0c192de8e131c245258aa59f5e09a472c4a4b8cf61c245258a6315c122f645e801f12760dd449948c7918e285a4edc37306ce255a491c92306e60d9c49a492392460da44ed47098cf61c245098a9f803e0dd44b74a9d8da22ff252cc13505ed295652680df0d9a2ff2526c2510d9a0f82525cfc31f0d23066538d09055a33b240ec01f06ea2302231c463103a3c42249c49311e11d2e9538e60878b1c74241400b80161d2c1e24a479a76078c6d5429f853e0e9a289c53909910a7e1d4829f0a2527e6339823713f128f680b8f9c947700ec449498192d604fc4df43ff9c460ffc70747b580722c4c23b445d8e620fba22ac4550f6a260422e48eda3f223b2489cb0d1226124457d4a29902e15da512c165016d04362b49023021928366e28dbf1bca026c6f349f98d2a1bf24fbd1551c751f0e73f83051c751d663e1875907e239822bec1350af90fb65d683ec9077118441d49ef8f3a082a4ecce4922ba3a7a464c8171191272e3c88256930311946cb497f81860ac221cc405087214924b2c5c90d2a0a723afc22f0ebd256e7ce924c928f136c88c493183da14520fac1ff03ea0142492c55f20b522ae55188ab154627bc1b8892492570bdc925825c922b43e41b68a4c921b04d401448d789ba106a466c2d30ba516862f285a0843327ec10c8a1691971a9c49548c98fae15da455c3791155231e4f8837712511f9e4ee8a5b0b4e296227fd07f0fcd12d626284c9096a13fc91d48c5a4ca04d609a813100a1230e55189f10b4e2a4a460c36712b522fe00f8369140122f64f189d912451c2655189f506f2253a2dfc5bf0bde1c2245dc507098522e62959114916f4aa424d445d9b1e11747a548b395424b9c47848b1860a3902452cf55114a3d6a457cb1d07f922b6116877a8e0f04b438341398272099445748ab86de251a0cec673033922a652a893709d6296a453cf3b1b42078c6ff48a588b6368a445c88b1abe116c76246578cae427239ad15f16761cd2451d2250aed20ae01a882a91431adc357867485572284155400b83c6002a450cb3d246d227e259846e8b5f28b42d78a24913b1c74244489b8a0e140423748979fee049a3f9ce3b1b660c0c73044338b0610cc1fb419d8ce209ec0ce47e19342291c1dd8a3c8ebf08a41054617860e1fca05bc1c1016d0fa601b83e882db185c0b6468d83821d7a176c68d05d91a3e36387e0887b1a3c21e44df8c2e2f82200c8950801018e03184de912b0b4c05c402787aa009a449c5bb16c5224600f89f6911b19648c1471983821c62381d23f0e05222e75f8ebd08ae3572444c5d70b41221e0088fa0856b029c15a4885814e02ac0f5437d86fa427a441c4c5099214b425b47e580221f92440c92b10ff0da44fe435f86be09841ad47b588aa3d646d0845b1ea5115622a87b490f315a400c82888e6b48fc39a4463903a21e42318d7085db0bb41d3487d83821c1243dc14d036109b60bd826c90f3207478a42eb85d60e9243bc2450a5a084242cc4c302662d7a12bc25709911ed642c890d0f691d1e3a3805290eb39047498e8b1c560a6c7334805850e2014142487380c20a223cec1cb0f3921c65258273147521b60f7909682a305440b080288f3b319c0e4879c90d739347378293199521a6325867c90cf3934707828f1cdd056e0ad814d00511c3e0e6870e90cb12a48b38d0c90c7350472a84611c9d21862128a5690bf049c143485d81e603d436f485b8cea17242e5873c84830904457462f8b0218ba42ccf53121a364242bc29101911c9e8f98424823304642d187270f1521566a382ad1c4d214e71982ad1aa521460e08211042600ec39f45059aa20ab471841d38ad6074c2828029039a3fda427c22f016215ca294c0350a521aa21b1c021015a19e2068c0cb01a20d8a426d28910934a7c94282ad2535074e0e981d10d290d8e2b9802900a204d41b148478c222a5a422cc771cd5210e7848d77055a3b5241fc539098120f60f684f09043059405b46998d3220846a2483b88a6367241cc33f22520be22d4c58316e216a241bc5870ff61bf222ac46308aa117c6c64835928209cc4ab4679828219e2419c42324c120c6883842287073a8c1c18cd2905f330c416c425142509b613692df0a4920462c18810905700dc692482994a63962328c6550b4112c629e922125be1944200417f82fe12c239dc6550e75209e29c8207098920961478e1090431a646a4481da5663c7c2308d789037343c6818cb5214633c240bc09d0266131224ec3fd08c21272317c2910c5d20567098cce90270c745e740ef84d23e1c2af80ee9023469c2d447e38fc61cba1ffce651cc6026e2da809b08e63e3c1ff4765828201440d18764901f159c014809d036101be018914700dd201e15186f704e920162af91929007010c0af8f868747) (q (ReplayFast.packedGroup 6 0x236c24889c890871adc35e874689e316ec2784841826a0bd2417d1251ef6060a40ec1831ef62eda406c2d70a49124e2498a968fff1ffc7334809a3a2142c1f6480398a639aa249c49315411ffe74d830f1b6911568e984548fe33dec20d474383f203722e2c55f0ad215ac4d387f0873f0edc1e18abe855317141cf82a904dd14563a185148e5b08c41d2425784ae23aa389c9070176271a16cc2d913b91b7636e830d0602374a36ecdf105fe3bda353c2ad23010d5e329909e814f029c1ab469d849e43ba348c691137906fe0df90d88d231b74406436993fe27d41b4892c817f02fc4cb80bb11c5185e4d183bb149d17361ae835b0ca608d42dd884e8adb08d4427445d8152014221ec29913d510464cc83c314610fae35388cb129a0dd44bb439d8ada0e72001c15303de000c014436b87860ee44dd436186c22074455417182e2287a1b3c51d160d026e7288e211caa383404d8e52854b131426e82a486c30dac455433398d625a2198c72d21810b6647080bb1329079682683c71f6502667f48098836b01942084099813220b2073c24d0da20f8204cc0e7013206cc802824d1f961b3433d900f1fc607946614177a24a2a2a073c425013206cc802824d1f9606d40bb82d906623dec3c591a5059e157c07381b3224a057c5458a911caa0dd41b38aac866302640d9880319850a8615082cc85b31b4416883e1050a47b466140998132218212bc0bd134906fe48a893b06de24d2064c65306c102660df80c905b202642e685d308a211742128a13087a0ccc198831904ae0a4c68a8cbb1a420fac67b445d8ba611446808f271e263964645833306620c6440487511e52377c778834308b9173616c81bf05061a4404c88451182407c02188430c2e0a4c2e684251251173642185cd1181185e6d38f43055a3b9a208d16f0822315c2cd83608bd343fc42241bf813206fc41645cd8e261a740c982ad1b9502fe06180bf11a90d7e22885d284af3d5c7028f670c2e3c120dfd2870b9a1ffc66f41838be606fa064c2d90bd203243018589203e003c009804305a2060c14482850ad2049c417835f04520f841998256905f0c8412b40c98d2217a404c901f0056010c06445cd851e0a3468f40c985a610942e685f7105e347c68b8d15194e337c2c8828f08c20322417c5cd0ffe24a447088411bf91ffe149828d1d9117366808eb71e4e0a442e6417f82fe24a234bc36d06f22ab2348d02f0bd3026421e882c8b9b340478e8d7708c7042c470443d8ffe3962171c383142506fe08182cc82ff27ec1b88a168133249c04c817f084a294c168818282ff249c04c82d305b206fc2128a1314a60b8c8b7817f0da24b0c21e837906da2ad221ec8d306de255a0bfc1bf124e109450982e314a605fc04c82d90c02180c80f801100861f5c21e8899055a3ac41998893098a1734256860305a64b0c1e389bd12ca1954200443d85a243fa210c8ff017626fa171c86b19320a4c1468d60854b13144a384c8837f40bc0bfc92702fe06fa141c2c10ece0b941528879054505fe54f8099105e138c0bf828305a20b9a141c92705b21d9c7bd8421142612f425d828312de2b82141c2fb0d2e397472f84630636199421e417f85b2026441784e305a602e40bf82e71f6247ac32c8c6b050617a43018691053a10942d885071fe905fe54f82d9124e20bc2718f7b0842284c0bf84ad125e0b8c4aa492f8ece24bc34b4a9f924e026416c882f09c6180c21284ad22e216c441982d325860b448ad8284925f0f1c1e6892e951310942d8496f8cd219ac755476785821d9a4aac95506de25ba530c05305ae196a497c3db07b224bc00c81d700c120265e18809203d24be1458ff70ef5246e329835c919325b42d3896e91333b5c67182911d5921ae6bd8c9f0522356234bc86b1a820ab4710448d826a0be221ece5f125e393c2c287570f46455471b4099924e20b416c843d013240bc80f8011008612344c3836f12ae0b945978697113206fa34bc36f12ae0b944af89850b4e19a46918ee91b520a3415682991d961b544a0831907b20f6c16382c91f6223242e9448d86f210945704099891a0b8c4c2898706de19a42d389571d560b944af8989077221ac04c81be891b12344c2898706de19a42d3895705ca3aac4af833510d60edc0b2891a891b0de41b68ab505ca2b2c58783b910d60c6c7d881be887b10f4212896a887b0b64530902f203e010c389843d06661afc34b443d94c2407c02180130b12174c3fa85cf0aee174c26284c9087a127c29b842509192986493882d1986009453085870fea2f0c25984251caa2b8456f85b10b4e0f1478b919f1e35298653085d3098a1324212849f0a6e14ac246cadf137e2b742468ae294c320b4661892705b205942128a5315c22b7c27184ad0b4e12ec1888f2a89ef1d5c33284f692d3469427346978d2e370a497ce4f2546397a493cbf305b11f1636287868d2f0ab434b416782ce1f12247ca5f11d6123c53048c785a2441a45fc37713e901ce088807286d722fc497836b124d22fe1bb88be8d2716442ae45c1858a1702266c71d02dd0bce1b68a8885b310945098a9105b20bcc54f8aa485e70b64349870905e625bc7f78e5f0c5625c2179c2d9099a294c7f782f3198612ec271469394260b6438490cf05b213345528a530972138c66142d99522) (ReplayFast.packedGroup 6 0x2f0c2e987f5178249143a492b90b9e12cc17d831706520dec81182d507be0f741c2908303060b3436080530f22106c11884db0af609fc69a82410b5e200a120c2411222244c343884f078639bc6a185a70176243a0e9c42501ba074c0d4808300fa06ac14d8fef01722f0c2e987f508360ad435986b90b6e419c22f91bf08060b2c16283d706fe15f47c683ed053e1cfc0508aa31166272451187e088bf106c926848114510ad621280dd03a6106c5e181a9010601f40d580b905aa0dfc7bd82b500522ce420d8fdb102d0a6e1c280dd03a70f5c00540dd8c020374301879301ba0cbc3018237084a074c200841b00b6102416b829b09720e141d3c791010e00e41d3429b8c06037411b81d30802106c204842506f63dec8e18329062e0cbc19684c308ce11b41c2888705a243fc14d913125561fac27e8273156a13ac41a41d3884a0dec06e86030b0e0ca418b832f065a08dc05c918f0baa117c2598683204609ec20d840309b60dec17d82d1070a3fa44438fbb03a605c4120ca2310e9074e34c8a5f144613f44b288ec838b32841488d5a81bb0f5c212841b00b6146c05c83dd038a00e404381a301b9071621282d10f2e0f747f4841b00b61804301851b10720714041837f016e09042e485cb03a6142c09a81c300421004202810483a702e426487d7098a2b540e985ad14c109068d48500838b1094168879707ba3fa430086030a3620e48f98791071607141a7829d04823ea43804241a3520bdc4f78512838b0fb412082b9108a291206ec0dd08da093c01480d9038a083a15ac021056a11da41cc42523e60cfc1bd86d1070a3fa4443879107ba180416890ff04de070c20d91e500b6021c01c88390a021c062e485cb0e0125961398aae8d071ff432d86828d830dec3604947813e041249ac81508a64a32493ce251cc1200e51189e08537200c14d48a599aa0af4944830503d226ac4d083b91365140615284c90a0213121d8c3bd0762264a203c00f0036101a22bc4571149245613d8926910b210c4d387468b8b42742e2914e8eff01f43bf487782be285a09dc73f0275146e8ee8a168a33146c4e389d30a322732280c5390a022982425c8850dbd11261fe8461089120ee1478e988eb31b1c36289d688af20ec22b473d9caa33441498e988cfb1cf433e47018172109420d84c50fae1e448838946821f1b140874475851e11d237cc1cb10ed19fe06791228b830f2485f45ad8b722452150c0fb0541113e056844e892309942d6445f84c61be2130c0b905a6212a068c24501a103c61f180f08233098408c444388be19fa087c491021d0e8e23f87591ce1002e0058a170991002e2e98fe908da119c228853705aa2f0c3fa8f9d084a106c9268a1723e6221c3c884c509b6286c1ef83dd04f60e8c2218701067e0be41c6800b0b82288c427891112260f0c4b245c18b822a12005c2fb0d0e002c73343a387160e8c5528a23116624d442783bd1ce12a9634387ff14890e8e82785c107462cba50dc341143a22cc50d4947928e14921b3c36713a10a6e422829a91d7287486f82fc880f101c4d1468794ca1a1c47545058a0a39b254fc78f08312a6694e8cca952f3ef41fe4a8d8e7e08424efc0111629058e0b181530051229e5b39246843f087c45340bd817a277a542c2a900a5117622e86f715a51176278845d15a503760d1808301b9288e6a58e2b055a399a23ac66708e9287650e861b9446186c6d84a2386160c246dd4a1d9c9a397c1878dae889300d42244a1b940a2a8a289d1e50a25285e20d842500b640e2275c4eb156528167ae8f230cd219ac7b047558eaa0eaa36ecaa30dba3baa4fecf2d1e4a1994795466f8b4e19ba28dd25b0a350c16182928893f7361c0858d0a939f10142f784828947128c6c544178e2a12142f7841693933ce479e86651e7d25e67ce910712f126f63b589978e3a1c5210fc997043d228e0ea87148e0f1c1c45149af94d627c41398a8483f707ec0f88140935b00ec0d4808888ff11fc73f85811cf90ed65118a1d143627f450283b513e5269e30e84e093471dac24447599c721d648aa41ed83da14523c7c0290ed61e3a4c2c4c1130a12da001c1f90005146e577851b1611265e0f381e91a65261693584c886cf0d9c5874979890a120c080929292ef46dc6494969846208ac10540a98152474a469c34d069e0e846338050876726b41d9926913890ece1e083b3157d110e7bd844309764a52182c8d5060a234c70582911c912596737894d9cd6199473849478e7612da006c59100190c0e1818db48e5b070421b889d0e5a3fda468c8d112f212444c24935922618ac4884927924e014a3b5c0fd0ed524be24480fd15a52176939824b023a21740d748ab9156398a14dc29b1cd524a61888cd490f321e473341fd83fa07cc0284927824e17d248ac61d16e519be36390b30cdd238e57b8ec088af3d4422b8d9291b7187c86b43a180a20e8452c4897912e0a22272c17b09ca210e35888428a1f072c28748d599b23aac1488e1c91a733641828cc69197457473448c1953226bc1dd8a8c85373a747178e8f05363912458c6651aa5002e6da800b1a9522ae7438d4716fa389a1d3c46f0986141c5af400b83c6002a0e9c1c1074e0e940e98754842b131410a83ec913300d46a5487991623a6a435ce6b1d4a0c14722484f939e))) (q (q (ReplayFast.packedGroup 6 0xc9c1c087e71d450c9e03782d30ce60e2a0f8c153038207f425f85730f3e21aa0aac02900f613a202bc3d7038200540a9802900ae41941ef82cf001a0b4c0aa87a900de19c41c5913114a60d4c03d881682ab03cc0aa40f581ea0b4c3fa40f587ae015c07a86b90d7a070407983df00de0b4c0aa86730b0e294c0f8841a82ab0b4c11c84c081eb0f5c16781c1002a054c01490650bd2015c83282cf001a03d41c1859920960e0440640f580f6295a079c05707ae0b4c25e84bb0df201d63fa898480af059407a811707ae094402b87f310a1015e07a82cf04a2050402b805b039201d407940f5802a0f5c0e0815304a203d406584e881eb00541eb81c102a61c14128853d10da0142079c06f111a0e2a021c01503821c1409780f901e608c416986ab0d6e1abc3d484c0801b010c0068015059e0f5c832913b13ea27ac4f08155046203cc07a811109223db415383a50762133c50441558086005400683d72276284c0e0825100de0a0438c80cb0006191a021c015064e0554021800d2276284c0e08705065e2ee489d8a130382094408e807b02ce233420d84c108de13742c541f380a2235c2604043864e0dec1c3832b001a44ec4f0806f2556284c00a81c102aa1c141678251084a045c33c86cb01562112006c04302ca13ec006841113c10036021832b065e0e1c19382fb03e612ec2718e691ce2383c7378607129a00320f9c06f255639aa021c3d7002a094403787f300860e04370820502220a02021c043040a01ca021c25100de07043f98fe9002a010c14081131059010e00a825100de054c0f987050cf2010a3f9c06f09763e9c1c586cd0c9a12fc33a46e180de3fa416992ab0dc208e44ef46e1859e3fa4365d0650bd22782021c2510d9613a200acfe90086005450940438076109200ac3d7007600fc167804300220054883881700763fa443042ed8ea21d6c36b86f11f7e22aa00ac80307ae00ec01f82cf00860054008800f00de0bb43f98c6b101a1b8440bd0ff10991b861ef82cf001e0b4c35a82890abe1b82406c06f05a61f9c4548ea285db200c1eb803b007e0b3c0218011001e0e04142928905da3fa452b4803807610723f9c16707151f868b782f8895700d425547c380de0bec50e82fd0c5a14dc8a5476f811e02623aac9030176270a3a5d20f0e290c1e183905685070b041418fb28d7f0b4435f47438026006c0454701870a023a341c05b1359195e26285ad074e014a2d6c4c90b5a131230cc353050d185e54c8c9680e701bc0394519895a14622f5ce710cca39ba13acf6f203209d22e2c06f130115f60518b0a8a770354105407f97861d2403f420b848a425c105451b8ebe09d43af817289bf01bc49c43a789b6166c30c865a83fb081c43e81fc81c7038c029417582ea21ea1c8c35b0cae40fa176d0ff109107460e889f084973cf475c82911a0d06b64ca89c30b4e2702070ca3d105d02168e2834080ff07043aa407985921dba037c085022e0b4c037851b010a01fc03c806f02b2092c08b83d7016d021603781591ee6137c0d9406f810a045c03740cd9f320bb2037c099084a021412580cd02be06840ae80e1245a01bc069c57d152101be06681ad038206841258085049e1b7c023815d01c211448328189020e39840378cca819b092c0d78085035a070446680cd01a6159a0e8c9dd077a26520d6c085022e068e1eb8098810b068c1c881c1010a08d407980f50dbe044c0d640858e02068c1c8824b010a05e40d8815f049605e40d881c1095207441d3408589f61c0403f901f010a068c2f583910382092c169880b101e1fd4010853b02be0ce485e863b03620be43a485cf045e42ea29dc7f5178223ac54843a7810a01fc0e0824b07c20b3c35885c520350e7e1d3839f138a0ee44dc43a78c2e29721c8c70100fe1a0c169853b046a05d40bd819f0ba62f0c3fa83910aee159c3e383a68a77092c29d470183460262252c4a514251a0e0d18683212e0b4c1c887008d0708bc125915083471a0c0d1807f203d068e0d182d307120e145e0470f95b239ba0d1c683070a02141c482d306fe06a41eb8215118607040d1824b022601440e883b31cdd1c060e883ce8db70fb4548468387ae1a0a346cf471a160a4475d468383822172339c5870ce619c437046558b0a1b6a2f2c6b70d5e1ea22bec9bf077a295a28dc2390c25144e2b386df036114068f390590caa402a275c66b1ec9137e1eb868c85db0bb429244a5a56e2b82216ca5f085a2992240c2d317850c0e72083031ccd07460e8870e86d70dac90589d6889b23d422688ee88bf21c44f0444d84e6239a0e2c1c51b110e9e25980b08747160c1f842cb8f86398215ac8b11aa90a6e252844c8483037c01f874283e309ec40640dd81ba07c421291f3070e106c02d851b0ce219cc2c3865d01720e041c48fe9033a1b8413d88870f22021c2c682d70bca10248c785f705a243fc26f83d7005600e41d384510a5614dc23389f9071a090414d87f308660a7e4298e6e85371fcc1f984330ea23a446268e32848323c44d8874b0866291405d8d5283e303741c481f11fde037432e8425110e1e4420d851b1142474444983d707021b3402d8215098a014c3eb82f52592021c59a84b70aee220c01c8f9d026e1a6446083a283e30e1c06e41d383e205a206ec1d3084a12842c380dd0172) (ReplayFast.packedGroup 6 0x63414b82af0e3e0aea0c6d08b016210fc4be842713060afc2a0909482fb1b141dc83f6818701bc00f80c309f62622061c06f003e0d9410e8ff1127201bc1b2821d1fe2055c1b7801f12ae08740ab80c307860ee40be806f02360d941f086af1fe20dd4012811300f602040c6853507560b941d482790fd20ae495a418d80de009400f8117059e046c03d8081031a208448b40c3843a055c012801f059e0d9408d811300f60204111818d069e030a111c3e10d5e14d41d582e5075209e43f48866843b055c1ba806f003e08741e384fb129d08761d78157003e0b3c0c683cd018613ec26f417d859e0d9417340c386de01bc0128117059e0d9408d811300f6020416980c3128624744b08959053244e43d0817d0e8a25ec390843b12fe25d2061c06f0b4e030c27d895e818717fc03782cf018613ec4a0418d86ea01bc16988bd127a25444a485a70bfe030a0abc01f02ad02463e880910185055e03784fb1259030e36385db07721a1419086610439007e00f837906e2055c061818d078e13ec504418d86ca3fc450483651fe20b944ff415782ae007c1bb837900de045c167811b00f6020416982230d0a1b0c1a2818d117a22444f385db0fa20874048838c831b1b0c1bc836b103e063407a438d8cc20c821b5c117023601ec04083cd14490d161d784d7077222f4410898e84470d940378801133e0f347f88a30831b0b3c1b28117023601ec04082d3031a44ec7f88517079a266c1118990831b266451689eb079a2a3428b822282af007c1bc8157076e0eec4f2415785a6007c1b284fb059e055c173837106f227fa0abc37914620de4516837913d6289c2ed853f0c860c82061c4fb003e0de445f401f80de046c089808105a60d140ec801f071a030c3f48aa305020f3c0c640c3803e0d1411e82cf05a6055c51989e3146a030c8418a2e82af055c27d8b0e82af0b4c040807b0226046c08b8365059e0d1400f802506da055c1b584fb14cd0dae1b68025047a0d94061836b21062ad21b5c0c3071a05f41b540c38d8a076423a82232142030c53c44758a2e44ec889436b871a10ec1b587a1210629fa1b5d08315f1055e1c68a6915022c4455b83b722720a640be87450e421cac4bf90c115e210ec57e401f85a6007c4488a3306da121a00fc157003e13ec517418d9782186a0abc36502ae0db450583c708e9055e1b2834500de0b3c03d84d302ae0a140df8a01154e0f0c1e391f310cd055e1a2807b01020b4c2e9811302360d9416782e502fa134c08b8a5103b20dac44786c50be210ec562818d02ae129a0c6c23d159243cc92e851d204a1a7c3ee818d1f0910ee3fc843a82fb0084110817d18221c0c3588896887700a43c7843b0ada188a243cacf05ca2ada1a2c34506ca121c00f836d0bf626dc1e68ff1094d17ee1a28365090e007c01282e5069e26ea2f8ca7105ca29ba269cad105ca2ae2253cab505ca2b2a243ca0b133a0f2423acff1145d0d1616782d3068a28cc4f689e3146a1b141118517227628ba1a2c117023601ec0408025003e11d41a280f488eb007c01282cf022e046c1a284748447176c1114475871a01bc16989d513520dac490875907ef0a64342821d051e0abc38f84a6869f020403d811702360d1639f84d286431a143638a950f621f4c2fe86670d350a8629285f105410c665e1909c851b1bdc05341278d6e1ac4093861881d31ac41a7850a80db403c5ae88ac809b24bc8f44001800233a48f98e2880030c64714864105f638a46e380011da20cb41898ee31d9a048c76f87d50df61d5c9178eda8003371c17d80011d5e01347148107051a01b437187330e620fdc77183211d9a0d1409180e887ef371c0008eaf020e01b437587ad00023abc23a8ee086333fbc71440019dc217ec76c8e29000247b46e340019db617ec76c8e290002121c91982671da23b8c18c819304b63b32000cedb0bf63b6471481071ace2f24771800105260f5c76840018b0600c41fb875b0dd61d44398876d009e00040238edd0326167c7bd8ed1239e0d0c1f78ecc8bf717ec6b38edb1c5203cc8328dc703c62f1c77183e91d9a182e189834b0d7517ee8178e288b570d9404c42df8b0e4ae492286fd17810b7604882e105be1564305860d07a206ec2d586ed0bf60b72038c4e31c95013e02780708c5b01642d2407380e6229a0a5c06f02962d9a045c08b00de0232104c20908da2332271c4e30c0f47cc04c44e980221372271cf071fde0c9477b83b119f640bc6b78efd0b06407c00884dd1d9e0ab404a83f51e01137635f90fe899f19b4443441180de0bec1f6828120fa015a1d8d1f31c95091601c910f0fca1f0411940b7848a020403d80b686a70b4c3b7432787ba0142155c37f049a2102144c03b036108e672d8e191d4d075e1e381d683e325bc531418793e2213451f416980de0054140416182c201120aac8d31081054e16980dc825f128404c40f7845a061a07acfe9134903ce03380988087233400a825100de03cc38c8043050103ce866805701e601bc00a8337011a01bc00a862d02d204ac128828101ee03e415583a5025e277c19b800d119a0b4c83283df0d561adc3d48bc305122292079c46f1199015e00a83d7038209441698057003208e4546405787ae054c079906507be0b3c0e0801504a20b4c07a80570bd2055452281f10982)) (q (ReplayFast.packedGroup 6 0x380c085829308b242dc7ee804f1b82001c004804b009206646fc828307ea15bc7bd8fef1b9e0d0c17d82ad05ba04e20b3c6a71b9d051e6dd85891bee051c228845b0ba216ec6fd4147828e330416981671c0e380c14982911b7637846e0902f1fde0a0c69c8fa301ba373c08582ad11d1059e0b38d39205e36ea0b3ce070bee380c0b38dc10b22198c6fb4167828e3304701810b1c0e36ec16985f70506118c46f8fef1b9e37dc20f82fb055a160c1fe866308c242dc7bd8df10ea21564004834323721e6a0abc0590115051e8f98dba82731e6c6f84133821618ba091c5cb1112100205bc20520d102c609181e7006e051c7fc83f8815f01bc05c81490e5d024e4128e4e810304ac0e9407b86761b72013c25107c10096212801f804a01bc8f9801f07ae0f7c08b82cf0236044c03d808105a6041c3fa8bc30ba61144013809306f60e1c36080af0b9e288c2bf841b238e249c23892ec815b1dc424b4093804e007c16985d3015a14dc3fa811b022605a416f8a28804f007c16782d31786427401382df016d009e26580ad022e007c16985d308a20b3c5e1909d09f600948f983d70236044c03d808106f6009c0498587062e12e43a485cf09fa16cc493882b01620fcc69f8b471a9902c61f182590d521d443bc89d90266160c1568e2d1c3e183c34940938382131419f88d70a864592013c2fb022e0b4c2e9846708a20b3c8f983d70382046c083800d065e0c540b384bb08fe024c05890ad0156029c1d4816b0d0204e4347818d004e3a547528e7b1cd63a740ab8e8e804f11fc16981070dde0fc429487510ea61de43b889d90266199432f85a7078607740f08e9b0932009c541418d856a353a09cc47f02721df43bc87570f7a0fc44fb8e7e827311fc083813302720ec47208d3f1c76390c71f81578ade0f0c2204139a2ba39e47508cab1a9904ce465821a816311fc422892707e21d443ab87790f1a27642768845056a19944a682ad1c6902b6037801f059e0b4c08b8bc3213a174c3fa83d70382046c089807b08de12cc05880b709920dec056816681630b4c08b801f17861fd41eb81c10ba611bc25982cf0b8e01ec08d8113010204cc26040ad88de0d8c05681f2804b007c27d91f3004a02c4197847f059e01ec1bd8285062a0e1c17d808107ae070408d8113013a00a4049811705a6041c2e984510272055c73d8a6708be238a0abc8af07e2353c15a8d55230e34fa09cce7721d2352a058c01f022e046c089816909f6015a012c2d30fea00940c682d3022e007c1eb91f307be046c089807b0102174c05884fb027210445224139838204d417b80c30a6a42d2099c1330a8902de00f806f07be0b3c08d807b01024b2409c838a816300940c68117003e0f5c8f981c10236044c03d808106f60cfc09a848d005214d45b080b0804b0b4c08b801f07ae02dc07a91f307be0b3c03d8025037a0dec27d845f02ad06f616982df003d063616987c700de046c00f8117059e43fc05383d7016e03d4089807b010206f41a6818d015d06f6037811b022e0b3c87f80a702d616f485685c7052e47cc1ef83d702260b4c19f8b3d204e10444998a370ba6290c35c823d08de1a840de8a411f0a0cc20c6c8d70989055e5238e0e82ab045c08d811300ae05a2071c21f01e9030e0e18154815f0704403828d0a6a0e7415340258d6a1ea200fd1f3003e39548f9801f1cba47cc00f81171a8247cc00f811710c6030c2c8806f23e602bc00f811b022601ec04081071c6e393c1f180350b060fe472c87510eb61d5c37887a301c6388404a91810ade0ab40ec8e4d004a397c0f8860922ea3e7c6d782fb07a5009600f80af23e638dc5c58e5101860964012811700f6020416985871fd616cc2b485710aea16ec2ae85cd099a0f6c30784190f52395c48483a681c747cc08b811b02260b4c3e382631c9e38dc03782d31cbe07c430491751f3e36bc17d82fd013a0f4c2e98029040e423a061d1f3004a007c70640af815e47cc20d8265004a007c08b811b022601ec04082d3026a030c071853500a20f845e185d300fe1acc2c38faf0f1e1f0c20c88d71a82393c01a8e5703e24a3c72f40e384ca044c08d8135022e0b4c16787f50ba6063421d82f88187030c16785568187044c08b8265023604d401480c305a602c41678bc30fea174c1cc843b22de1062061c2650a6a0e5c05840af8836099401281170236044c03d80810b7602bc09a8029015a014446684672116018c061815707360b4c16783db1786038a0abc2d31fd604d49388156818704d416980c3075606365e187f50fc21062057c265015e24320abc2d3059e0f6c49540c38d5e0f82012c2d3059e0c6200fc0c306ca007c040807b12162fcc5a7818d05e60d9400f86cd00f6030c0378bf305a60204485818d15422d3c0ab811b0cf618cc0898841004a18dc33e82cf12a624f40be89490a6a1d24344418d80de007c5a7807b0102030c48589da82af248c52240c386ca007c040807b121601bc5f98a4a803f007c03782cf06ca01ec04082d302ae030c4c58945127626340be8963031a0d841e38ff1130d0636037811b02260094169898b059e251408b893b131a05f44b1853500a205ac2ed83d50d8a0d9417287e9154615cc1df85ed04460f2448f8281119a063414785fd0e4a354c6dc87b9056e077c0ed8224831b) (ReplayFast.packedGroup 6 0x61e65a8cbf192a061c659413388a2407c015858904be17dc1688805026632d465f8cb1192a32dc6598a9b055a28e2099c8b502660e7c066858d039a34dc1568dcc839b073469888571a4d073616c82ad052236f2099cd2f1bde37a40998dbe838b06d446681c4836f0f740db8056838b1a4464a8d2f033334ac694838f033106d68c780cc833323dc501838525ad061e15687e682cf18c482987ca823b007c0454119865636f41bd880481cb050428140d586a21e2a054c9690a35015e012805700bf3fa45094057919a017c8f981190226015c06a816f07ae0f7c167825105a62f0c16f816701860fb484280471489017e012825101aa04741698bc303c2015c1eb820b119a05bc02f8119109a4a240c38a5d078203d202fc8cd004a094406a811d05a62f0c02f81e101ca015c1eb820b212e11440b783df059e01bc7f783130b120e1c1bd83a50b9e0e7c10c85bb0aca092c0e2846f141a145c8428ae3137e295c57086c303b62aec11e8bdb17421f7c14c872914d9015e01280d507be419402b821f04a2047405486990119015e832800d004a03540b783d707be0b4c08c8057022641f40cc8bc303c104661eb83df036a0dec06a8025039a421408c41cd82de07041678251023a425c10580450e0a1e2c0e6821b073e4a2210dc9e9043627720dac025001a0dec06a83df036a087e83e8119810204620dac16f059e094484b878b1fd2066208cc0d502de04461eb8a2314ad035646680d50222094410f816907be11b483b902f022e0f5c1678119004a26fc5488a5714260ef4944411988da41dc817811702220b4c88381270232107c48a822f152217940da83ec843f0f7c466846d20ee087c1bd83df119a11b483b80d5205e045c1eb82cf05a62f0c143839519aa00941889011073d087e0128a12843b3fa45324219843224da10dca191406283c3d08994843324fc4b3897112321e844ae405784a205a402b8043004d08561eb884c808f011c51140578a66015a065c0cb03de15cc2d14207885a0b4c247420182de1e5a011c023054107ce1c282aa835f1abc0d740e98d7a03a2097cbc7025d078602e8774839b073417541df807e03640fc83e683bb157c39641d785f620220e9c2fb0429000e01f8002837b225425841b58c3e0e820d7c6b9055102fe10c89f0817b02fc07a80bd11bd066666183d72512212452b410f847e043c36289dd141e1e1c5098c2b142105f64fd8f3a82df05bc0be418d89d2407a0bec5bd209e0b3c128911f023905be2de801f00de0b3c8b0407b8daa01ea0add2cd149102367f48ad6808f114404080f900de007c8af8b0b008e249c14f8471020e0234015858316d20fe2023c451010203e423880470032016c585892702b605f41568e6302de39ba0bece271c6605be1f28583152d056e6a98d47031a0f92040c01f00de0b4c76384510102132c09e811707ae457c16791f314ae43fc0ad805b00b213f4493816f02fa0ab46a98d471f7e063636b8751074505f622883ff1cde350c2338583006a0bb41fe416f88a234f471980350b0605bc1fc415b80de04f4167801f22be0b4c763811707ae47cc52b90ff0102132c228808d02b600ac4938481213a05bc1fc8583053d05be27e84510ea20bb436b84671f7e21541ff41678b6e17d20adcbc3082904f6040813d0c9a0b4c36687a90ced04f6040801f027a06d4635413d803e0b4c570806f12d60b3c8f9914f14260de47068e5d0b4e2aac1398a7481370f340eb4081803e01bc169896b01020d9404d837306f22a4457082cf149a295c57183c715be2aec0be8a728137007c5094081822e007c0408a9100de026c8f98e5917e6294a04dc2d3003e020454882cf00de0e1c1bd915f07ae294c8a7809b23e617a204dc7e708be3b22040c2d3003e3b1c0ad80d5010204f404d83d72481026e0ad82d3003e3b1c06a8081027a0c8c297806f22be0b3c8f3845105460bec3f482d31786164c84e809a81030bec3f481671b5e01bc00f92af22be4ac417d8251007605240408a4d1051059e17d815502b60b4c00f8ec707ae490a0adc2fb04a2007c03789bf0b8a044c3f483d314ae0ef46d783d71b6102ae82791d50ece02ac1a88326809301242f787150456120c2cf89cf02b60d240b3816ba506284a0b3c1670bde1c5424189cf0092056c1158349046a06bc238816f02d6063432e858d0ad2157c2ea85cf08a217dc408418d9e9a37cc3c28d1082df15a4827855f0b9e167c356865d0ad2157c2fb85550baa1eac2288777092905ae2b4855f0baa173c22885f722fa1da43b8849482cf17bc0ad80490e2a08ac11a81af139e059c6dc822b06921e1475141678092335a0adc0490bde1c541158235035e120c206859f02de273c7ce815b07061434529415b8bde1c54115816f139e3e742868a12828f3a642c18e76809317bc38a8235028e01242f789cf02de4672024c5ef0e2a120c2cf816f139e3e742b5855f0092056c1188743011e1a0c1ef83d70e022e7417a83a50c7a195a0adc5ef0e2a08d40a3c22b046205bc4e782330512023a09cc34102b64442025c537040101262f785690b8e1d2a003cdbb000e40bc69c40079c0e36ec8f98cc11c06042c0a38df70062322c3ad86f1000e3fbc80f8fa3002213740b34007828e37dc6dd91f31982322c3a986d90eb61bac3a887310b06)))) (q (q (q (ReplayFast.packedGroup 6 0x3b616980b901da1b9a09ac14904ba008409a82c30545006e1ac859d0516006c137418f82b2294a0a4c2c524a1048e0c7822481ef018414540dd8b760b4c53e842501ba106c07b847d0806048c4438791142e12d2091c41b00b60b4c05c8083107a07ac26440f7884a0b4c2dd841b00b603748c780b9088e112c20c8011110e05ec07b850709b60a7207bd0b90a2103762dd8a7d2352106c06e85bb0a6614b441391e908060a6a06ec5bb184210941698a7d01720f647f48ae9142e151c0a781488093037402491e10c9a192416980b90bc617248d8900f0b76037c03984b714aa080c26140dd80920b4c05c85e30b92082452a40738a5a426a024c2d301ba46741c480f70c6619c416980b90d9209ec2c385d503ae048c2eb863904ce0674236854b08d603741eb83dd0092033c3ce8003041d01268ad80730092130c20984ad0622335450941d785a602e407b85870d9218cc2eb867104f61754235897907ba2d3c16881e703ae0a120f3c0d500c209f207bc6c905a602e442d80f683af1e748ad40f7914219ec16980dd236215e406f902f0c021b2414e822d22820f5c405838701ee2a4412081d6831f063c2ee41938b06064c18481e71031063e2ff821b0496063c0ca86268437092c10d85ed0bfe1e940c781970bf1063e1258629006e14fc909818e849718fc12585ec84af095c52f424b9fc6086e2ef821b0c52178401a85ff0bba14fc125425f8b0a32247cf87530ab21e9a12cc843225d092e27b8c88843740bc2f6413da126037a04bc15909a102562d5909306ca0b3c08b82d3020e47cc5e185d3213a086c105813d08e2024c01a84430a6e08e2000c095012e00020b9c17314b108fe0e483c9041d08f600780190efd088e01c87e2838b05ec12181c505123f5209fc13f0011087e10d8e548417082c6a04093812639f210dc83b1c29082e6a9828f1a7507c616492a883bb00ec59d801f2075076603782d481db1adc07641cd9d8e0b4c8b940a7814e203a0e2c2430b8506ee21c8996809f0cfc066833a8013002465a91f31b6100260048d2f205e36c2004c0671bde07046d885891bc6160c6f4810b07fa11843a8875b0e621bac0c68fef1bba0bec1498459216e013c6df80091bca3dec2cf8343151216ec292860505d20b846e941b5804a03720ccc01f01b906360668fee830f07c45aa8e5882fb13e47c44167a20e22da020c0591692007c02041338c42237208fc0cd0fd1046608f882282133eec08b84ce81e300f402d842f010f007c04340cd819a04641928313065a40bc8f9818d036e0374078813302ce04240be82ad01ea21bc1568095149e0e3c2718cf919e61604224417d994632741f48cac8213339c67783e919c103c6195832d06260c9408c80cd205e47cc0c6901f036e037401582fb03b20e1c1bd80f105aa20bc65e87e70212341c6508a8b21061a42084c1e30786328c64e8cad0c120422078c32b065a0c4c1928119019a40bc8f9818d203e00ac0db80dd05f6066465e8cdb04b2164407881e31946327464d8cad071e10ac81b830681e332a40ec8d0f1a06341c6508cf108c21a4430484671a1e340c672881b1a0a04242da80f082cf343c68183e919e104ce67a8d131a3a341c675838f0f6e3fb418340cd819a0c94195902f042614cc19583250b1203340b3902f203e45ac0078969026603742e985d50a4616e48b9829d0d6a023422b888b0522284a0b3d02f06560c9492080cc826740bc0668067064a0cac10540cd819a03740be88cc819b0334192818d02fa40bc2c4811906260cb417d825f05a606d4348839f1afa362c6b58d890b06096c30483e9252206240c881670d8604cc89a88f882fb05f4066832d0656180430187cc82fb061c06682d301ba0c940c68313065a0cac0be839f074a08c426484670a4505f681780cd05a6061c20080dd203e004c192818d06260cb4195817d081a15da0bec40104be16242eb82d300ce2ef424481dd08ce10dc11590af053a0c442ce817d0d1a23920c3c0cd05a603740dd8385116a061c1e192e1143106ee066840105a603742e4901f001e0c940c6806706260cb419581bb0b36104c5a184c90a9e13148b18517093e0a7434a83a503724024509903115c62b743618478837706ec066840104be16242eb901f00260cb419586510aed06ee066819986f60b4440241098caa3222066c0cd205e019c0db40cd84be0c4c192902f031a16240668119065a037416a838706f60e1441788b501ba0d9409983d1030e0edc0dd8109119e2404470890311e623ec0ca86450bb219ba084c56500ce02ec11f84a31afa35ac1598d8304b61c8c084818b0449061e96d88d882330e1c08c413381ba4b6447b41198e4e0c9481791f3065604cc105813303b20cac19291f3205e06341968007023232d465f8c95196e32e465985810331046609981d906560c94817818d065a001c0c381191a6e37d47008dcd0b0a06662308095055a12aa08cc32b064a40bc0c68313026607640c3886f033204646eb8dc9055a45fa08cc32b064a40bc0c6813303b2061c231810b0522240c47485a7055a24041688118830f34bc6e28de31bde37a404a8583021615ba099c32b06260c948f98589205e0634196800704be07140db837b070a04cc0c388b5019a0e7c6978def1bd20b643aa810b0b4e2402066cbc30199) (ReplayFast.packedGroup 6 0x36aa003c00700e20bfc3c440ad8012023a04bc23709650226108820f1922045203ec9e3145e1b4c04489ed05a228cc16788e7146a025c5109087133a44ec3e2807c812f02244f682d106bd0226517808909f6239a044ca2f04aa3edc2a98a3280fb149c515406b80fa401202bcfe912e5015643f89f2808f15e408486b52505010e0678597048607bc0a580ae8067160c0be40318c961682016c8991ced007600e8031199a00b46a2402b80f6023a014c76b0052162c38a401d803a007c006802b005e179c2f982d4805f007c05c8407010e0684451401d801a00ac01780f90066007402d80d2806700ac045402f817200bc08081d5011100be05c802f00b61a0c044867b1096068431b80be805f02e4069401589360202006c82b1a8a00cc6d94009801203343f48267036d00267f48a5700de002416780570b8e03e42be802f22be06da004c25100de0b4c1eb82cf00ae070407c80150086015408b84fd00123fa4023810f011a464438d8aa902aa1a64420827309660fb4535400980aa0b4c00482df00de3fa4062400980de01541eb8015001a4ac40048fe9021d00264f88009052e0fb202ac1b7059e015c07c8015008611c4083806b25061ab49468055102a114c8be80ad0ed101ae006809707ae01ac4ca83c31431025e167805701f2005402183d725120b4c2e9922d1425015616990c88087441c2cc8488802b015c07c82cf07ae01bc169837b0702010c0db801500aa230c03581ad00120ef409f88c880d70b4c29d85d2802b0dec1eb81c104a20054065816880ab01543878e6f1b720c3c8828eaa80ab0b4c0378365154629ac4a58a9313e2176c36385fd0f661ee438b87c925962a3c0c285a303720f5466b8e331b720a540c58191056e048a021c2d307020dec02b80f9059e0f5c037915f2562045c021805511860a7a02ac117053e045c0b380f904a20b4c02a90931782011c1f6871b0ebe05ca02ac06f05a606b400483bd0001010e1bd81c104a200540b480430ae607f2004c9f103a21eec0044035942601ac4b54001a3e6399c8f988670332000401c8117099e16940848fe903ae023c06c805508da06a40d581770eca06f40e58858800347cc43381991cc239ac6a1803508c2023404b8fe900b6022c01d800902261d3c23385370eb61bc44df8001031204e457186c308f50006047813702de000209cc52b14ae01bc00481db0a2e02ec48288fd08f2127c1ef880b070a13142808bc10bce1e4a089c0091a8639b41098710812f3fa40cc811308ce066409c8177012e498c047413987be47cc1698601233a1c0457087930bd5044e0898a1323e6219c52b84c9035204de0c68137011d044e0898a130942219a089c7a50226350c7368e6108ca2b5a09bc16f059e011a089c5870226023c8ce87010f7d044e2c3846f0b76085a069c4850b7e122205fc29107261c5420b84af0e39025e0408a8a80f7034c0e0824d012e01ec08980bf003205040f785968227034c2d2809681a709341f081c1012e02fc35980e71fe201bc397902f19222a2c74a8ff103663f5c405818f00f502fe0088222812f025c03dc0d31fe2284c09c8a910132034c12683e10d6201ec089803b017e04dc14d4113849a01bc1128113143a00f41194139849a01bc0ba815f036608940638233007a219c0a18635229e0b0410d82f881a7034c950806f0fca039c069824d03820e7c0ab8233028200f409c863b00fd086e12683e10d5e0eac0abc15f0449034e7f880d2817f202c7f880d30daa2b8203dc80b00f600ec7f88ae10daa09fc0ab407b849a0f84358903f101601bc0d982250fca08cc10d82a1007a0ecc05f88672046249403d42a18366070426880390b2d0a6e0378f7124ca1d0c0d9429183aa1ce213fcfe322a606ca0e7c1cf1891097e33d86a483b3199c12f41a792ee1f2a043c0870115047601e902d00b204720bbc06f02ee07620d0c5470dbd055e045805910ce284a09bcfcb02ae427a099c1792151044e12680c70e72231203ec07d010614d2087c08f018b0dec066801f059e0f5c8af8117229e044c02b8b0b09fa0314509410b82be0f5c08786030c02042c4058792821706d42a6810f02b20f5c30186011fde06a4260823b02160e7c1688fcb03a204dc4c2831105223354093910a8217043c30081b50a9a0564260814f02ba0f5c03781a1034e1a747f785f71cda0c442568a13035211fc03780b90a9a4a24733813321322cf44d18a91039a295c6a182cb02b6185c085849c821f15340d381a900de06d483287f505be0f5c0878a8b1f963dd443c8a90821f07642e9854d00de3e74892908908d63f2c0708f7b203224a408742799cde388c7318e6504f2332a079c0f31a023ebc3868e58841b045c13f415182a2083214bc2f111b60bd212ec05307360972148d10719a90a3618d90de8513174c5e187f5113d0a0e50b84c485031cec421874c832b0654699427d813247cc6d7423f848e08fa13cd1a108e615443b04265a3523ff2018c0350062325a125c16f144509063fd829c844f432c04c85e3010611142894225844e122a087ca15143223844ca82d9021d086e35783db0751031e126817917b9005e03780b902f63f5480581b100b61f9400b4001820e00040634209898208ec4c2405d80ba251a0f3c6770b2a193c42f41d780724aea0a4c5711109)) (q (ReplayFast.packedGroup 6 0xe040568297009f21e45224047994a07a468c4045836a003c0708045008e0f5c0c68035011e042408381a90ffe230c74c4047801e01140da810905bd01160da8035031a05aa007c03501c206340228089001e013c941400f836a00d40558061031a003c1eb8a22801f00d40c68e95008e172c2e48091001e1804022860301c202e4024846b14a616c43a3825902920f5c18880030d2901860da8a56808f022401a8601008a06340309283015610940508e95008e049c1ee829d01aa139c05b4047806a063404480610142180c9418425001e1804070912501b2014c03c877b008e00640698ad681b300d40c6808900c23a540509283084a02ac30080450d6e02dc8c78332816f295c52980491142040451140a1806a0184044818d2506109408a80648123003c0c680351d2d023610980e2801f06d452b80350c02003c1eb80e1008a06d404780b7031a288c055816a801f00d40708045036a023c0c6816b036a00d4055800f00920634088400f836a0384022808f006a06340b583d7006a003c1a5818d06060dec548400f806a0114301818d01c20e2c16883dd07ae1ff4030808d0d6e06d4509928301560a143c58a57001e00643ce80d91445023601a82d10c06217c0c68061250602260da8a1280c30114070804f8332023a026c303152100d60da804f05a20384509808d011e295c026808908d606342e382150112171c027803501c202340478a57009a11ac0c6806501221b4442f8285089e0f740304091870220cc0d18844806b013404480e1011a023c52b846b009e06341eb82d11fce185c01a88fe811b0114027408981c206340268451009e180c3008089008a2b8c04680ab012216c452b83d707ba0b441bd838701aa1e2c0938285050e49ec007856b0f3a028442240918b62295c54883bf07ae09e2046c04f15c6284c04486010c0606340468ae101222a443c9862b11a90246070808d009a013c5718a1314ae022402286010c06172c2e4818d07ae4a241e180b90706294c4df853702ca210c3f687fd0f3902361c38ae31426295c044818d15220efc06d408981c2013c022808e809f0384048804d839a0384345818d008a0454026808f142624d4046404d81c21a2c0e68a13008a04541688fe7031a023c1eb928907ba179c027804d09124794118839f0a5a0222027c0b92352463c25985bb039a1a2c1688fe707ba0f5c301847d026e0dec02791e502523f4422e831522520a92027c0b92352463c259848d009e11a40b282bd109a095a09bc68b039a179c0618305152104a68f284f1074904568c785e703c2231c24440e1804a0022056c5e50df902460c681b50172284c5458a5705aa3e74081912521120f741eb84670b7611ac3fa8289015a0244188850502523352056c0ad0d0604240f986da812317040e380e1053e0e04252404587120e141eb8153008a3e1c90c811515c6295c54883bf15c218ac738404582a60b441eb86d1070a0dfc1c4800f00260a14022811f035200e4048811520ce048e0e98a44822b0e241c2811481230b443688091022b1b4408a4091823e1804100850b09fa0fb44d74045808a02440ae86d1070a0e2408a846d099104563008792812301141c2809107ae011408a902f02ba0dfc0a9838503a62a4208ac06f210604f2022c18d02ba0112080c329106e0992054c23104561ce416d4073818a02a48a0826102020f2402486a30bc62d3c80785c90b7601cc4fa811511020ed208ac3690c2104061eb80a9818a091c3b18a9d05a2012408080a904ea12fc3648601215a16f445086e5204d04060629141153a01247f781b5018a0b4c0804003848e08fc00190188203023c4f088e5006a185a062c0c5145903a62b085710b760f12069c45108a90346080914e815f00ec04381fb066d01a601d8068814b1894334825e814706ec44e409fa27a3952003c789015e001a048c5d30092099202ec165022900be01d802e807f0c74263403185ca02445014003840607e410290c502ca09240e081ef02b200fc1068031014640bc04f87410ed61c14001805d084605ac5098a9115160e0c18286d1014a03a433a40a590660e2a051c03103f207bc0ac820d02ca092410181c1007e0144051838b030a15cc1a8835503020d3406880cf014a40bc0698123060a4aac43541238572124c1c1852302e1034e941887913e9028e10186cd0ec607e40f780510062056405192c90ded028e10186cd03f207bc0288031038200fc001853d040a080c0e091d11142034c1048adb213500c60fc81ef02b208341018205218a05940e0803f097a04dc02881390ec61b3431986370ce23dc421280a302c6000c030812300620b7a051c1c10032029405186f70a1e26f443784e10a923fdc385413983820e2c2b980cf04c904de25e8fe303f207bc0ac820d040608148628249038200fc04f87410ed61c14001805d0ab6107409b818f05c504de0fc82030382027c001803f040a431438287410ed60174091803105a9048e0e0819c822b01bc05c81230486045439f8bb08247020c212411580de02e411e404383fe010c07c80988227199c74d401b8d62006a06ac22f01a902ae2de80aa821f045c7da410980121c02083c009233904060bc839081f3045c3ca40cb84c6212a062d0830ba502fe285835904b902be180830d1b5901c613e8db9051e) (ReplayFast.packedGroup 6 0x130c2c38265096614b48eb87fb15ce07b40b6803d0671005e00382d30006039c3b7400785a6000c04c8017000e00743f28a3b2575001e30180030132016c16980070ede4aec01d87390a461c2c8f386b70042402a003c003002e19ec04c91f305a600047f491a905a20f6401a829d006e285c3c880f900820b9c01c82f506c2001c423404181320b4c4e54037806a0a741ec8001231e3fa446380030132016c8f982d3017200dc20c82910a4500de7f9817b201606c425d81590a3208e40b88e96806b0f64001809905a200048c791a9002e016c8f982d3006a00dc20c806305ce00e443b81b08073285c3c88084806f00041698035079a037c35b91a91fd2231c00180170cf6180c300809923e602e4201852314c208843b580830d322bb42148a1e806b1adc1ec8003013200048c791a91fd2231c00b867b0c06180402d91f305a600d4201852314c208d407e835b1f7600a40418491018d00a6014869907d500d635b809900b6106403184db050602e404181b11262056441f401d8002037200bc6030c02000c04c805b05a602e400b82710b3e441c03686e9012e3e743ae40178c06180411b85870006026402d91f305a602e42fb80170cba01248f085e30082403c434822d16fe2cd42d985c90b763fa42388f9d0a4600741ec8231044e1e4401b82f5075a0f3c039820b01261a644838a5f0d5200d405a87511cba29dc7cb8433086209dc759403780062fca00bc6030c0208dc2c380030132016c8f982d30f26204c00b876f110e00047f480dd1f761fec01b823506b6298420182d1020900de1698523079a00dc10f8055143e02f46a4403782e2081c10586990e25005e30086030f260cd42c38813046e000c04c805b05a602e490c8d0d0e72089400b859b074e196c04b84010a2a130c0e28538802f000c19a87390c06180411b858701320a7413d87fb00020f641e380170d2a3de48f340298c222bb407940218006136c169876f049a005a000c41b118e17242e582d30172000404f86030c021e4c00180210386100439d8707142e0d5c86f4021883617242e582d30172000404f86030c021e4c010884308120a043a385250c3a402c50b85ac8043000c7f485c90b960b4c05c8001013e180c300879304d211440108007154601e458c89f503121f5c2bb8093023201c2010c2d30172172c2e480031236000420d809904d2027c30186010f263fa402d84510076285c0d28159033e1a74010858d029e032c23b818705a617dc03e89d114ce024c10580c10b5202ec2268e1a8043000c04c841b05a6285c0cf8159034a00ec02d85c90b9602e4000809f0c0618049268a9f008e04ac7f380ed079e039a000c41b0c0618042e485cb05a602e4001809900b61c34000856b038608ec11b833d0076285c0d284e5033e0534014924c80030b4c2e585c90c02180c0508003013202e420d85e3014e1c3402d840105ae008443b8037035e000445c816c8003172c00185c905a602e420d80a10132178c300860300b61c347f480a708021cec16b8021006e204c0d7887723f6130c236853705a2039c00080f3108a06fa000c0030fd64aac89880710002082c27e81e3136900de16980030132172c386887706720f1c169841b0006028404c85c90c02180c20082d710ee1a54295815b0986226c01c8037117211da01bc0030b96028404c870d05a6106c2e480b90bc61804301805b1fd2029c200873b05ae008443b83390d2a14ac261889b0166127c1d786250d020fec01b842900fa278451886c30d361f643ed87830e421354158843d140d00de00180a10132106c02d860308020b5c2e482d30172178c30085cb0e1a3fa4053873b004214ac43b84c3113600e404381890672010c24f84f5075e1894340840500ce0bec1fd8451006e266403e88e513c228c4361869b0fba1bcc53d87ce806f000c049823900e200dc3a7875b0eae1bfc3c68799028a13cc27785210242497c26c86c30f5e1e02010c877004101e6214818700f9008605c833d06820e6c137801300421e440548078814f02e4001865301920df41ae916f0452285c1f088130e0d0286463841a813f000c2f1409d8d424162048d107043d023652980f2811335d41498ca480c30184769407987b2203a030cee5052633aa02bceb519fe33741478d1a80ab39dc027c0030c0d01361a0833d078e4592023c06f0172040c0538182808b19ec502809f154501062de85e30e91006e14687391081006600d85ae802300640088086806b015c02a837306da2a1a00dc8d106f22442007c09900073fa40da80e1001e0f5c1ef80450156063401a8003011e18b4020805902120dfc51181230bca1dea001c045001e038416a82c9058e0f5c1ee83df0156063401a80030036288c0308389070a2f04027401b808a003c07082d5058e11b48349191221a07da001c045001e038416a82c707ae0f740c68035008e000c1bd83510696093c0ef804c800700d4007818d008a03841eb8047028e0b5416482c707ba0f7c2e98bc30fea1144886828b01ee093c0ef915b0f3a000c00d83031cce39dc74b8e41016236d2030c045001e038416a82c9058e0f5c1ee83df031a00d445a8d1b0fce0e1c056804f8186013a023c045001e038416a82c9058e0f5c1ee80ab031a00d45118e67011a027408588b51a36011c3f380f5070e))) (q (q (ReplayFast.packedGroup 6 0x6c4041812d005a15ec028806b0fea0bda00acfe90013000c003c099000b0024030801d000600140ac82250029001603d80010fea01848f98003079e0f640448bc10076006c002803500890016030807b000e00141e7801d21020c4201dc06100f600043fa83cf07b2000c063803b00be01cc43281eb00b2019a02fc007000a018403d80010fea0f3c0448bc107b247cc0018035008a28148b38367028201c40404007800a018403d80010fea0f3c0448bc107b60f648f98003010e2a8c60d80070266459c1cd801b03620144177803b00be00d474b400580c201ec00087f5079e02245e0801d08da119c046800481130f6400080030cf62d3c3e38feb00361a24118810d005901ee047896b02be023c4b5807b0112131203dc08902be031c03d408f83120022044c001011200d45e187f5007a02367ce802c8113000403091f3003a11440018089140a1f1c18e8feb066a051c02a929907f21d4c36c808b001203441638225021a0f64254408b9d2a395474c8f891c2902260018bf315c101ee8f980030099018e000802c80c3000c03d8060800b0004001867b006a00145028062810f27f42758f690cd23d8a009c5370025021600085cf248a1fda031c06314b5020627f81ce80531fc410f40218226395200ac029002a008203ec01510ed01e6014813a8033005400c406b805201aa039c029052101c601481a080df00a40a8406d8052028a034c01503bd019e014853480c700543aa4061802a1dba005c0150015017e014876a80b700544684057802a213a024c0150f21011e00a85ae808700a430a4041802a1a1a01ec029096500e601492dc806f00a439b4035802a2a2a019c015122100c60148566805f00a429e402d802a0b52015c015121d00a600a80b8804f0a2c32c8702801300240474025821e0262010c537211a091437a401f9f16031a00ac0030132002600f80090042007c00a806f255e045c169867b16ba174c1448bc301390056013802105a647cc5ae8bc3002a009410f8059169e0a2a013c2530043008446690cd0a620086010806f0022007c95892af0052009c04082cf02ce45bc169802b094a3972013c11b0102007c03787e9007a03c4072853d002a498c21a86b30a12026c013402b82fe1a5c4aa40298042020400f806f05a602345298029142a2b941bc896c805301bc00f8709059e059c8f992b500fa27744f48a19006205fa010c029004200ac01682cf01220092016d125004a059c10f402b803e01bc01e80f10e6a1af424d4021804200a6167914f004a47cc10f4021803e0084037802515c2169c790809506f21c2416782e504310096012805e8043000c01482d3018a1cf408b802105a6087406280290e7a087c02c806d07b6092a014c2cf00060b4c0108a4d17921b3406281e723e6015a010c2d3043a03140108029205e0b4c10e80c50042000c01482cf04a2147c8f98bc3046221cc02b4029859e092c08b873d250620c4004402180420f1c169821d059e0f5c062802903ca47cc02b8061220e107c55e829914e900a6169873d0632087a010c2d3059e0f5c062806f00421cf400f87091ca9008607787e900ad004e0b28341067a0f2c01f4007849a0e5c09a40059a9600141358012800b00148f98006802704bc6d28013000a35d46d181d91b1d004e0028d7505f60c348f88d32800b03346d180051b1e4194867811f04d23e1c6998da5194a158c009802104b60d0c17a8d6c800b368c0028d9f1a9619943358da51aea1e946528fe3032900866c7842b034e1d446af87310c160fbc6b640059b3e00840028da5032e34cc7f1819b194a065c69981890052363a002c1891b1e000c6ba8197033634cc6528005005300b40ee8d5f0066368a002c0031aea066c65281971a66062408e8d5f1aea363c0348d83061600146b6831f014900860018d74803b174c000c02105a602e40018029005e178c00e85cb000203cc570803715521dbc04c835700b2022c01d80c680030b4c05c86010c0600a401780030bc600742e58a5715c22b8c361800108d6119c01a800f0c2623fc8f989bf0f0e2b7401c80590ee6068445d400180060b4c3b7801d05a600a45718003017200bc2f18ae10d86000430086030b96295c136800f11fe01040c78243005501064df878715ba14ac23787e5223500e652b876f1426184c210820a806f0dbc509401d803a00a40e680010c02122416980b900060a4401ac00306a500be00e800105a602e42e480e9039900a6001860320ce0d4a00ec003001e013c00e86c923c2403c3278029024a087a014c04f003a012416980b9000600042f185bb005a01542fb8e991d061a642c7401d8002106c001800f009e0074301860100521e4a015c6cf036100a61698fe905a21dbc015831d01a2087c509401d803a0086000841a803b000c33d8a051fd22b8200bce9903b23a6a003c0891b450006010801d002e0004001918f000e106402d8098800f000c04c91f3002e000400e86011fd2001c16980b9000600d42b085870bc60b4c06f802f0682132457480e7005100d600b80010c06001c00185d50b76148c11583e0803b007400b800705a6285c00180e6803b005c000801d1fd2008429c82a50986161c26d82408043001c0018a9c803b005c205840900061a8c000800705a643ac256809923523fa405c8003098a) (ReplayFast.packedGroup 4 0x59412383cd176a084c3da80988017161c001867b000e00041e6800a800b00740ad8011058e0b2400280011786001c0078003003615fc2c38589002e0084244840f0cfe009a010c005001e132c0008003006a019472a8cd11d323a0c01080ea80370014007801d0002000c2e780850b7600d423780551f9a035c0678e551d2e00bc03481f519a23a646da81931ccd0046003800300221acc9614011801e000c8b78007003a0b34118822b01fe03ec01b806f0096035c01b80fb01fe08d401c803f00f1003e003800f001201f40048001003a00ec5e1801b005a0044021895a80370004001815f0e7209340168099018e01445149023010600c42c38022802f035c0b0401580aa395494c8016800f018c00a84251fd2001c001867b003600048f980450092001c00e807721123e74233800100e901260c38032800f00040038feb0f8e0f6c5e087a9178616ec5a7864d002a018c40e924c800f3fa40018007000200742c3800317822f0c3fa86cd12120f84115806d2499006e00d804900760bd2024c12d0262000c028804901310146001824d0361006e00a80010fea006c5a78ffc8037000400d8003013201448b7801d068e002c057870680a3006c0018099009200040f88b4f220a002c1ed80be807700043fa401b8002000c7e58179049a)) (q (ReplayFast.packedGroup 3 0x54811801708da12fc006801900ae0104019805b00220de41058e5d0176169c015401980aa022c87183f2802f00045e1801d0006003c003801300161fd401e8005004a11ba00acfa722de12e4589846e8027057c0bd80508017002400382fb0006002c009807d0029004e00580118002011a005c009003a1094005800f22c6000c0038bf300021fd403e80110992131400c801f00990046001802900fa087c8f58659068207c43f783db00a5002e001800717e600040c380331ca90016003800f003a00040018005079607248f5807f0b0e16240094005800200b400e8537000e001402e801d02b60004001800b248a) (ReplayFast.packedGroup 1 0x3fa4027800f00124bcc00780070012004c00e800117861fd4002845100062fcc005803d084a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27439 : (runProg 6 (evenMask 217) (s27439,get4 s27439 0) p27439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h48 h84 h86 h88 h96 h98 h104 h106 h108 h116 h118 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s27439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4034 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z712,(R Z5245 u84 84),Z712,Z712⟩,⟨(R Z1789 u36 36),Z6452,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z7155 u104 104) u116 116),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z180,(R Z4454 u48 48),Z180,Z180⟩,⟨Z943,Z5506,Z943,Z943⟩,⟨Z2022,(R Z6664 u116 116),Z2022,Z2022⟩,⟨Z3124,(R Z7257 u18 18),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z344 79),(R Z4865 u36 36),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1292,(R Z5857 u48 48),Z1292,Z1292⟩,⟨Z2327,(R Z6824 u108 108),Z2327,Z2327⟩,⟨Z3434,(R Z7617 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z555 79),(R Z5047 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1427 96),Z6140,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2543 49),Z6984,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4134,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z737 15),(R Z5283 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),(R Z6508 u104 104),(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R u113 Z2958 113),(R Z7190 u18 18),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4600,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1065,(R Z5581 u48 48),Z1065,Z1065⟩,⟨Z2095,Z6720,Z2095,Z2095⟩,⟨(R Z3202 u54 54),(R Z7282 u18 18),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4920 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1323,Z5968,Z1323,Z1323⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z6877 u108 108),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3531,(R (R Z7670 u104 104) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z594,(R Z5074 u86 86),Z594,Z594⟩,⟨Z1492,(R Z6199 u18 18),Z1492,Z1492⟩,⟨(R Z2645 u116 116),(R Z7018 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4216 u36 36) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u15 Z763 15),(R Z5332 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,(R Z6555 u98 98),Z1911,Z1911⟩,⟨(R u63 Z3019 63),(R (R Z7220 u18 18) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z264,(R Z4696 u48 48),Z264,Z264⟩,⟨(R u88 Z1156 88),(R Z5676 u48 48),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6747,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7359 u98 98) u116 116),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4962 u48 48),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1340,Z6032,Z1340,Z1340⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6905 u18 18),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3591,Z7722,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z632 15),(R Z5154 u36 36),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1519,Z6244,Z1519,Z1519⟩,⟨(R u113 Z2739 113),Z7067,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4348,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5393 u48 48) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1937,(R Z6612 u108 108),Z1937,Z1937⟩,⟨Z3080,(R (R Z7238 u18 18) u98 98),Z3080,Z3080⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4774 u36 36) u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1259,(R (R Z5784 u36 36) u48 48),Z1259,Z1259⟩,⟨(R Z2236 u108 108),Z6780,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3328,(R Z7465 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z502,Z4999,Z502,Z502⟩,⟨(R Z1392 u95 95),Z6087,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2526 113),(R Z6929 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3645,(R (R Z7831 u104 104) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z685,(R (R (R Z5204 u48 48) u84 84) u86 86),Z685,Z685⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6328,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u63 Z2826 63),Z7117,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4084 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z717,(R (R Z5254 u48 48) u84 84),Z717,Z717⟩,⟨Z1799,(R Z6468 u104 104),Z1799,Z1799⟩,⟨(R u49 Z2921 49),(R Z7173 u18 18),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z189,(R Z4468 u126 126),Z189,Z189⟩,⟨(R Z966 u84 84),(R Z5517 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2028 u104 104),(R (R Z6680 u108 108) u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3140 63),(R Z7264 u18 18),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z360,(R Z4879 u48 48),Z360,Z360⟩,⟨Z1300,(R (R Z5865 u48 48) u126 126),Z1300,Z1300⟩,⟨Z2339,(R Z6834 u108 108),Z2339,Z2339⟩,⟨Z3460,(R Z7638 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z565,(R (R Z5053 u48 48) u126 126),Z565,Z565⟩,⟨(R u96 Z1439 96),(R Z6152 u108 108),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6989 u116 116),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4142,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z743 79),(R Z5301 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,Z6520,Z1873,Z1873⟩,⟨Z2976,(R Z7194 u18 18),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z233 65),Z4616,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1074 u86 86),(R (R Z5613 u36 36) u48 48),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2107 u42 42),Z6727,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3240 63),(R Z7289 u18 18),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4927 u36 36) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R Z5991 u98 98),Z1327,Z1327⟩,⟨Z2378,Z6886,Z2378,Z2378⟩,⟨Z3538,(R Z7681 u108 108),Z3538,Z3538⟩⟩,⟨⟨Z605,Z5100,Z605,Z605⟩,⟨(R Z1496 u95 95),(R (R Z6207 u18 18) u104 104),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2668 u36 36),(R Z7035 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4240 u48 48) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z788 79),(R (R Z5342 u36 36) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1919,(R Z6567 u98 98),Z1919,Z1919⟩,⟨(R u127 Z3045 127),(R (R Z7224 u18 18) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z272,(R (R Z4718 u48 48) u126 126),Z272,Z272⟩,⟨(R u88 Z1162 88),Z5700,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6752 u18 18),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u127 Z3295 127),(R (R Z7389 u108 108) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4967,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1366,Z6052,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6909 u18 18),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3596,(R Z7731 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z647 79),(R Z5168 u48 48),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 Z1529 96),Z6260,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u118 Z2782 118),(R Z7075 u104 104),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3860⟩⟩,⟨⟨⟨Z146,Z4374,Z146,Z146⟩,⟨(R (R Z912 u84 84) u86 86),(R Z5415 u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1959,(R Z6620 u116 116),Z1959,Z1959⟩,⟨Z3087,(R Z7242 u18 18),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4789 u36 36) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1265,(R Z5803 u48 48),Z1265,Z1265⟩,⟨Z2241,Z6785,Z2241,Z2241⟩,⟨Z3357,(R Z7487 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z506,(R Z5015 u36 36),Z506,Z506⟩,⟨Z1397,Z6099,Z1397,Z1397⟩,⟨(R u113 Z2530 113),Z6959,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3663,(R Z7850 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z691,(R (R Z5212 u36 36) u84 84),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6404,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2841 127),(R Z7121 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4100,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z721,(R (R Z5272 u36 36) u84 84),Z721,Z721⟩,⟨Z1812,(R Z6484 u116 116),Z1812,Z1812⟩,⟨(R u113 Z2940 113),(R (R Z7178 u18 18) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4508,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z980,(R (R Z5547 u36 36) u48 48),Z980,Z980⟩,⟨Z2040,(R Z6707 u116 116),Z2040,Z2040⟩,⟨(R u127 Z3165 127),(R (R Z7269 u18 18) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4899 u48 48),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1311,(R Z5872 u126 126),Z1311,Z1311⟩,⟨Z2344,(R Z6840 u98 98),Z2344,Z2344⟩,⟨Z3498,(R (R Z7645 u98 98) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z576,(R Z5058 u84 84),Z576,Z576⟩,⟨Z1469,(R Z6172 u18 18),Z1469,Z1469⟩,⟨(R u49 Z2598 49),(R Z6997 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4174 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z748 79),(R (R (R Z5309 u48 48) u84 84) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,(R Z6536 u98 98),Z1894,Z1894⟩,⟨(R Z2990 u42 42),(R Z7198 u18 18),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z244,(R Z4636 u48 48),Z244,Z244⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5628 u48 48),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u106 Z2113 106),Z6732,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3249 127),Z7332,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4936 u84 84) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1331,(R Z6003 u104 104),Z1331,Z1331⟩,⟨(R u106 Z2385 106),(R Z6891 u98 98),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3553,(R Z7691 u98 98),Z3553,Z3553⟩⟩,⟨⟨(R Z614 u108 108),(R Z5111 u48 48),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1505,(R (R Z6215 u18 18) u108 108),Z1505,Z1505⟩,⟨(R Z2673 u36 36),(R Z7042 u18 18),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4258 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z5361 u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1924,Z6580,Z1924,Z1924⟩,⟨(R u127 Z3056 127),(R Z7229 u18 18),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z284,(R Z4747 u48 48),Z284,Z284⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5707 u126 126),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2193,(R (R Z6757 u18 18) u104 104),Z2193,Z2193⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7426,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z491,Z4976,Z491,Z491⟩,⟨Z1375,(R Z6064 u98 98),Z1375,Z1375⟩,⟨(R Z2504 u104 104),(R Z6913 u18 18),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3632,(R (R Z7745 u98 98) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z658 79),(R Z5188 u48 48),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6280,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 (R Z2802 u86 86) 118),Z7095,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,Z3868⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4400,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z917,Z5452,Z917,Z917⟩,⟨Z1977,(R (R Z6636 u104 104) u108 108),Z1977,Z1977⟩,⟨Z3101,(R Z7247 u18 18),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z320 15),(R Z4822 u48 48),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1282,Z5814,Z1282,Z1282⟩,⟨(R (R Z2266 u36 36) u42 42),Z6807,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3380,(R Z7573 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z5020 u36 36) u126 126),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1404,Z6108,Z1404,Z1404⟩,⟨(R u113 Z2534 113),(R Z6972 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3690⟩,⟨⟨Z703,(R (R Z5225 u36 36) u84 84),Z703,Z703⟩,⟨(R (R Z1733 u36 36) u42 42),Z6419,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u127 Z2850 127),Z7127,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z730 15),(R (R (R Z5276 u36 36) u84 84) u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,Z6500,Z1817,Z1817⟩,⟨(R u113 Z2952 113),(R Z7184 u18 18),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4574 u36 36) u48 48),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1025,(R Z5558 u126 126),Z1025,Z1025⟩,⟨(R Z2053 u36 36),Z6715,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z3198 u54 54),(R (R (R Z7275 u18 18) u104 104) u116 116),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4911 u36 36),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1319,Z5956,Z1319,Z1319⟩,⟨Z2356,(R Z6865 u104 104),Z2356,Z2356⟩,⟨Z3517,(R Z7660 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z582,(R (R Z5069 u48 48) u84 84),Z582,Z582⟩,⟨Z1479,(R Z6188 u18 18),Z1479,Z1479⟩,⟨(R u113 Z2633 113),Z7010,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4190 u84 84) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z755 79),(R (R Z5317 u36 36) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1900,(R (R Z6544 u98 98) u104 104),Z1900,Z1900⟩,⟨(R u106 Z3007 106),(R Z7216 u18 18),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z259,Z4684,Z259,Z259⟩,⟨(R Z1150 u24 24),(R Z5652 u126 126),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2168 106),(R Z6741 u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3254 127),(R Z7346 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4948 u48 48) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1335,Z6016,Z1335,Z1335⟩,⟨(R Z2398 u126 126),Z6900,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3572,(R (R Z7713 u104 104) u108 108),Z3572,Z3572⟩⟩,⟨⟨Z618,(R Z5128 u36 36),Z618,Z618⟩,⟨Z1509,(R (R Z6223 u18 18) u116 116),Z1509,Z1509⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z7050 u18 18) u116 116),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4308 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5379 u36 36) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1929,Z6600,Z1929,Z1929⟩,⟨(R u127 Z3063 127),(R (R Z7233 u18 18) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4758 u36 36),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1236,(R (R Z5764 u36 36) u48 48),Z1236,Z1236⟩,⟨Z2215,(R Z6763 u18 18),Z2215,Z2215⟩,⟨Z3320,Z7436,Z3320,Z3320⟩⟩,⟨⟨(R u106 Z498 106),Z4988,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1382,(R Z6076 u104 104),Z1382,Z1382⟩,⟨(R u49 Z2515 49),Z6920,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3639,(R Z7799 u104 104),Z3639,Z3639⟩⟩,⟨⟨Z671,(R (R Z5194 u84 84) u86 86),Z671,Z671⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6308,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u63 Z2814 63),Z7101,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3876⟩⟩,⟨⟨⟨Z172,(R Z4420 u126 126),Z172,Z172⟩,⟨Z925,Z5479,Z925,Z925⟩,⟨Z1990,(R Z6651 u104 104),Z1990,Z1990⟩,⟨(R Z3120 u108 108),(R (R Z7251 u18 18) u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4859 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,(R Z5833 u48 48),Z1287,Z1287⟩,⟨Z2313,(R Z6815 u116 116),Z2313,Z2313⟩,⟨Z3413,(R Z7588 u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z544 79),(R Z5032 u48 48),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1414,Z6128,Z1414,Z1414⟩,⟨(R u113 Z2538 113),Z6978,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3697⟩,⟨⟨Z708,(R (R Z5234 u84 84) u126 126),Z708,Z708⟩,⟨(R Z1737 u42 42),(R Z6432 u108 108),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2865,Z7144,Z2865,Z2865⟩,(R Z4009 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4036 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z714,(R (R Z5248 u36 36) u84 84),Z714,Z714⟩,⟨Z1796,(R Z6456 u98 98),Z1796,Z1796⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z7157 u104 104),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨Z182,(R Z4456 u48 48),Z182,Z182⟩,⟨Z961,(R Z5507 u126 126),Z961,Z961⟩,⟨(R Z2024 u104 104),Z6672,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3127 63),(R (R Z7258 u18 18) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4866 u36 36),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1294,(R Z5858 u48 48),Z1294,Z1294⟩,⟨Z2330,(R Z6829 u98 98),Z2330,Z2330⟩,⟨Z3451,Z7622,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z556 79),Z5049,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1430,(R Z6143 u104 104),Z1430,Z1430⟩,⟨(R u49 Z2544 49),(R Z6985 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4136,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z738 15),(R (R Z5284 u84 84) u126 126),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6512,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2961,(R Z7191 u18 18),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z226 65),Z4604,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),(R Z5582 u48 48),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2096,(R Z6721 u98 98),Z2096,Z2096⟩,⟨(R u63 Z3234 63),(R (R (R Z7284 u18 18) u108 108) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4921 u84 84) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1324,Z5980,Z1324,Z1324⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6882 u116 116),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3533,(R Z7672 u104 104),Z3533,Z3533⟩⟩,⟨⟨Z599,(R (R Z5078 u36 36) u86 86),Z599,Z599⟩,⟨Z1493,(R Z6200 u18 18),Z1493,Z1493⟩,⟨Z2654,(R (R Z7019 u104 104) u116 116),Z2654,Z2654⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4230 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z785 79),(R Z5335 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1912,(R Z6556 u98 98),Z1912,Z1912⟩,⟨(R u63 Z3024 63),(R Z7221 u18 18),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z267,(R Z4712 u48 48),Z267,Z267⟩,⟨(R u88 Z1158 88),(R Z5683 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6748 u18 18),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u63 Z3265 63),(R Z7361 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4963,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1341,(R Z6035 u18 18),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6906 u18 18),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3593,(R (R Z7724 u108 108) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z634 15),(R Z5155 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1520,Z6248,Z1520,Z1520⟩,⟨(R u113 Z2743 113),Z7070,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4354 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5404 u48 48) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1939,Z6615,Z1939,Z1939⟩,⟨Z3083,(R Z7239 u18 18),Z3083,Z3083⟩⟩,⟨⟨(R Z299 u86 86),(R Z4775 u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1260,(R (R (R Z5785 u36 36) u48 48) u126 126),Z1260,Z1260⟩,⟨(R Z2237 u108 108),Z6781,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3351,Z7467,Z3351,Z3351⟩⟩,⟨⟨(R u106 Z503 106),Z5000,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1393 u95 95),Z6088,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2527 113),Z6933,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3647,(R (R Z7843 u108 108) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z688,(R (R Z5206 u84 84) u86 86),Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6336,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2834 127),(R Z7118 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4086,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z718,(R Z5256 u84 84),Z718,Z718⟩,⟨Z1800,Z6472,Z1800,Z1800⟩,⟨(R u49 Z2927 49),(R Z7175 u18 18),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4498 u48 48),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z967 u84 84),(R Z5522 u36 36),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2029,(R Z6688 u108 108),Z2029,Z2029⟩,⟨(R u127 Z3162 127),(R (R Z7265 u18 18) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z366,(R Z4890 u48 48),Z366,Z366⟩,⟨Z1301,(R Z5869 u48 48),Z1301,Z1301⟩,⟨Z2341,Z6835,Z2341,Z2341⟩,⟨Z3462,(R Z7640 u116 116),Z3462,Z3462⟩⟩,⟨⟨Z567,Z5054,Z567,Z567⟩,⟨(R Z1444 u84 84),Z6156,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2576 113),Z6991,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3727⟩⟩,⟨⟨⟨Z35,(R Z4152 u36 36),Z35,Z35⟩,⟨(R u79 Z744 79),(R Z5305 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,(R Z6524 u116 116),Z1885,Z1885⟩,⟨Z2978,(R (R Z7195 u18 18) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z237 65),(R Z4620 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1075,(R Z5614 u36 36),Z1075,Z1075⟩,⟨(R Z2108 u42 42),(R Z6728 u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3244 63),(R (R Z7291 u18 18) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4928 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1328,(R Z5992 u98 98),Z1328,Z1328⟩,⟨(R u106 Z2379 106),Z6888,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3540,(R Z7682 u116 116),Z3540,Z3540⟩⟩,⟨⟨Z608,Z5103,Z608,Z608⟩,⟨(R Z1497 u95 95),(R (R Z6208 u18 18) u104 104),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2670 u36 36),(R Z7037 u18 18),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4242 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u79 Z789 79),(R (R Z5348 u48 48) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1920,(R Z6568 u98 98),Z1920,Z1920⟩,⟨(R u127 Z3049 127),(R Z7226 u18 18),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z275,(R (R Z4720 u48 48) u126 126),Z275,Z275⟩,⟨(R u88 Z1165 88),(R Z5703 u48 48),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2189,(R Z6753 u18 18),Z2189,Z2189⟩,⟨(R u127 Z3296 127),(R Z7396 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z486,(R Z4969 u36 36),Z486,Z486⟩,⟨Z1369,Z6056,Z1369,Z1369⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6910 u18 18) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3603,(R (R Z7741 u98 98) u104 104),Z3603,Z3603⟩⟩,⟨⟨(R u79 Z648 79),(R Z5179 u48 48),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1532,Z6264,Z1532,Z1532⟩,⟨(R u118 Z2791 118),(R Z7077 u108 108),(R u118 Z2791 118),(R u118 Z2791 118)⟩,Z3861⟩⟩,⟨⟨⟨Z158,(R Z4384 u36 36),Z158,Z158⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5421 u36 36),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u118 Z1960 118),Z6628,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3091,(R (R Z7243 u18 18) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4795 u48 48) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1267,(R Z5807 u48 48),Z1267,Z1267⟩,⟨Z2252,(R Z6786 u104 104),Z2252,Z2252⟩,⟨Z3359,Z7567,Z3359,Z3359⟩⟩,⟨⟨Z512,(R (R Z5017 u36 36) u48 48),Z512,Z512⟩,⟨Z1398,Z6100,Z1398,Z1398⟩,⟨(R u113 Z2531 113),Z6960,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3665⟩,⟨⟨Z694,(R (R Z5218 u48 48) u84 84),Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6408,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2846 127),Z7122,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4105 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z722,(R (R (R Z5273 u36 36) u48 48) u84 84),Z722,Z722⟩,⟨Z1813,Z6492,Z1813,Z1813⟩,⟨(R u113 Z2943 113),(R Z7180 u18 18),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z194,(R Z4556 u36 36),Z194,Z194⟩,⟨Z990,(R Z5548 u36 36),Z990,Z990⟩,⟨Z2046,(R Z6708 u116 116),Z2046,Z2046⟩,⟨(R u127 Z3166 127),(R (R Z7272 u18 18) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4900 u48 48) u126 126),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1316,Z5882,Z1316,Z1316⟩,⟨Z2345,(R (R Z6841 u98 98) u104 104),Z2345,Z2345⟩,⟨Z3505,(R (R Z7647 u98 98) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z579,(R Z5061 u84 84),Z579,Z579⟩,⟨Z1470,(R Z6175 u18 18),Z1470,Z1470⟩,⟨(R u49 Z2607 49),(R (R Z6998 u98 98) u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4176 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z750 79),(R Z5310 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,(R Z6539 u98 98),Z1896,Z1896⟩,⟨(R u106 Z2994 106),(R (R Z7199 u18 18) u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z247,Z4676,Z247,Z247⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),(R Z5639 u48 48),(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R (R Z1102 u18 18) u24 24) u54 54)⟩,⟨(R u106 Z2115 106),Z6733,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3250 127),Z7335,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4938 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1332,Z6008,Z1332,Z1332⟩,⟨(R u106 Z2387 106),(R Z6894 u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3557,Z7697,Z3557,Z3557⟩⟩,⟨⟨(R Z615 u108 108),(R Z5114 u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1506,(R (R Z6216 u18 18) u108 108),Z1506,Z1506⟩,⟨Z2700,(R (R Z7043 u18 18) u98 98),Z2700,Z2700⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4292 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z793 79),(R (R Z5373 u36 36) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1925,(R Z6584 u108 108),Z1925,Z1925⟩,⟨(R u127 Z3057 127),(R Z7230 u18 18),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z286,Z4749,Z286,Z286⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5753 u36 36),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2198,(R (R Z6759 u18 18) u108 108),Z2198,Z2198⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7427 u104 104),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4978 u126 126),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1376,Z6068,Z1376,Z1376⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6914 u18 18) u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3633,(R (R Z7750 u98 98) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5189 u48 48) u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6284 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z7096,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩,Z3873⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4404,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z922,(R (R Z5469 u36 36) u48 48),Z922,Z922⟩,⟨Z1978,(R Z6640 u104 104),Z1978,Z1978⟩,⟨Z3110,(R (R Z7248 u18 18) u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z328 79),(R Z4828 u36 36),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1283,Z5823,Z1283,Z1283⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),(R Z6808 u98 98),(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,⟨Z3397,(R Z7575 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z531 15),(R Z5025 u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1408,Z6112,Z1408,Z1408⟩,⟨(R u113 Z2535 113),Z6974,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3691⟩,⟨⟨Z704,(R Z5226 u84 84),Z704,Z704⟩,⟨(R (R Z1734 u36 36) u42 42),Z6420,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u127 Z2852 127),(R Z7129 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4120 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z731 15),(R Z5279 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),Z6503,(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2953 113),(R (R Z7185 u18 18) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4576 u36 36) u48 48),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1048,(R Z5562 u48 48),Z1048,Z1048⟩,⟨(R (R Z2055 u36 36) u48 48),Z6716,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R Z3199 u54 54),(R (R Z7277 u18 18) u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4917 u48 48),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1320,Z5960,Z1320,Z1320⟩,⟨Z2357,(R (R Z6866 u104 104) u116 116),Z2357,Z2357⟩,⟨Z3521,(R Z7664 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z585,(R Z5070 u84 84),Z585,Z585⟩,⟨Z1480,(R Z6192 u18 18),Z1480,Z1480⟩,⟨(R u113 Z2634 113),Z7012,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4198 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z5323 u48 48) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1901,(R Z6548 u98 98),Z1901,Z1901⟩,⟨(R u106 Z3011 106),(R (R Z7217 u18 18) u98 98),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z261,Z4688,Z261,Z261⟩,⟨(R Z1151 u24 24),(R (R Z5668 u36 36) u48 48),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2169 106),(R Z6743 u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3255 127),Z7349,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z455,(R Z4950 u86 86),Z455,Z455⟩,⟨Z1337,(R Z6020 u116 116),Z1337,Z1337⟩,⟨Z2401,(R Z6901 u18 18),Z2401,Z2401⟩,⟨Z3575,(R Z7714 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z621 15),Z5136,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R (R Z6224 u18 18) u116 116),Z1510,Z1510⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7052 u18 18),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4316,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5380 u36 36) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1931,(R Z6604 u104 104),Z1931,Z1931⟩,⟨Z3068,(R Z7234 u18 18),Z3068,Z3068⟩⟩,⟨⟨Z295,(R Z4764 u48 48),Z295,Z295⟩,⟨Z1238,(R (R Z5775 u36 36) u48 48),Z1238,Z1238⟩,⟨Z2229,Z6768,Z2229,Z2229⟩,⟨Z3324,(R Z7445 u98 98),Z3324,Z3324⟩⟩,⟨⟨Z499,Z4989,Z499,Z499⟩,⟨(R Z1388 u95 95),Z6080,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2518 49),Z6921,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3641,(R (R Z7800 u104 104) u116 116),Z3641,Z3641⟩⟩,⟨⟨Z676,(R (R Z5195 u84 84) u86 86),Z676,Z676⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z6311 u98 98),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u63 Z2815 63),Z7106,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3877⟩⟩,⟨⟨⟨Z174,Z4422,Z174,Z174⟩,⟨Z939,(R Z5484 u48 48),Z939,Z939⟩,⟨Z2015,(R Z6652 u104 104),Z2015,Z2015⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R (R Z7252 u18 18) u98 98) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4860 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1288,(R (R Z5834 u48 48) u126 126),Z1288,Z1288⟩,⟨Z2318,Z6817,Z2318,Z2318⟩,⟨Z3417,(R Z7591 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z545 79),Z5033,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 Z1421 96),(R Z6132 u98 98),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2539 113),(R Z6979 u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3699⟩,⟨⟨Z709,(R (R Z5237 u36 36) u84 84),Z709,Z709⟩,⟨Z1765,Z6436,Z1765,Z1765⟩,⟨Z2876,Z7151,Z2876,Z2876⟩,(R Z4012 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4052,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z715,(R Z5249 u84 84),Z715,Z715⟩,⟨Z1797,Z6460,Z1797,Z1797⟩,⟨Z2912,(R (R Z7164 u108 108) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z185,Z4460,Z185,Z185⟩,⟨(R Z964 u84 84),(R Z5511 u36 36),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2025 u104 104),(R Z6675 u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3128 63),(R Z7259 u18 18),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z349,(R (R Z4867 u36 36) u126 126),Z349,Z349⟩,⟨Z1295,(R (R Z5859 u48 48) u126 126),Z1295,Z1295⟩,⟨Z2331,Z6831,Z2331,Z2331⟩,⟨Z3456,(R (R Z7624 u108 108) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z557 79),(R Z5051 u48 48),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1432 96),(R Z6144 u104 104),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u49 Z2549 49),Z6986,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4138,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z741 15),(R (R Z5288 u48 48) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R Z6516 u108 108),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116)⟩,⟨Z2965,(R (R Z7192 u18 18) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z227 65),(R Z4608 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),(R (R Z5583 u48 48) u126 126),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2104 u42 42),(R Z6724 u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3235 63),(R (R Z7286 u18 18) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4923 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1325,Z5984,Z1325,Z1325⟩,⟨(R u106 Z2375 106),(R Z6884 u18 18),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3534,(R Z7678 u108 108),Z3534,Z3534⟩⟩,⟨⟨Z602,(R (R Z5084 u48 48) u86 86),Z602,Z602⟩,⟨(R Z1494 u95 95),(R Z6203 u18 18),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2656,(R Z7021 u104 104),Z2656,Z2656⟩,Z3793⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4232 u84 84),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u79 Z786 79),(R (R Z5336 u48 48) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1913,(R (R Z6559 u98 98) u116 116),Z1913,Z1913⟩,⟨(R u63 Z3025 63),(R (R Z7222 u18 18) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z269,(R Z4715 u48 48),Z269,Z269⟩,⟨(R u88 Z1159 88),Z5685,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6749 u18 18),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u63 Z3266 63),(R Z7370 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4964,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1343,(R Z6036 u18 18),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6907 u18 18) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3594,(R Z7726 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5156 u36 36) u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1521 u32 32),Z6252,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u113 Z2744 113),Z7071,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4356 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5412 u48 48) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1942,Z6616,Z1942,Z1942⟩,⟨Z3085,(R Z7240 u18 18),Z3085,Z3085⟩⟩,⟨⟨Z300,(R (R Z4780 u48 48) u84 84),Z300,Z300⟩,⟨Z1262,(R Z5786 u36 36),Z1262,Z1262⟩,⟨(R Z2238 u108 108),Z6782,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3352,(R (R Z7471 u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u106 Z504 106),(R Z5012 u36 36),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1394,(R Z6091 u116 116),Z1394,Z1394⟩,⟨(R u113 Z2528 113),Z6934,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3649,(R Z7845 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z689,(R (R (R Z5207 u84 84) u86 86) u126 126),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6340 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2837 127),Z7119,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4088,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z719,(R (R Z5268 u36 36) u84 84),Z719,Z719⟩,⟨Z1808,(R Z6476 u108 108),Z1808,Z1808⟩,⟨(R u49 Z2930 49),(R Z7176 u18 18),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4500 u48 48),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z978,Z5523,Z978,Z978⟩,⟨Z2033,(R Z6692 u116 116),Z2033,Z2033⟩,⟨(R u127 Z3163 127),(R Z7266 u18 18),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4896,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1304,(R (R Z5870 u48 48) u126 126),Z1304,Z1304⟩,⟨Z2342,(R Z6836 u116 116),Z2342,Z2342⟩,⟨Z3465,Z7642,Z3465,Z3465⟩⟩,⟨⟨Z568,(R Z5056 u126 126),Z568,Z568⟩,⟨Z1447,(R Z6160 u116 116),Z1447,Z1447⟩,⟨Z2594,(R Z6993 u98 98),Z2594,Z2594⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4156,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z746 79),(R (R Z5307 u48 48) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1886,Z6532,Z1886,Z1886⟩,⟨(R Z2986 u42 42),(R Z7196 u18 18),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),Z4628,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1084,(R Z5615 u36 36),Z1084,Z1084⟩,⟨(R u106 Z2110 106),Z6730,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3247 63),Z7295,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4933 u48 48) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,Z5996,Z1329,Z1329⟩,⟨(R u106 Z2381 106),Z6889,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3542,Z7684,Z3542,Z3542⟩⟩,⟨⟨Z612,(R Z5105 u36 36),Z612,Z612⟩,⟨(R Z1499 u95 95),(R Z6211 u18 18),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2671 u36 36),(R Z7040 u18 18),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4246 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z5350 u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1922,Z6572,Z1922,Z1922⟩,⟨(R u127 Z3050 127),(R Z7227 u18 18),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z277,(R Z4732 u126 126),Z277,Z277⟩,⟨(R Z1181 u95 95),(R (R Z5704 u48 48) u126 126),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2191,(R (R Z6754 u18 18) u98 98),Z2191,Z2191⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7415,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z488,Z4970,Z488,Z488⟩,⟨Z1370,Z6060,Z1370,Z1370⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6911 u18 18),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3613,(R (R Z7743 u98 98) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z656 79),(R Z5183 u48 48),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1538 96),Z6272,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R (R u118 Z2800 118) u126 126),(R Z7079 u116 116),(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩,Z3864⟩⟩,⟨⟨⟨Z162,Z4388,Z162,Z162⟩,⟨(R Z914 u84 84),(R Z5433 u36 36),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u118 Z1970 118),(R Z6632 u104 104),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3093,(R Z7244 u18 18),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z315 15),Z4804,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1268,(R Z5812 u48 48),Z1268,Z1268⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R Z6788 u108 108),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨Z3370,(R Z7568 u98 98),Z3370,Z3370⟩⟩,⟨⟨(R u15 Z518 15),(R Z5018 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1402,(R Z6103 u18 18),Z1402,Z1402⟩,⟨(R u113 Z2532 113),(R Z6964 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3666⟩,⟨⟨Z695,(R Z5220 u84 84),Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6412 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2847 127),(R Z7123 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4107 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z723,(R (R Z5274 u36 36) u84 84),Z723,Z723⟩,⟨Z1814,(R Z6495 u98 98),Z1814,Z1814⟩,⟨(R u113 Z2946 113),(R (R Z7181 u18 18) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4560 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5550 u36 36) u126 126),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R (R Z2051 u36 36) u48 48),Z6713,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R Z3175 u126 126),(R (R (R Z7273 u18 18) u104 104) u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z390,(R Z4903 u126 126),Z390,Z390⟩,⟨Z1317,(R Z5886 u18 18),Z1317,Z1317⟩,⟨Z2347,(R (R Z6843 u98 98) u108 108),Z2347,Z2347⟩,⟨Z3506,(R Z7648 u98 98),Z3506,Z3506⟩⟩,⟨⟨Z580,(R (R Z5063 u36 36) u84 84),Z580,Z580⟩,⟨Z1471,(R Z6176 u18 18),Z1471,Z1471⟩,⟨(R u49 Z2610 49),Z7001,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4184,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z751 79),(R (R Z5312 u84 84) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,(R Z6540 u98 98),Z1897,Z1897⟩,⟨(R u106 Z3001 106),(R Z7201 u18 18),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z250,(R Z4678 u48 48),Z250,Z250⟩,⟨Z1129,(R Z5648 u48 48),Z1129,Z1129⟩,⟨(R u106 Z2116 106),Z6737,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3251 127),(R Z7336 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4939 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1333,(R Z6011 u108 108),Z1333,Z1333⟩,⟨Z2389,(R Z6896 u108 108),Z2389,Z2389⟩,⟨Z3560,Z7704,Z3560,Z3560⟩⟩,⟨⟨(R Z616 u108 108),(R Z5123 u48 48),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1507,(R Z6219 u18 18),Z1507,Z1507⟩,⟨(R u49 Z2719 49),(R (R Z7046 u18 18) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4298 u48 48) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z5376 u36 36) u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1926,Z6588,Z1926,Z1926⟩,⟨(R u127 Z3061 127),(R (R Z7231 u18 18) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z288,(R Z4751 u84 84),Z288,Z288⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5756 u36 36),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2210,(R Z6760 u18 18),Z2210,Z2210⟩,⟨Z3317,(R Z7429 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u106 Z495 106),(R Z4981 u36 36),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1377,Z6071,Z1377,Z1377⟩,⟨(R u49 Z2509 49),(R Z6916 u18 18),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3635,(R (R (R Z7751 u98 98) u104 104) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z660 79),Z5190,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6292,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z7098,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩,Z3874⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4406 u48 48),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z923,(R Z5470 u36 36),Z923,Z923⟩,⟨Z1980,(R (R Z6643 u104 104) u116 116),Z1980,Z1980⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7249 u18 18) u98 98),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z331 79),Z4836,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1285,(R Z5824 u48 48),Z1285,Z1285⟩,⟨Z2295,(R Z6811 u104 104),Z2295,Z2295⟩,⟨Z3399,Z7577,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z539 79),Z5026,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1409,Z6120,Z1409,Z1409⟩,⟨(R u113 Z2536 113),(R Z6975 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3692⟩,⟨⟨Z705,(R (R Z5231 u48 48) u84 84),Z705,Z705⟩,⟨(R Z1735 u36 36),(R Z6424 u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2855,(R (R Z7134 u98 98) u116 116),Z2855,Z2855⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4121 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z732 15),(R Z5280 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6504,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2955 113),(R Z7187 u18 18),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z218,(R Z4584 u36 36),Z218,Z218⟩,⟨Z1049,(R Z5573 u48 48),Z1049,Z1049⟩,⟨(R (R Z2056 u36 36) u48 48),Z6718,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨Z3200,(R (R Z7278 u18 18) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R Z401 u104 104),Z4918,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1321,(R Z5963 u18 18),Z1321,Z1321⟩,⟨Z2358,(R Z6868 u104 104),Z2358,Z2358⟩,⟨Z3527,(R (R Z7668 u104 104) u108 108),Z3527,Z3527⟩⟩,⟨⟨Z586,(R Z5071 u84 84),Z586,Z586⟩,⟨Z1490,(R (R Z6195 u18 18) u98 98),Z1490,Z1490⟩,⟨(R u113 Z2635 113),(R Z7013 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4202 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u15 Z759 15),(R Z5328 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1905,(R (R Z6551 u98 98) u108 108),Z1905,Z1905⟩,⟨(R Z3013 u126 126),(R Z7218 u18 18),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨Z262,(R Z4692 u126 126),Z262,Z262⟩,⟨(R Z1153 u24 24),(R Z5669 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2172 106),Z6744,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3257 127),(R Z7354 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z459,Z4952,Z459,Z459⟩,⟨Z1338,Z6027,Z1338,Z1338⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6902 u18 18),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3578,(R (R Z7715 u104 104) u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z622 15),(R Z5148 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1517,(R Z6231 u18 18),Z1517,Z1517⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7053,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4320,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5381 u36 36) u86 86) u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1933,Z6608,Z1933,Z1933⟩,⟨Z3071,(R (R Z7235 u18 18) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z296 u86 86),Z4766,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1242,(R (R Z5779 u36 36) u48 48),Z1242,Z1242⟩,⟨Z2230,(R Z6772 u104 104),Z2230,Z2230⟩,⟨Z3325,Z7453,Z3325,Z3325⟩⟩,⟨⟨(R u106 Z500 106),(R Z4992 u36 36),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1389 u95 95),(R Z6083 u108 108),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2524 49),(R Z6922 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3642,(R (R (R Z7824 u104 104) u108 108) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z679,(R (R (R Z5198 u36 36) u84 84) u86 86),Z679,Z679⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z6312 u98 98),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u63 Z2821 63),Z7107,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3878⟩⟩,⟨⟨⟨Z176,Z4436,Z176,Z176⟩,⟨Z940,(R Z5495 u48 48),Z940,Z940⟩,⟨Z2016,Z6660,Z2016,Z2016⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R (R Z7254 u18 18) u98 98) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4863 u36 36),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1289,Z5835,Z1289,Z1289⟩,⟨Z2319,Z6818,Z2319,Z2319⟩,⟨Z3418,(R Z7596 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z550 79),Z5034,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1423,Z6136,Z1423,Z1423⟩,⟨(R u113 Z2540 113),(R Z6982 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3703⟩,⟨⟨Z710,(R Z5238 u84 84),Z710,Z710⟩,⟨(R Z1786 u36 36),(R Z6440 u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z7153 u104 104) u108 108),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4054 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z716,(R Z5252 u84 84),Z716,Z716⟩,⟨Z1798,(R Z6467 u104 104),Z1798,Z1798⟩,⟨(R u49 Z2920 49),(R Z7171 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4466 u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z965 u84 84),Z5512,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2027 u104 104),(R Z6676 u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3136 63),(R Z7261 u18 18),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z353,(R Z4872 u48 48),Z353,Z353⟩,⟨Z1298,(R Z5864 u48 48),Z1298,Z1298⟩,⟨Z2338,(R Z6832 u104 104),Z2338,Z2338⟩,⟨Z3458,(R Z7631 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z562,(R Z5052 u48 48),Z562,Z562⟩,⟨(R u96 Z1433 96),Z6148,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6988,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4140,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z742 79),(R (R Z5299 u48 48) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z6519,Z1871,Z1871⟩,⟨Z2966,(R Z7193 u18 18),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z232 65),Z4612,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),Z5596,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2105 u42 42),(R Z6726 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3239 63),(R (R Z7287 u18 18) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4924 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1326,Z5988,Z1326,Z1326⟩,⟨Z2376,Z6885,Z2376,Z2376⟩,⟨Z3536,(R (R Z7679 u108 108) u116 116),Z3536,Z3536⟩⟩,⟨⟨Z603,(R Z5086 u86 86),Z603,Z603⟩,⟨(R Z1495 u95 95),(R Z6204 u18 18),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2665,(R (R Z7028 u108 108) u116 116),Z2665,Z2665⟩,Z3794⟩⟩,⟨⟨⟨Z88,(R (R Z4238 u48 48) u84 84),Z88,Z88⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z5339 u86 86) u126 126),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1918,(R (R Z6560 u98 98) u116 116),Z1918,Z1918⟩,⟨(R u63 Z3037 63),(R Z7223 u18 18),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z270,(R Z4716 u48 48),Z270,Z270⟩,⟨(R u88 Z1161 88),(R Z5694 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6751 u18 18),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u63 Z3269 63),(R (R Z7380 u104 104) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4966,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1364,Z6040,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6908 u18 18),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3595,(R Z7727 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z646 79),(R Z5161 u48 48),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 Z1527 96),(R Z6256 u98 98),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2745 113),Z7074,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3858⟩⟩,⟨⟨⟨Z141,Z4370,Z141,Z141⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z5413 u48 48) u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u118 Z1958 118),(R Z6619 u116 116),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z3086,(R (R Z7241 u18 18) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z305 15),(R Z4782 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1264,(R Z5792 u48 48),Z1264,Z1264⟩,⟨(R Z2240 u108 108),(R Z6783 u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3355,(R (R Z7480 u108 108) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u106 Z505 106),(R Z5013 u36 36),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1396,(R Z6092 u116 116),Z1396,Z1396⟩,⟨(R u113 Z2529 113),Z6938,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3661,(R (R Z7847 u108 108) u116 116),Z3661,Z3661⟩⟩,⟨⟨Z690,(R Z5208 u84 84),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6348,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2840 127),Z7120,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z720,(R (R Z5269 u36 36) u84 84),Z720,Z720⟩,⟨Z1809,Z6480,Z1809,Z1809⟩,⟨(R u49 Z2932 49),(R Z7177 u18 18),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4506,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z979,(R Z5545 u36 36),Z979,Z979⟩,⟨Z2034,Z6700,Z2034,Z2034⟩,⟨(R u127 Z3164 127),(R (R Z7267 u18 18) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4898 u48 48),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1307,(R (R Z5871 u48 48) u126 126),Z1307,Z1307⟩,⟨Z2343,Z6838,Z2343,Z2343⟩,⟨Z3467,(R Z7644 u98 98),Z3467,Z3467⟩⟩,⟨⟨Z569,(R (R Z5057 u84 84) u86 86),Z569,Z569⟩,⟨Z1452,Z6168,Z1452,Z1452⟩,⟨(R u49 Z2597 49),(R (R Z6994 u98 98) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4168,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z747 79),(R (R Z5308 u48 48) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,(R Z6535 u98 98),Z1893,Z1893⟩,⟨(R Z2989 u42 42),(R (R Z7197 u18 18) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4634 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u54 54),(R Z5621 u48 48),(R (R (R Z1098 u18 18) u24 24) u54 54),(R (R (R Z1098 u18 18) u24 24) u54 54)⟩,⟨(R u106 Z2112 106),(R Z6731 u18 18),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3248 127),Z7299,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4935 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,Z6000,Z1330,Z1330⟩,⟨Z2383,Z6890,Z2383,Z2383⟩,⟨Z3543,(R Z7688 u98 98),Z3543,Z3543⟩⟩,⟨⟨(R Z613 u108 108),Z5106,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1500,(R Z6212 u18 18),Z1500,Z1500⟩,⟨(R Z2672 u36 36),(R Z7041 u18 18),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4250 u84 84) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z791 79),(R (R Z5353 u36 36) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1923,(R Z6576 u104 104),Z1923,Z1923⟩,⟨(R u127 Z3051 127),(R (R Z7228 u18 18) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z282,(R Z4741 u36 36),Z282,Z282⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5705,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2192,(R Z6756 u18 18),Z2192,Z2192⟩,⟨(R u127 Z3298 127),Z7422,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4975 u48 48),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1371,(R Z6063 u98 98),Z1371,Z1371⟩,⟨(R Z2503 u108 108),(R (R Z6912 u18 18) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3620,(R Z7744 u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z657 79),(R Z5187 u48 48),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z6276 u108 108),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z7081,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩,Z3866⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4392,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z915 u86 86),Z5441,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z6635 u104 104) u108 108),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z3096,(R (R Z7245 u18 18) u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z318 15),Z4811,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1273,(R (R Z5813 u48 48) u126 126),Z1273,Z1273⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),Z6792,(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨Z3378,Z7570,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z519 15),(R Z5019 u36 36),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1403,(R Z6104 u18 18),Z1403,Z1403⟩,⟨(R u113 Z2533 113),Z6970,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3689⟩,⟨⟨Z702,(R Z5222 u84 84),Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6416,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2849 127),(R Z7125 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4108 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z726 15),(R (R Z5275 u36 36) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1815,(R Z6496 u98 98),Z1815,Z1815⟩,⟨(R u113 Z2947 113),(R (R Z7183 u18 18) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4572 u36 36),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1023,(R Z5555 u48 48),Z1023,Z1023⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z6714 u18 18),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z3196,(R (R Z7274 u18 18) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u88 Z391 88),Z4909,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1318,(R Z5942 u116 116),Z1318,Z1318⟩,⟨Z2348,(R (R Z6864 u104 104) u108 108),Z2348,Z2348⟩,⟨Z3510,(R Z7657 u116 116),Z3510,Z3510⟩⟩,⟨⟨Z581,(R Z5064 u84 84),Z581,Z581⟩,⟨Z1478,(R Z6184 u18 18),Z1478,Z1478⟩,⟨(R u113 Z2632 113),(R Z7009 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4188 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z753 79),(R Z5313 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1899,(R (R Z6543 u98 98) u104 104),Z1899,Z1899⟩,⟨(R u106 Z3005 106),(R Z7215 u18 18),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z255,(R Z4680 u48 48),Z255,Z255⟩,⟨Z1141,Z5650,Z1141,Z1141⟩,⟨Z2135,(R Z6738 u98 98),Z2135,Z2135⟩,⟨(R u127 Z3253 127),(R Z7338 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4942 u36 36) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1334,(R Z6012 u108 108),Z1334,Z1334⟩,⟨(R u106 Z2392 106),(R Z6898 u116 116),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3566,Z7706,Z3566,Z3566⟩⟩,⟨⟨(R Z617 u108 108),Z5125,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1508,(R Z6220 u18 18),Z1508,Z1508⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z7048 u18 18) u108 108),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4300 u48 48) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z811,(R (R (R Z5378 u36 36) u48 48) u86 86),Z811,Z811⟩,⟨Z1928,(R Z6592 u116 116),Z1928,Z1928⟩,⟨(R u127 Z3062 127),(R Z7232 u18 18),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z291,(R Z4752 u86 86),Z291,Z291⟩,⟨Z1235,(R (R Z5757 u36 36) u48 48),Z1235,Z1235⟩,⟨Z2214,(R (R Z6761 u18 18) u116 116),Z2214,Z2214⟩,⟨Z3318,(R Z7431 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z497,(R Z4987 u48 48),Z497,Z497⟩,⟨Z1381,(R Z6075 u104 104),Z1381,Z1381⟩,⟨(R u49 Z2511 49),Z6917,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3637,(R (R (R Z7760 u98 98) u108 108) u116 116),Z3637,Z3637⟩⟩,⟨⟨Z669,(R Z5192 u126 126),Z669,Z669⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6300,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),(R Z7100 u104 104),(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩,Z3875⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4408 u48 48),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z924,(R Z5477 u48 48),Z924,Z924⟩,⟨Z1989,(R (R Z6644 u104 104) u116 116),Z1989,Z1989⟩,⟨(R Z3119 u116 116),(R (R (R Z7250 u18 18) u98 98) u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4839 u36 36),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1286,(R Z5828 u48 48),Z1286,Z1286⟩,⟨Z2300,(R Z6813 u108 108),Z2300,Z2300⟩,⟨Z3412,Z7587,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z543 79),Z5027,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1410,Z6124,Z1410,Z1410⟩,⟨(R u113 Z2537 113),(R Z6977 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3694⟩,⟨⟨Z706,(R Z5232 u84 84),Z706,Z706⟩,⟨(R (R Z1736 u36 36) u42 42),Z6428,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2859,(R Z7136 u98 98),Z2859,Z2859⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4122 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z734 15),(R (R Z5281 u48 48) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z6507 u104 104),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2956 113),(R Z7189 u18 18),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4592,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,(R Z5577 u48 48),Z1063,Z1063⟩,⟨Z2083,Z6719,Z2083,Z2083⟩,⟨(R Z3201 u54 54),(R (R Z7280 u18 18) u116 116),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z406,Z4919,Z406,Z406⟩,⟨Z1322,(R Z5964 u18 18),Z1322,Z1322⟩,⟨Z2368,(R (R Z6875 u108 108) u116 116),Z2368,Z2368⟩,⟨Z3528,(R Z7669 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z593,(R (R Z5072 u84 84) u126 126),Z593,Z593⟩,⟨Z1491,(R (R Z6196 u18 18) u98 98),Z1491,Z1491⟩,⟨(R u113 Z2636 113),(R (R Z7017 u104 104) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4206 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z760 15),(R (R Z5330 u36 36) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1906,(R (R Z6552 u98 98) u108 108),Z1906,Z1906⟩,⟨Z3018,(R Z7219 u18 18),Z3018,Z3018⟩⟩,⟨⟨Z263,(R Z4694 u48 48),Z263,Z263⟩,⟨(R Z1154 u24 24),(R (R Z5671 u36 36) u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2181 106),(R Z6745 u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3258 127),(R (R Z7355 u98 98) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z471,(R Z4956 u36 36),Z471,Z471⟩,⟨Z1339,Z6028,Z1339,Z1339⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6904 u18 18),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3589,(R Z7717 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5153 u36 36) u48 48),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1518,(R Z6232 u18 18),Z1518,Z1518⟩,⟨(R u113 Z2738 113),Z7057,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4336,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5386 u48 48) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1935,(R Z6611 u108 108),Z1935,Z1935⟩,⟨Z3079,(R Z7237 u18 18),Z3079,Z3079⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4768 u84 84) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1256,(R (R Z5783 u36 36) u48 48),Z1256,Z1256⟩,⟨Z2235,(R Z6774 u108 108),Z2235,Z2235⟩,⟨Z3327,(R Z7463 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u106 Z501 106),(R Z4998 u48 48),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1390 u95 95),(R Z6084 u108 108),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2525 113),(R Z6925 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3644,(R (R Z7826 u104 104) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z682,(R (R Z5199 u84 84) u86 86),Z682,Z682⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6320,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u63 Z2824 63),(R Z7113 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3879⟩⟩,⟨⟨⟨Z178,Z4448,Z178,Z178⟩,⟨Z941,(R Z5504 u48 48),Z941,Z941⟩,⟨Z2019,(R Z6663 u116 116),Z2019,Z2019⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7256 u18 18) u98 98),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4864 u36 36) u48 48),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1291,(R Z5853 u48 48),Z1291,Z1291⟩,⟨Z2326,(R Z6822 u104 104),Z2326,Z2326⟩,⟨Z3420,Z7604,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z551 79),(R Z5043 u48 48),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 Z1426 96),Z6139,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2541,Z6983,Z2541,Z2541⟩,Z3716⟩,⟨⟨Z711,(R (R Z5243 u48 48) u84 84),Z711,Z711⟩,⟨(R Z1788 u36 36),Z6448,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z7154 u104 104),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,Z4028⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27439 ok27439)
