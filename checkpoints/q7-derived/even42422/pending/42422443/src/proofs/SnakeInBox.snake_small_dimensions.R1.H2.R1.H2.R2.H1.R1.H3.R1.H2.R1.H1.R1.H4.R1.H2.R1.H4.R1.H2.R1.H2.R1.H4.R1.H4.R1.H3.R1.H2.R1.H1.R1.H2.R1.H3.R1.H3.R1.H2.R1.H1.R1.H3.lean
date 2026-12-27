import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s36336 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445859000902036996286) (lf 936859779543466058) (lf 57349)) (node (lf 352291) (lf 864786796906020910) (lf 1098992666072973348) (lf 352291)) (node (lf 116561454579844) (lf 123153356161048) (lf 1044956067077619804) (lf 116561454579844)) (node (lf 778319) (lf 8855392031758801862734) (lf 778319) (lf 778319))) (node (node (lf 13624254603) (lf 3506473) (lf 8560036924712169029644) (lf 13624254603)) (node (lf 12617859212) (lf 116561319755860) (lf 909828284765110320) (lf 12617859212)) (node (lf 114912858300615) (lf 783718699239850024) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577781959) (lf 891817738975625228) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403094675) (lf 3293523) (lf 6936723450620822208532) (lf 10403094675)) (node (lf 134153036562610) (lf 8855274904083629555728) (lf 9002902918560800620594) (lf 134153036562610)) (node (lf 1744981) (lf 95665565302830) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991730552880) (lf 127556167467044) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 85837127537679366701088780) (lf 3408255) (lf 9002956945263654748180) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 864786790262095896) (lf 936852083834486844) (lf 9224227823600260169882)) (node (lf 991329) (lf 8855446063959214129210) (lf 991329) (lf 991329)) (node (lf 8121131065) (lf 909832140035276850) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1204363) (lf 17248952513) (lf 1044949475577888848) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 878307492667850806) (lf 9002812839971183280166) (lf 88859811120685952419553314)) (node (lf 7047094343) (lf 783712105122873372) (lf 7047094343) (lf 7047094343)) (node (lf 942181) (lf 963886876543598676) (lf 942181) (lf 942181))) (node (node (lf 10537246859) (lf 3227955) (lf 7748434228663000907788) (lf 10537246859)) (node (lf 91277957943849737030778894) (lf 123156242038880) (lf 990899676335603760) (lf 91277957943849737030778894)) (node (lf 53331750412365) (lf 7896071247040891846696) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957033566376) (lf 1098955282677751820) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 10182981044251920580612) (lf 3408225) (lf 990873288056373268) (lf 10182981044251920580612)) (node (lf 93696104730988573316399126) (lf 7896134284241535614992) (lf 1044932977333436466) (lf 93696104730988573316399126)) (node (lf 7852433429) (lf 7084387493895012302902) (lf 7852433429) (lf 7852433429)) (node (lf 8255332403) (lf 936853736994242598) (lf 8255332403) (lf 8255332403))) (node (node (lf 121508719730837) (lf 89619861962768) (lf 101158828245028) (lf 121508719730837)) (node (lf 12685107357) (lf 1008906378532012056) (lf 8117504248913009967172) (lf 12685107357)) (node (lf 138003542139083) (lf 8265096213702441074752) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 945860937456959544) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13221601413) (lf 3375377) (lf 1044956066809110620) (lf 13221601413)) (node (lf 26940786663461) (lf 105558217089088) (lf 7748569350945473429542) (lf 26940786663461)) (node (lf 129206509461643) (lf 864776898415689756) (lf 129206509461643) (lf 129206509461643)) (node (lf 1925283) (lf 1080981566367072342) (lf 1925283) (lf 1925283))) (node (node (lf 9731956871) (lf 3408193) (lf 9002893890470824935436) (lf 9731956871)) (node (lf 62125695639569) (lf 963849490866044944) (lf 945870276460675120) (lf 62125695639569)) (node (lf 6510223377) (lf 9298113868637915480104) (lf 6510223377) (lf 6510223377)) (node (lf 13429788193594314408036) (lf 909832138022010900) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14429642899) (lf 3342701) (lf 8117396136133673811988) (lf 14429642899)) (node (lf 31339772715033) (lf 981863891657768976) (lf 7674737348549831868472) (lf 31339772715033)) (node (lf 990909030104334484) (lf 1008906378532192310) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 112434676557187077582389332) (lf 945849386612178986) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 778255) (lf 107214866432024) (lf 846777889042399268) (lf 778255)) (node (lf 516143) (lf 981890277923356696) (lf 8117504250012521594950) (lf 516143)) (node (lf 68725718605853) (lf 1135012667536113728) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 891820491177246788) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 92368641507460) (lf 3359007) (lf 7231790286609372577804) (lf 92368641507460)) (node (lf 1400875) (lf 117660831105100) (lf 9002893906963499352106) (lf 1400875)) (node (lf 59928820162629) (lf 9298113862040845713436) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443580645) (lf 105014769737770) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956877) (lf 3342663) (lf 945832894810177548) (lf 9731956877)) (node (lf 16308986035) (lf 8264898028930557345808) (lf 7453313365971596410930) (lf 16308986035)) (node (lf 102157552558725185994768402) (lf 837765193303277614) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040943823) (lf 12818186276) (lf 16040943823) (lf 16040943823))) (node (node (lf 12550643867) (lf 3375481) (lf 882786898073387028) (lf 12550643867)) (node (lf 33539064487979) (lf 1008892084880637976) (lf 8560235107285029503032) (lf 33539064487979)) (node (lf 6510272597) (lf 8855301948771138011194) (lf 6510272597) (lf 6510272597)) (node (lf 8121147479) (lf 114355585286192) (lf 8121147479) (lf 8121147479))) (node (node (lf 6509830173) (lf 8053612568) (lf 990899676335603748) (lf 6509830173)) (node (lf 1153027620231151776) (lf 113257751363608) (lf 1044946171472969802) (lf 1153027620231151776)) (node (lf 123709890977949) (lf 1080981565829988428) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 1098986069003329604) (lf 974959) (lf 974959))))) (node (node (node (node (lf 90119) (lf 8658067553) (lf 990902975072010314) (lf 90119)) (node (lf 1466531) (lf 927837191689322542) (lf 120953527566372) (lf 1466531)) (node (lf 5839118407) (lf 138546787581976) (lf 5839118407) (lf 5839118407)) (node (lf 1827023) (lf 9298122896727891165262) (lf 1827023) (lf 1827023))) (node (node (lf 13624369291) (lf 3309867) (lf 882782497342357516) (lf 13624369291)) (node (lf 12617859212) (lf 1008923977362178134) (lf 1044936275599491120) (lf 12617859212)) (node (lf 114912858267791) (lf 7084369471799921393704) (lf 114912858267791) (lf 114912858267791)) (node (lf 1908841) (lf 936825694683004940) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 3391835) (lf 6936741465019331723284) (lf 14161207443)) (node (lf 1499191) (lf 8265006115321614434320) (lf 8560199075189475590194) (lf 1499191)) (node (lf 5704933397) (lf 9298113871936450363438) (lf 5704933397) (lf 5704933397)) (node (lf 1153054011731804368) (lf 134153237332004) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 86322065875085) (lf 3539327) (lf 9003056024455457079316) (lf 86322065875085)) (node (lf 68723570860061) (lf 963865983540641816) (lf 9003056046445689634876) (lf 68723570860061)) (node (lf 12691900407449786155032) (lf 1135009369001230394) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2056315) (lf 990889780932476978) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 114356457824336) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 1080963977066709046) (lf 7674674288259443916838) (lf 96218610196615)) (node (lf 860229) (lf 7822239228152575868956) (lf 860229) (lf 860229)) (node (lf 106994141370981130044981282) (lf 8855446078252865290324) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 702640716170477700) (lf 3506487) (lf 7674674273965792755724) (lf 702640716170477700)) (node (lf 1071961176664260774) (lf 131954482544752) (lf 909835981346619440) (lf 1071961176664260774)) (node (lf 7583965263) (lf 9298023796645367906344) (lf 7583965263) (lf 7583965263)) (node (lf 7315742795) (lf 747678908379611156) (lf 7315742795) (lf 7315742795))) (node (node (lf 117108525670547) (lf 3514795) (lf 7231925398996240449556) (lf 117108525670547)) (node (lf 135802102669479) (lf 7896161305839299887120) (lf 7453331383668640809016) (lf 135802102669479)) (node (lf 64327135043605) (lf 864791189114060854) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 990883183862710310) (lf 16846332147) (lf 16846332147))) (node (node (lf 8117414157133615939732) (lf 963877532305375248) (lf 114354578391076) (lf 8117414157133615939732)) (node (lf 16980123837) (lf 864793387331960856) (lf 8117513256112264724548) (lf 16980123837)) (node (lf 9224371956933029675210) (lf 8265105220901695832128) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 1044940129259290680) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3178773) (lf 1098999268176199772) (lf 4765048839)) (node (lf 57727649128487) (lf 954870336271843392) (lf 8560235097389424853030) (lf 57727649128487)) (node (lf 1053955576127045770) (lf 963856087936237596) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8929278100447367282850) (lf 1008926171352268890) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13892706443) (lf 3522881) (lf 8560181039900245147660) (lf 13892706443)) (node (lf 11216124826914795094032) (lf 79172890460176) (lf 1098992666072973360) (lf 11216124826914795094032)) (node (lf 123709085573265) (lf 8265123222106065813544) (lf 123709085573265) (lf 123709085573265)) (node (lf 13429788193594314358860) (lf 945860935041040404) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 963870385950048390) (lf 3457393) (lf 7231970434992514236436) (lf 963870385950048390)) (node (lf 66524816023593) (lf 1080943083460100112) (lf 9002902921859335503928) (lf 66524816023593)) (node (lf 1098999269653250196) (lf 927841586850152502) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724936101522781798484) (lf 1098983323848310826) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1319055) (lf 10939367448) (lf 936849882931986468) (lf 1319055)) (node (lf 1564847) (lf 1135012667535654936) (lf 945864780647383110) (lf 1564847)) (node (lf 68725987057741) (lf 1008919572671742028) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975708) (lf 936856487451033668) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11275468934) (lf 3490079) (lf 666609717912698892) (lf 11275468934)) (node (lf 10994736874783047434250) (lf 131952334995532) (lf 7748569353144496685098) (lf 10994736874783047434250)) (node (lf 59928820162573) (lf 963856090218020892) (lf 59928820162573) (lf 59928820162573)) (node (lf 1892455) (lf 666609717040283660) (lf 1892455) (lf 1892455))) (node (node (lf 14026940557) (lf 3342667) (lf 9003056020057410568204) (lf 14026940557)) (node (lf 8929061901273685835922) (lf 783705505100316688) (lf 7305793456577180106802) (lf 8929061901273685835922)) (node (lf 120410953392339) (lf 864786791067549742) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040714415) (lf 107764957872164) (lf 16040714415) (lf 16040714415))) (node (node (lf 12550627467) (lf 3539321) (lf 9002902902068126203924) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 783718697226534936) (lf 9003002001051137835064) (lf 94905178124558541550665770)) (node (lf 794711) (lf 963872580610654266) (lf 794711) (lf 794711)) (node (lf 7986667575) (lf 120952655151152) (lf 7986667575) (lf 7986667575))) (node (node (lf 4362346513) (lf 878307490923020316) (lf 936857579513495588) (lf 4362346513)) (node (lf 581699) (lf 1080980466318344216) (lf 8560235120479169036368) (lf 581699)) (node (lf 139103322218709) (lf 1080983764853276748) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105595) (lf 936857580520210502) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1138821) (lf 8658034753) (lf 111063493083210) (lf 1138821)) (node (lf 10773348921001831055364) (lf 981880387217866798) (lf 7674611237864660615206) (lf 10773348921001831055364)) (node (lf 1035945575865442498) (lf 7822176177757792567324) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 123709890896033) (lf 9298140911126400680014) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 15944059559947) (lf 3506479) (lf 945832893065068556) (lf 15944059559947)) (node (lf 26941189349391) (lf 117660831383638) (lf 936852081955274800) (lf 26941189349391)) (node (lf 131405532684431) (lf 9297978760649094119464) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584161833) (lf 990868890211549196) (lf 7584161833) (lf 7584161833))) (node (node (lf 7748434236364146507923) (lf 3539291) (lf 9002776801278559600660) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 954842291477512208) (lf 8560226096787239862322) (lf 65424767508519)) (node (lf 64327135158341) (lf 981880384332185646) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731804368) (lf 860285396503117862) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 121506572230797) (lf 756694357259911184) (lf 846767993437601828) (lf 121506572230797)) (node (lf 1423205656064114716) (lf 95665565057048) (lf 8560181070686570725444) (lf 1423205656064114716)) (node (lf 51133398212635) (lf 981890277923455040) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615675) (lf 1098983324385181746) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 990907373118521426) (lf 4630618117)) (node (lf 100617059360903) (lf 954870335869190202) (lf 7674728331454972461094) (lf 100617059360903)) (node (lf 58829040082955) (lf 7822257242551085383708) (lf 58829040082955) (lf 58829040082955)) (node (lf 1876163) (lf 9298239993616737894484) (lf 1876163) (lf 1876163))) (node (node (lf 3154255887) (lf 3359035) (lf 828739304498331660) (lf 3154255887)) (node (lf 35737416622121) (lf 756683904919994384) (lf 108858899480624) (lf 35737416622121)) (node (lf 62127843434513) (lf 1080956277062467624) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943787) (lf 860285395295158292) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295408773) (lf 3309923) (lf 7748434233061047418900) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 9298113855443775946768) (lf 9002857885863061717048) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 8043645207327418089526) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 1098983323579875366) (lf 16577880243) (lf 16577880243))) (node (node (lf 270363) (lf 1080953530431176720) (lf 134148203610148) (lf 270363)) (node (lf 1548445) (lf 1008908577555300376) (lf 990899677409542212) (lf 1548445)) (node (lf 9224371956382669815962) (lf 8265123235300205346880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889492541) (lf 882810542942093372) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1630343) (lf 3375385) (lf 127558314983528) (lf 1630343)) (node (lf 57728185999397) (lf 1008913531800387648) (lf 1044928579018031146) (lf 57728185999397)) (node (lf 44535388921869) (lf 85769960652828) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047258181) (lf 1135026961187274842) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600842263877932630150) (lf 3260741) (lf 8560199054298754662412) (lf 7600842263877932630150)) (node (lf 63225878470707) (lf 7084252365015470014480) (lf 120953527566384) (lf 63225878470707)) (node (lf 123159329751184) (lf 1080956277599633448) (lf 123159329751184) (lf 123159329751184)) (node (lf 7584211023) (lf 1044940126843371540) (lf 7584211023) (lf 7584211023))) (node (node (lf 1269787) (lf 3424627) (lf 8117414150532183326740) (lf 1269787)) (node (lf 11511308765289750265880) (lf 819740897712504856) (lf 8560199078488010473528) (lf 11511308765289750265880)) (node (lf 118211661586583) (lf 8265123229802647207990) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662549) (lf 107764957872176) (lf 16443662549) (lf 16443662549))) (node (node (lf 1564827) (lf 116561319460888) (lf 1098979471933243428) (lf 1564827)) (node (lf 96718788228421268288241712) (lf 119852807847960) (lf 8117504252211544850506) (lf 96718788228421268288241712)) (node (lf 51132995575837) (lf 963886874261880908) (lf 51132995575837) (lf 51132995575837)) (node (lf 1139548161054572732) (lf 990899682979577924) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2885787659) (lf 3227941) (lf 828739301008506892) (lf 2885787659)) (node (lf 11745452171) (lf 1008919577168183374) (lf 8560235099588448108586) (lf 11745452171)) (node (lf 59929625468941) (lf 9298140883638609985564) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986798631) (lf 860280996711710732) (lf 7986798631) (lf 7986798631))) (node (node (lf 1204243) (lf 3408207) (lf 801722100888141844) (lf 1204243)) (node (lf 12685041813) (lf 8264925050528321617936) (lf 8117450195821876772914) (lf 12685041813)) (node (lf 133605361377491) (lf 8855301942174068244526) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722695761) (lf 111063492804644) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1286173) (lf 3391869) (lf 9002920916466635718676) (lf 1286173)) (node (lf 103916399583387) (lf 92364077334552) (lf 8560172059089269456956) (lf 103916399583387)) (node (lf 712729) (lf 8855364999165921312826) (lf 712729) (lf 712729)) (node (lf 16577781943) (lf 134153237332016) (lf 16577781943) (lf 16577781943))) (node (node (lf 12953329821) (lf 1008895937198424092) (lf 990902974870536228) (lf 12953329821)) (node (lf 1630403) (lf 1008923970718318616) (lf 990906274479308880) (lf 1630403)) (node (lf 1008927827197329564) (lf 123153356161100) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105535) (lf 1044943978019749958) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1138823) (lf 17249050865) (lf 945870283775557712) (lf 1138823)) (node (lf 30239724199943) (lf 1080971124630487086) (lf 7231925408891845099558) (lf 30239724199943)) (node (lf 5436399685) (lf 783712102170083356) (lf 5436399685) (lf 5436399685)) (node (lf 9445746397716005126304) (lf 9298239990318203011150) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9887580933094851559428) (lf 3260721) (lf 1098955282677366796) (lf 9887580933094851559428)) (node (lf 25841409253391) (lf 1080983768276009050) (lf 1098981670956531760) (lf 25841409253391)) (node (lf 8781650092566125265038) (lf 8855274917277769089064) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957033582820) (lf 1044957718492545036) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 46731190542357) (lf 3293533) (lf 891794094777827348) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 1080943082922934288) (lf 945853785531105330) (lf 93694038668630720082395158)) (node (lf 7852499029) (lf 9298167915131978907694) (lf 7852499029) (lf 7852499029)) (node (lf 8255348851) (lf 882796792805621798) (lf 8255348851) (lf 8255348851))) (node (node (lf 103914654638221) (lf 878301992559493136) (lf 1044926379994693668) (lf 103914654638221)) (node (lf 106115557187741) (lf 100060658843672) (lf 8117477227315245695044) (lf 106115557187741)) (node (lf 104576584825608357357895706) (lf 1135012667535753280) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 882806688410271800) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1155205) (lf 3244301) (lf 115455969452114) (lf 1155205)) (node (lf 8486285992611741450374) (lf 1080966176089964602) (lf 7674737338654227218470) (lf 8486285992611741450374)) (node (lf 99740291233316286277107722) (lf 7822284264148849655836) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1892547) (lf 9298140915524447191126) (lf 1892547) (lf 1892547))) (node (node (lf 3154239495) (lf 3522875) (lf 7674728317161321299980) (lf 3154239495)) (node (lf 62126769446959) (lf 864770297587499024) (lf 990902974870536240) (lf 62126769446959)) (node (lf 62128917192781) (lf 927833890268758056) (lf 62128917192781) (lf 62128917192781)) (node (lf 1126030764498567338) (lf 882810540257738772) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5838675991) (lf 3178861) (lf 7231952420594004721684) (lf 5838675991)) (node (lf 1515577) (lf 963849493148254224) (lf 8117450199120411656248) (lf 1515577)) (node (lf 121510330671253) (lf 9298023804341949300790) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 882810541734133802) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 221199) (lf 107212852920344) (lf 936846584397053988) (lf 221199)) (node (lf 1564735) (lf 105558217064472) (lf 1098986069003436100) (lf 1564735)) (node (lf 53332555816989) (lf 1008911877701107776) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 990895278490615868) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 134148204101727) (lf 13355901063)) (node (lf 128105521160359) (lf 1135012667535679552) (lf 9002812842170206535722) (lf 128105521160359)) (node (lf 59929625469003) (lf 927827293198991388) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315693605) (lf 1135039055815180400) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389090457605750796) (lf 3211591) (lf 8560226075896518934540) (lf 10035389090457605750796)) (node (lf 12550856883) (lf 8855139796094808195088) (lf 134148204101680) (lf 12550856883)) (node (lf 131956429430928) (lf 7822239238048180518958) (lf 131956429430928) (lf 131956429430928)) (node (lf 16175194347) (lf 1098983322371915796) (lf 16175194347) (lf 16175194347))) (node (node (lf 6107389979) (lf 3277173) (lf 7674728321559367811092) (lf 6107389979)) (node (lf 106115288719529) (lf 927827290380009496) (lf 8560226100085774745656) (lf 106115288719529)) (node (lf 999917328870719638) (lf 1135007169977974838) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443547861) (lf 111063492804656) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627507527822) (lf 123156241842200) (lf 1044938474622779428) (lf 8191210140627507527822)) (node (lf 141300197728441) (lf 138546787221528) (lf 8560235117180634153034) (lf 141300197728441)) (node (lf 105180088500219139439820828) (lf 116556286296140) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1056863) (lf 1044957722250641476) (lf 1056863) (lf 1056863)))) (node (node (node (lf 80396297311661228071944203) (lf 3162407) (lf 936825693676011532) (lf 80396297311661228071944203)) (node (lf 15771984011) (lf 1135020366734786638) (lf 1044932977064558640) (lf 15771984011)) (node (lf 44535523139655) (lf 1080949680529866780) (lf 44535523139655) (lf 44535523139655)) (node (lf 15638257863) (lf 828739303625916428) (lf 15638257863) (lf 15638257863))) (node (node (lf 5570207763) (lf 3162451) (lf 936830091722522644) (lf 5570207763)) (node (lf 16443220153) (lf 8855256889685120040976) (lf 7453376416366379712562) (lf 16443220153)) (node (lf 8043744303020015894674) (lf 963865983540887598) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111225898279995991999184976) (lf 115461539381284) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 51129237020685) (lf 3506557) (lf 936830093601931284) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 92367030124568) (lf 9002902924058358759484) (lf 7010609527555859234970)) (node (lf 6510256153) (lf 963872582892437562) (lf 6510256153) (lf 6510256153)) (node (lf 8658034805) (lf 882810542271004722) (lf 8658034805) (lf 8658034805))) (node (node (lf 15101075617) (lf 864783498371137576) (lf 945870276460675108) (lf 15101075617)) (node (lf 5704884293) (lf 1080983764853276696) (lf 1098992666073202768) (lf 5704884293)) (node (lf 1826911) (lf 138546787582028) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 108858899685446) (lf 2023663) (lf 2023663)))))) (node (node (node (node (node (lf 90117) (lf 2105473) (lf 945866985240674378) (lf 90117)) (node (lf 417827) (lf 864786790463569966) (lf 115455969345572) (lf 417827)) (node (lf 125357547602052) (lf 1135030259721961496) (lf 1098999263142969436) (lf 125357547602052)) (node (lf 1843423) (lf 8043744299713359953998) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 3162411) (lf 8560054939110678544396) (lf 11476787339)) (node (lf 1540266) (lf 1135023667417153620) (lf 936849882931986480) (lf 1540266)) (node (lf 131405666967755) (lf 7822203205952626606120) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577781927) (lf 891789698409218060) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 3342675) (lf 7674593213570546450452) (lf 12013707411)) (node (lf 134152768077972) (lf 864770298393133072) (lf 7674755359649806499890) (lf 134152768077972)) (node (lf 6241820755) (lf 8265096203806836424750) (lf 6241820755) (lf 6241820755)) (node (lf 111225898279994892218925104) (lf 127550328922148) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 85837127663781805736280084) (lf 3441023) (lf 990873289130475540) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 95662612267032) (lf 9002947960054632546364) (lf 1548349)) (node (lf 794649) (lf 1008908579166224442) (lf 794649) (lf 794649)) (node (lf 70926621024313) (lf 936853737799548978) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 1335435) (lf 17248821441) (lf 1044949469739343952) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 927841589735833654) (lf 6936804525309719674918) (lf 88859811084653856798556166)) (node (lf 860231) (lf 9297942725255005323292) (lf 860231) (lf 860231)) (node (lf 876647) (lf 9298122900026426048596) (lf 876647) (lf 876647))) (node (node (lf 9731940485) (lf 3326259) (lf 9002812825677532119052) (lf 9731940485)) (node (lf 96218744414351) (lf 123158389522528) (lf 1044942872669356080) (lf 96218744414351)) (node (lf 62127843434573) (lf 8265006128515753967656) (lf 62127843434573) (lf 62127843434573)) (node (lf 1925227) (lf 105013292859412) (lf 1925227) (lf 1925227))) (node (node (lf 10182981046450943836164) (lf 3440993) (lf 1044916484390125588) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 8043708236831480463376) (lf 9003056040948131495986) (lf 101717107957927)) (node (lf 64327672045637) (lf 837769591349788726) (lf 64327672045637) (lf 64327672045637)) (node (lf 7718199347) (lf 945860936248999974) (lf 7718199347) (lf 7718199347))) (node (node (lf 121508719730829) (lf 927831143100301328) (lf 107756703318052) (lf 121508719730829)) (node (lf 16980091067) (lf 1080963973643681816) (lf 8560226106682844512324) (lf 16980091067)) (node (lf 121510733373595) (lf 8855392024062220468288) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 945857083193573432) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 120953527566399) (lf 13221666949)) (node (lf 31338833174565) (lf 107215269232704) (lf 8560226090190170095654) (lf 31338833174565)) (node (lf 129207314768011) (lf 9298023790048298139676) (lf 129207314768011) (lf 129207314768011)) (node (lf 1990851) (lf 9298239994716249522262) (lf 1990851) (lf 1990851))) (node (node (lf 11745239183) (lf 3440961) (lf 7453376395475658784780) (lf 11745239183)) (node (lf 62126769446929) (lf 981863889643962384) (lf 990906273405468720) (lf 62126769446929)) (node (lf 7583965201) (lf 8043744278822639026216) (lf 7583965201) (lf 7583965201)) (node (lf 13429734148749317144652) (lf 909808494965243924) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12282159239) (lf 3285391) (lf 8560117993903508357140) (lf 12282159239)) (node (lf 66524279136297) (lf 9298140877041540218896) (lf 7748524324844804292664) (lf 66524279136297)) (node (lf 1098999269653364884) (lf 1080963973643862070) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936103172250681444) (lf 990896932791222314) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 86441664369572614215221262) (lf 105564055535640) (lf 882806686598234148) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 1008911876090232856) (lf 8560226107782356140102) (lf 1581247)) (node (lf 53332555767885) (lf 954876376337989708) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852565098911132447113276) (lf 891820484734795844) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9664774276) (lf 3408159) (lf 7453151215494289850380) (lf 9664774276)) (node (lf 32438747488267) (lf 119857706909772) (lf 7674755355251759988778) (lf 32438747488267)) (node (lf 44535388872717) (lf 8043744272225569259548) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241477) (lf 107764958093380) (lf 15638241477) (lf 15638241477))) (node (node (lf 114908697059469) (lf 3162443) (lf 8560280119092047478796) (lf 114908697059469)) (node (lf 16308920467) (lf 9297915697060171284496) (lf 7748461271151486107698) (lf 16308920467)) (node (lf 102158438002440724053245970) (lf 7822257252446690033710) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943791) (lf 105015306240036) (lf 16040943791) (lf 16040943791))) (node (node (lf 14698127515) (lf 3408249) (lf 9002893894868871446548) (lf 14698127515)) (node (lf 32439015923739) (lf 1080949679992307736) (lf 945857084065988664) (lf 32439015923739)) (node (lf 712789) (lf 864793391090106426) (lf 712789) (lf 712789)) (node (lf 8121147447) (lf 115461539381296) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797329) (lf 13087211544) (lf 1044942872669356068) (lf 2214797329)) (node (lf 1153027620231119008) (lf 963886874261880856) (lf 9003056054142271029322) (lf 1153027620231119008)) (node (lf 139103053766869) (lf 117655797940300) (lf 139103053766869) (lf 139103053766869)) (node (lf 974943) (lf 909835989198389318) (lf 974943) (lf 974943))))) (node (node (node (node (lf 155659) (lf 8658067521) (lf 1044946177043005514) (lf 155659)) (node (lf 1315073083908046852) (lf 954858789453594670) (lf 127550597431332) (lf 1315073083908046852)) (node (lf 98531217821735768159698950) (lf 6420223628153316507676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1843297) (lf 8265123242996786741326) (lf 1843297) (lf 1843297))) (node (node (lf 13624500363) (lf 3326251) (lf 891789696731316236) (lf 13624500363)) (node (lf 1540236) (lf 1080981569252753494) (lf 101162317971504) (lf 1540236)) (node (lf 131405532717255) (lf 7600878305864728363048) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584161895) (lf 945860934504169484) (lf 7584161895) (lf 7584161895))) (node (node (lf 12013756563) (lf 3440987) (lf 7231889370199221420052) (lf 12013756563)) (node (lf 31339772796967) (lf 864770301345923088) (lf 9002920932959310135346) (lf 31339772796967)) (node (lf 51132995625029) (lf 8265105211006091182126) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663541480) (lf 134148203995172) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 103914386186389) (lf 95668450910254) (lf 1098959680724369428) (lf 103914386186389)) (node (lf 68723839311901) (lf 981880382318559256) (lf 7453376426261984362564) (lf 68723839311901)) (node (lf 1794139) (lf 927847081589702720) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 1044940128856637490) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1098992671106433104) (lf 1089541)) (node (lf 127005338443943) (lf 107214598504502) (lf 8560118003799113007142) (lf 127005338443943)) (node (lf 860241) (lf 819740902141902876) (lf 860241) (lf 860241)) (node (lf 1892581) (lf 1008922872817385556) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3522871) (lf 7748461250260765179916) (lf 1171471)) (node (lf 1071961176664260750) (lf 1135039058432458864) (lf 936857579513495600) (lf 1071961176664260750)) (node (lf 5436465169) (lf 963862685006004264) (lf 5436465169) (lf 5436465169)) (node (lf 7315742763) (lf 860280997248581652) (lf 7315742763) (lf 7315742763))) (node (node (lf 14295408787) (lf 3539297) (lf 7305712375291212873748) (lf 14295408787)) (node (lf 100617327796375) (lf 8043735258429244735504) (lf 7748479288848530505784) (lf 100617327796375)) (node (lf 121510330785989) (lf 7600923349557583544374) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662547) (lf 1044940128051331110) (lf 16443662547) (lf 16443662547))) (node (node (lf 8117414157133615939724) (lf 981874338628845584) (lf 120952453464100) (lf 8117414157133615939724)) (node (lf 12953559197) (lf 102259682131992) (lf 945863681135755332) (lf 12953559197)) (node (lf 8191345281055680184474) (lf 8855401031261475225664) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 105015709368376) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1171591) (lf 3277077) (lf 1098999263142862940) (lf 1171591)) (node (lf 57728185999399) (lf 963877535526600768) (lf 1044926380263669798) (lf 57728185999399)) (node (lf 1053962173196812426) (lf 981870486714155036) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1876069) (lf 9298167939321234718810) (lf 1876069) (lf 1876069))) (node (node (lf 11745222791) (lf 3547567) (lf 891789699281633292) (lf 11745222791)) (node (lf 11216124835161333628944) (lf 1134986279256260624) (lf 1044950569250865200) (lf 11216124835161333628944)) (node (lf 132505178595473) (lf 8855446054063609479208) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 945837291984273428) (lf 1957999) (lf 1957999))) (node (node (lf 31338296188949) (lf 3482023) (lf 7305757411287486660628) (lf 31338296188949)) (node (lf 66524816023577) (lf 9298239956233342550032) (lf 7674755362948341383224) (lf 66524816023577)) (node (lf 1761367) (lf 8265096208204882935862) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250566740) (lf 105015306240048) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1564833) (lf 5100822552) (lf 990893079265738788) (lf 1564833)) (node (lf 1581121) (lf 113254932774936) (lf 990900776921169990) (lf 1581121)) (node (lf 53332555702301) (lf 1080977167783411788) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606975676) (lf 936856481008582724) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 11275468932) (lf 3522847) (lf 9002677717688710758412) (lf 11275468932)) (node (lf 10994736881380117200906) (lf 8053686339) (lf 8560226092389193351210) (lf 10994736881380117200906)) (node (lf 59929625468997) (lf 9298122869240100470812) (lf 59929625468997) (lf 59929625468997)) (node (lf 7047274567) (lf 105012755988492) (lf 7047274567) (lf 7047274567))) (node (node (lf 114909770817677) (lf 3375437) (lf 1098955282677858316) (lf 114909770817677)) (node (lf 12685090995) (lf 7822203192758487072784) (lf 7453367409167124955186) (lf 12685090995)) (node (lf 133605092925651) (lf 7822284274044454305838) (lf 133605092925651) (lf 133605092925651)) (node (lf 8855513644349823500462) (lf 107758515421220) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14698111115) (lf 3187075) (lf 8117477200926966628372) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 819747494782369816) (lf 1044936275868319800) (lf 94905178124558541550665754)) (node (lf 8120967255) (lf 1008908577555447866) (lf 8120967255) (lf 8120967255)) (node (lf 16577880279) (lf 127556167467056) (lf 16577880279) (lf 16577880279))) (node (node (lf 6509830161) (lf 927831143905607708) (lf 990900775847247908) (lf 6509830161)) (node (lf 614467) (lf 116556286296088) (lf 945870278205522000) (lf 614467)) (node (lf 123709890928797) (lf 119854821228620) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105591) (lf 1004417079401119814) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1204357) (lf 8657969249) (lf 111057922941002) (lf 1204357)) (node (lf 1315106069256880132) (lf 1008901984982138926) (lf 828753594659766310) (lf 1315106069256880132)) (node (lf 963883583311200390) (lf 8264898035527627112476) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1153045214564942032) (lf 8855446074954330406990) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42333143932939) (lf 3178801) (lf 990868890009862156) (lf 42333143932939)) (node (lf 61026184060971) (lf 1135024766928781398) (lf 990895278289027120) (lf 61026184060971)) (node (lf 8781650092566125297862) (lf 7084387486198430908456) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 108807751488355205487820840) (lf 1044912086343737356) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1220629) (lf 3178845) (lf 828743699055116308) (lf 1220629)) (node (lf 65424767508503) (lf 963849490866470928) (lf 936846586276347954) (lf 65424767508503)) (node (lf 46734814781461) (lf 9298140893534214635566) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663492304) (lf 860288695038050342) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 121508719730843) (lf 783715955024183312) (lf 882796790993436708) (lf 121508719730843)) (node (lf 1423205656265465884) (lf 1135002771930857496) (lf 891820485607211076) (lf 1423205656265465884)) (node (lf 104576584825608357357961290) (lf 1008911876090331200) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255135803) (lf 1098976173398679602) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 1044950575089516626) (lf 2483200005)) (node (lf 127005875364007) (lf 963877535123947578) (lf 8560172046994641551398) (lf 127005875364007)) (node (lf 99740291233317385855918146) (lf 8264979100320919928860) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1876131) (lf 1135023662652391508) (lf 1876131) (lf 1876131))) (node (node (lf 5301739535) (lf 3391803) (lf 9002839847275296391180) (lf 5301739535)) (node (lf 26941189333009) (lf 783705503086870544) (lf 1098987168514752560) (lf 26941189333009)) (node (lf 6510223437) (lf 92367030419496) (lf 6510223437) (lf 6510223437)) (node (lf 16846250187) (lf 860288693830090772) (lf 16846250187) (lf 16846250187))) (node (node (lf 954848892909928580) (lf 3342691) (lf 8560090972305744085012) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 8043744265628499492880) (lf 7305793459875714990136) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 8265006136212335362102) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315731) (lf 105014769352746) (lf 16846315731) (lf 16846315731))) (node (node (lf 270359) (lf 1080971122617221136) (lf 882803388063301668) (lf 270359)) (node (lf 2072765) (lf 1080966172666970136) (lf 9003002007648207601732) (lf 2072765)) (node (lf 1810525) (lf 981890279936835648) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 882808887433527356) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11208351879) (lf 3424537) (lf 1099005865245966440) (lf 11208351879)) (node (lf 57728186064937) (lf 1080971125838446656) (lf 7231925411090868355114) (lf 57728186064937)) (node (lf 51132458688581) (lf 1134992876326453276) (lf 51132458688581) (lf 51132458688581)) (node (lf 7047258149) (lf 1080987063925211232) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 3293509) (lf 909804097791148044) (lf 1187857)) (node (lf 11289668611578869858322) (lf 702640711807500304) (lf 1098999263142838320) (lf 11289668611578869858322)) (node (lf 131955422773392) (lf 9298239969427482083368) (lf 131955422773392) (lf 131955422773392)) (node (lf 7584210991) (lf 1044916484390510612) (lf 7584210991) (lf 7584210991))) (node (node (lf 3959660571) (lf 3178869) (lf 8560136008302017871892) (lf 3959660571)) (node (lf 11511308769138242289688) (lf 837755296490422296) (lf 909828287046959160) (lf 11511308769138242289688)) (node (lf 135804116164759) (lf 8855446061760190873654) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461525) (lf 107758515421232) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237135) (lf 117658683621400) (lf 882808885621522468) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 123151745384472) (lf 8560226109981379395658) (lf 96718788228421268288241696)) (node (lf 68725718556701) (lf 981901273039798348) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609204125884) (lf 990899676537126980) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 5033271307) (lf 3260709) (lf 882782497342259212) (lf 5033271307)) (node (lf 15772016811) (lf 1008919579315667022) (lf 1044928579286925354) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 8855446047466539712540) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 6912794663) (lf 105012756086796) (lf 6912794663) (lf 6912794663))) (node (node (lf 1543675923) (lf 3457359) (lf 846758097832935444) (lf 1543675923)) (node (lf 16443220147) (lf 783705508053106704) (lf 8560172053591711318066) (lf 16443220147)) (node (lf 120410953375891) (lf 864786794020339758) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129722695729) (lf 111057050353700) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 33537051025429) (lf 3416479) (lf 7748569341049868779540) (lf 33537051025429)) (node (lf 138001394393259) (lf 927833887449874456) (lf 7453376421863937851452) (lf 138001394393259)) (node (lf 8120885273) (lf 954865383637680186) (lf 8120885273) (lf 8120885273)) (node (lf 16577650871) (lf 134148203995184) (lf 16577650871) (lf 16577650871))) (node (node (lf 15100813469) (lf 1008913529384468508) (lf 1044946171204288548) (lf 15100813469)) (node (lf 1663171) (lf 117655797940248) (lf 9003002014245277368400) (lf 1663171)) (node (lf 1135030266232520860) (lf 1135030259721961548) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 1044943972181205062) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204359) (lf 17249050849) (lf 945870277333106768) (lf 1204359)) (node (lf 56628540203047) (lf 95668451344430) (lf 7674647266661679644710) (lf 56628540203047)) (node (lf 581701) (lf 7822203199355556839452) (lf 581701) (lf 581701)) (node (lf 1153045214564843680) (lf 8043744303011894837332) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 9887797105876965343236) (lf 3309873) (lf 6789203536828359393292) (lf 9887797105876965343236)) (node (lf 61026049810471) (lf 119859854639194) (lf 891820483057057840) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 864783492532666408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080992019110461608) (lf 105012756578316) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10182728842672787832836) (lf 3342685) (lf 909808493555744788) (lf 10182728842672787832836)) (node (lf 93696104730989123407855654) (lf 79172890886160) (lf 9002956961756329164850) (lf 93696104730989123407855654)) (node (lf 6241820693) (lf 1080959576134516782) (lf 6241820693) (lf 6241820693)) (node (lf 7852679251) (lf 891817740720455718) (lf 7852679251) (lf 7852679251))) (node (node (lf 121506840682637) (lf 837759150552727568) (lf 1098969576328445988) (lf 121506840682637)) (node (lf 1548475) (lf 927841584031383576) (lf 8560199085085080240196) (lf 1548475)) (node (lf 121510733439179) (lf 8855365002464456196160) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 891813887665029176) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1220741) (lf 3260685) (lf 1098993770618060882) (lf 1220741)) (node (lf 8486322021408760414342) (lf 107214866939962) (lf 7674755353052736733222) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 8043645193033766928412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892515) (lf 8855446079352376918102) (lf 1892515) (lf 1892515))) (node (node (lf 5301723143) (lf 3277117) (lf 8117450174931155845132) (lf 5301723143)) (node (lf 62125695688721) (lf 79169937670160) (lf 1044946171204288560) (lf 62125695688721)) (node (lf 53331750395921) (lf 7896161319033439420456) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727060930661) (lf 882786897200971796) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3691175943) (lf 3244397) (lf 7305739396888977145876) (lf 3691175943)) (node (lf 35737953558569) (lf 9298122862643030704144) (lf 8560172056890246201400) (lf 35737953558569)) (node (lf 134705007206549) (lf 954863182198439990) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 882798991828877354) (lf 2007157) (lf 2007157))) (node (node (lf 778267) (lf 95668450738200) (lf 945853783786012708) (lf 778267)) (node (lf 532543) (lf 927847081589604376) (lf 7674755370644922777670) (lf 532543)) (node (lf 51133398294557) (lf 9298167925027583557696) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 1044940129527726140) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13356032135) (lf 3473693) (lf 666609713080860684) (lf 13356032135)) (node (lf 15637749927) (lf 1135014321366990912) (lf 7674692304856976687146) (lf 15637749927)) (node (lf 51132458688525) (lf 7896161312436369653788) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852564549) (lf 105012756471820) (lf 7852564549) (lf 7852564549))) (node (node (lf 82209907429036952849072140) (lf 3227975) (lf 936825695555420172) (lf 82209907429036952849072140)) (node (lf 12282388627) (lf 6862945479326081286160) (lf 6936804531906789441586) (lf 12282388627)) (node (lf 1728595) (lf 8855256906177794457646) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 105014500835364) (lf 16175194343) (lf 16175194343))) (node (node (lf 85232590957988797898440714) (lf 3309941) (lf 7748515297854340235284) (lf 85232590957988797898440714)) (node (lf 12953526441) (lf 954848888546885656) (lf 936849884811231288) (lf 12953526441)) (node (lf 1108007568553951382) (lf 864793388137316410) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135041812513980628) (lf 111057050353712) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2214830105) (lf 123158389325848) (lf 891820483057057828) (lf 2214830105)) (node (lf 869299194305118368) (lf 981897974504865816) (lf 945866979670638666) (lf 869299194305118368)) (node (lf 105181121531399715726983196) (lf 1135023662652096588) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1007735) (lf 107764958199876) (lf 1007735) (lf 1007735)))) (node (node (node (lf 9597722763) (lf 3211559) (lf 1044912086343516172) (lf 9597722763)) (node (lf 102816082649227) (lf 963886881576763476) (lf 1098976173398310960) (lf 102816082649227)) (node (lf 100948774286038799349235726) (lf 9298239962830412316700) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15638257831) (lf 860290892316508172) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422773267) (lf 3195219) (lf 1044916484390027284) (lf 3422773267)) (node (lf 16443187349) (lf 819734305072136208) (lf 7748524321546269409330) (lf 16443187349)) (node (lf 8929188018558074372242) (lf 981880382318805038) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225898279995991999184944) (lf 115455096930340) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 51131384569877) (lf 3539325) (lf 9002947938064399990804) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 1134999473395925016) (lf 8560199080687033729084) (lf 9224227824150620029098)) (node (lf 991317) (lf 9298122885732774887482) (lf 991317) (lf 991317)) (node (lf 70926621122617) (lf 882803389875388466) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1335331) (lf 1008898686447255592) (lf 990906273405468708) (lf 1335331)) (node (lf 97926681115943859833552900) (lf 119854821228568) (lf 9003002015344788996178) (lf 97926681115943859833552900)) (node (lf 794719) (lf 7896161339924160348238) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 1098987173548294214) (lf 2023615) (lf 2023615)))))) (node (node (node (node (node (lf 155653) (lf 8658067577) (lf 945866978798223434) (lf 155653)) (node (lf 1368227) (lf 878307492130979886) (lf 1098993765584617508) (lf 1368227)) (node (lf 1026937276495052932) (lf 131949449314328) (lf 1099005860212736104) (lf 1026937276495052932)) (node (lf 1827035) (lf 8265105228598277226574) (lf 1827035) (lf 1827035))) (node (node (lf 13624270987) (lf 3195179) (lf 828739301008605196) (lf 13624270987)) (node (lf 1392780) (lf 981902379597906006) (lf 945857082320945200) (lf 1392780)) (node (lf 114912858300559) (lf 8264925063722461151272) (lf 114912858300559) (lf 114912858300559)) (node (lf 15503777959) (lf 909832137485139980) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161191059) (lf 3293529) (lf 8560036929110215540756) (lf 14161191059)) (node (lf 134153036513428) (lf 7822284257551779889168) (lf 7748542335944778924082) (lf 134153036513428)) (node (lf 5704933445) (lf 8855392014166615818286) (lf 5704933445) (lf 5704933445)) (node (lf 132507192074449) (lf 12818677796) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85837127663781805736280076) (lf 3473791) (lf 9003001981259928535060) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 927837185984806936) (lf 8560280145480326545468) (lf 35738222026781)) (node (lf 8120967193) (lf 9298167921729048674362) (lf 8120967193) (lf 8120967193)) (node (lf 8121032761) (lf 945860937054306354) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1597579) (lf 1157563658807279808) (lf 1044957723055947856) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1008906383028650038) (lf 7231952430489609371686) (lf 88859811120682653817520134)) (node (lf 663621) (lf 7084369465202851627036) (lf 663621) (lf 663621)) (node (lf 942183) (lf 8265123246295321624660) (lf 942183) (lf 942183))) (node (node (lf 10537279629) (lf 3359031) (lf 7231952416195958210572) (lf 10537279629)) (node (lf 131403384971431) (lf 1135030262339436640) (lf 107759387836464) (lf 131403384971431)) (node (lf 44535523155985) (lf 8855301938875533361192) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449976939) (lf 81370236092436) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981046451145187332) (lf 3473761) (lf 81371108605972) (lf 10182981046451145187332)) (node (lf 101717107957911) (lf 8265069165716397735952) (lf 1098976173398786098) (lf 101717107957911)) (node (lf 51132995510293) (lf 7822257256844736544822) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395719213236274) (lf 945847187588923430) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 6936696433977169445004) (lf 954852740864573456) (lf 108856349163556) (lf 6936696433977169445004)) (node (lf 1581245) (lf 100063611633688) (lf 936856481880997956) (lf 1581245)) (node (lf 138003407855819) (lf 954868682172563520) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 990896933730746424) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1105927) (lf 3490065) (lf 120959097733212) (lf 1105927)) (node (lf 57727112241189) (lf 927848738507571264) (lf 936839989206581286) (lf 57727112241189)) (node (lf 1053962173398212802) (lf 927827290380402716) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990819) (lf 1135024762164019286) (lf 1990819) (lf 1990819))) (node (node (lf 13892722831) (lf 3473729) (lf 7674737324360576057356) (lf 13892722831)) (node (lf 11215908654132681310224) (lf 1008885487810838544) (lf 1044949469739221040) (lf 11215908654132681310224)) (node (lf 62128917192721) (lf 8855401018067335692328) (lf 62128917192721) (lf 62128917192721)) (node (lf 13429788193594314408012) (lf 936853735786283028) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 14429642887) (lf 3375473) (lf 828743702544842772) (lf 14429642887)) (node (lf 66524279136281) (lf 8855446040869469945872) (lf 8117459206319666413624) (lf 66524279136281)) (node (lf 1098995421161226388) (lf 100063611813942) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724936103172250681428) (lf 990885382885965866) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1319067) (lf 107215269134360) (lf 891813885987192868) (lf 1319067)) (node (lf 1564859) (lf 1080969471201902616) (lf 936857581392625734) (lf 1564859)) (node (lf 68725987057749) (lf 963883575726948428) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792886373586534460) (lf 909834889686761540) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 92368641507460) (lf 3440927) (lf 7674512144379207122956) (lf 92368641507460)) (node (lf 10994520702000933650442) (lf 123156241842252) (lf 8560199070791429079082) (lf 10994520702000933650442)) (node (lf 59929625501773) (lf 8265105201110486532124) (lf 59929625501773) (lf 59929625501773)) (node (lf 16443547845) (lf 127556167467103) (lf 16443547845) (lf 16443547845))) (node (node (lf 14026940559) (lf 3244363) (lf 990868891083964428) (lf 14026940559)) (node (lf 133602945163411) (lf 6715398548333900709904) (lf 9002839868166017318962) (lf 133602945163411)) (node (lf 102158438020455122562727954) (lf 8855274920576303972398) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911055) (lf 105015708942372) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550627475) (lf 3424633) (lf 7674737328758622568468) (lf 12550627475)) (node (lf 67623924949035) (lf 85769960259608) (lf 8560280143281303289912) (lf 67623924949035)) (node (lf 8120885333) (lf 9298023806540972556346) (lf 8120885333) (lf 8120885333)) (node (lf 7986896951) (lf 115455096930352) (lf 7986896951) (lf 7986896951))) (node (node (lf 4362346521) (lf 138551552344088) (lf 107759387836452) (lf 4362346521)) (node (lf 1597507) (lf 981901273039798296) (lf 1098989367538319434) (lf 1597507)) (node (lf 121510733455517) (lf 1135024762163740748) (lf 121510733455517) (lf 121510733455517)) (node (lf 909407) (lf 909835982755938374) (lf 909407) (lf 909407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658034801) (lf 1044946171204460618) (lf 77978150488493595035746308)) (node (lf 1315106069458231330) (lf 963865988708352046) (lf 1099005860212703268) (lf 1315106069458231330)) (node (lf 127008023109831) (lf 6715371533333206204444) (lf 127008023109831) (lf 127008023109831)) (node (lf 106390194929471084095471648) (lf 8855419053356566134862) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 909804095509233676) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1080981571400237142) (lf 1098979471933243440) (lf 1433647)) (node (lf 113813078204559) (lf 8855256902879259574312) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121098345) (lf 945832893937762316) (lf 8121098345) (lf 8121098345))) (node (node (lf 14161240211) (lf 3473755) (lf 7674611227969055965204) (lf 14161240211)) (node (lf 31339772796951) (lf 9298023783451228373008) (lf 7748569357542543196210) (lf 31339772796951)) (node (lf 64327672045651) (lf 8855401021365870575662) (lf 64327672045651) (lf 64327672045651)) (node (lf 132507124957392) (lf 860280998456541222) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 121506572230805) (lf 107212047581200) (lf 91262686642212) (lf 121506572230805)) (node (lf 1423172670715281436) (lf 1008901980485435416) (lf 7674737355146901635140) (lf 1423172670715281436)) (node (lf 51133398278219) (lf 954868679756578880) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 105015306715186) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1409392645) (lf 3260675) (lf 1098992666073096272) (lf 1409392645)) (node (lf 100616656707719) (lf 878307492936286266) (lf 7674692302657953431590) (lf 100616656707719)) (node (lf 1663051) (lf 9297978754052024352796) (lf 1663051) (lf 1663051)) (node (lf 1925349) (lf 9298167936022699835476) (lf 1925349) (lf 1925349))) (node (node (lf 1140973579) (lf 3211577) (lf 8117396131735627300876) (lf 1140973579)) (node (lf 1071961176664227982) (lf 138551552344184) (lf 945864778902454320) (lf 1071961176664227982)) (node (lf 62128917192783) (lf 981877083783921704) (lf 62128917192783) (lf 62128917192783)) (node (lf 7181262891) (lf 105013292957716) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537312389) (lf 3162467) (lf 7453286327881157722132) (lf 10537312389)) (node (lf 135801968320663) (lf 8265096187314162008080) (lf 8117414170323392626744) (lf 135801968320663)) (node (lf 134705007206611) (lf 7822284278442500816950) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662515) (lf 105014501408806) (lf 16443662515) (lf 16443662515))) (node (node (lf 8117414155484147122316) (lf 1008895936393117712) (lf 127550328537124) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 954865381221548056) (lf 9002956971651933814852) (lf 16980123837)) (node (lf 9224371956933029675162) (lf 963875881427320896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019261) (lf 101162318291000) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1237127) (lf 3293461) (lf 127556167499880) (lf 1237127)) (node (lf 31339370061861) (lf 981891934036115520) (lf 9003056034351061729318) (lf 31339370061861)) (node (lf 44535388921925) (lf 1008892084881031196) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315726437) (lf 1080983765390327898) (lf 7315726437) (lf 7315726437))) (node (node (lf 13892706439) (lf 3178821) (lf 7674755338759085572108) (lf 13892706439)) (node (lf 1466419) (lf 6198808649475800924176) (lf 115455969345584) (lf 1466419)) (node (lf 132506252353681) (lf 1008898683561574440) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211051) (lf 990896931314827284) (lf 7584211051) (lf 7584211051))) (node (node (lf 3825410069) (lf 3506545) (lf 7453331363877431509012) (lf 3825410069)) (node (lf 66524279021593) (lf 756690501989793816) (lf 7748542339243313807416) (lf 66524279021593)) (node (lf 5839151175) (lf 954863184614424630) (lf 5839151175) (lf 5839151175)) (node (lf 139104664576213) (lf 105015708942384) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269911) (lf 13086851096) (lf 1044936275599491108) (lf 1269911)) (node (lf 35738222010417) (lf 116553870311448) (lf 1044943972449714246) (lf 35738222010417)) (node (lf 68725987057693) (lf 113257751363660) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 945863686705791044) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1138699) (lf 3178789) (lf 747674506507878412) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 13087211596) (lf 936842188229836842) (lf 90068884532267569981440010)) (node (lf 51132458639373) (lf 8265123215508996046876) (lf 51132458639373) (lf 51132458639373)) (node (lf 7047274535) (lf 76972189581324) (lf 7047274535) (lf 7047274535))) (node (node (lf 14027071633) (lf 3490125) (lf 747678904554389524) (lf 14027071633)) (node (lf 12416606357) (lf 7895990169053459496976) (lf 7674728338052042227762) (lf 12416606357)) (node (lf 118211795902611) (lf 7896071250339426730030) (lf 118211795902611) (lf 118211795902611)) (node (lf 1974385) (lf 108864469516324) (lf 1974385) (lf 1974385))) (node (node (lf 14698373275) (lf 3219847) (lf 8560199058696801173524) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 837761893560287256) (lf 9003056044246666379320) (lf 94905178124558541550600218)) (node (lf 6510272537) (lf 102262635069498) (lf 6510272537) (lf 6510272537)) (node (lf 16577880247) (lf 12818677808) (lf 16577880247) (lf 16577880247))) (node (node (lf 6510092321) (lf 954870333855924252) (lf 1044943972181000228) (lf 6510092321)) (node (lf 680003) (lf 1135023662652096536) (lf 9002956978249003581520) (lf 680003)) (node (lf 139103322218653) (lf 1135026961187029068) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105583) (lf 945864779774967878) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1335429) (lf 8657969217) (lf 1098989372571549770) (lf 1335429)) (node (lf 1368103) (lf 1008913530592428078) (lf 936839987327270950) (lf 1368103)) (node (lf 1035941177349128326) (lf 8855193845887406506012) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1013431976714698912) (lf 1008919574282502222) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 15944059559941) (lf 3211569) (lf 1044912086343614476) (lf 15944059559941)) (node (lf 26941189316623) (lf 1008926174237950042) (lf 1044938474622779440) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 7822257249148155150376) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132506789404841) (lf 1044940126306500620) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 15944596496403) (lf 3244381) (lf 846758097833033748) (lf 15944596496403)) (node (lf 30239992635415) (lf 981863889644388368) (lf 9002947954557074407474) (lf 30239992635415)) (node (lf 64327135158293) (lf 8855446057362144362542) (lf 64327135158293) (lf 64327135158293)) (node (lf 1990771) (lf 860290894061338662) (lf 1990771) (lf 1990771))) (node (node (lf 88521223348365) (lf 878297594512916496) (lf 909818389160312868) (lf 88521223348365)) (node (lf 12953559227) (lf 837769590141796376) (lf 9002902928456405270596) (lf 12953559227)) (node (lf 104575551798932480008470554) (lf 1080969471202000960) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599027) (lf 860290895269298232) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630683653) (lf 3457291) (lf 1044950569250971730) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 1008908582051905594) (lf 882796793678037030) (lf 6715398561535624495238)) (node (lf 99739700883462732043010058) (lf 837755300651417628) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925351) (lf 8265123247394833252438) (lf 1925351) (lf 1925351))) (node (node (lf 3154239499) (lf 3440955) (lf 8560136003903971360780) (lf 3154239499)) (node (lf 62125695688745) (lf 819734300642705424) (lf 936859778536783920) (lf 62125695688745)) (node (lf 7583965261) (lf 7896134297435675148328) (lf 7583965261) (lf 7583965261)) (node (lf 16846250155) (lf 828743701672427540) (lf 16846250155) (lf 16846250155))) (node (node (lf 1237015) (lf 3211625) (lf 9002812830075578630164) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8265105194513416765456) (lf 7453367412465659838520) (lf 9076653869361651826838)) (node (lf 134704470319253) (lf 8855301946572114755638) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315699) (lf 860285396771553322) (lf 16846315699) (lf 16846315699))) (node (node (lf 270351) (lf 107212048367632) (lf 891810587452260388) (lf 270351)) (node (lf 16980091037) (lf 102262634922008) (lf 1044942872938086468) (lf 16980091037)) (node (lf 53332555817037) (lf 9298140903429819285568) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366077) (lf 936853738470637628) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355835527) (lf 3277083) (lf 1099005860212703327) (lf 13355835527)) (node (lf 10920940896786848227366) (lf 105564055994432) (lf 7674647268860702900266) (lf 10920940896786848227366)) (node (lf 59928551710789) (lf 7896134290838605381660) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852630117) (lf 9298240000213807661152) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175854093) (lf 3342661) (lf 9002920912068589207564) (lf 26939175854093)) (node (lf 11289920813158002606098) (lf 7895909104260166680592) (lf 127550597431344) (lf 11289920813158002606098)) (node (lf 1080987069898670224) (lf 1134999473396580392) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7449927727) (lf 105013293449236) (lf 7449927727) (lf 7449927727))) (node (node (lf 6107144219) (lf 3195253) (lf 846758101054357524) (lf 6107144219)) (node (lf 12953526455) (lf 864776894657298456) (lf 9002920936257845018680) (lf 12953526455)) (node (lf 135804116066455) (lf 1008906380142968886) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 108864469516336) (lf 16980549861) (lf 16980549861))) (node (node (lf 1564823) (lf 117660831105048) (lf 936852081955274788) (lf 1564823)) (node (lf 96718788228421268288176160) (lf 131948912148504) (lf 936859780415881290) (lf 96718788228421268288176160)) (node (lf 68725718491165) (lf 1008922871206674508) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056891) (lf 1044942878508122180) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2885902347) (lf 3309861) (lf 891789696731217932) (lf 2885902347)) (node (lf 12550758539) (lf 1080977171206242382) (lf 882803388063301680) (lf 12550758539)) (node (lf 100344827939109294114897932) (lf 1008892086491807772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040927463) (lf 860285394758287372) (lf 16040927463) (lf 16040927463))) (node (node (lf 1812111379) (lf 3490127) (lf 882786895388770324) (lf 1812111379)) (node (lf 16443138197) (lf 9297942718657935556624) (lf 882803390747803698) (lf 16443138197)) (node (lf 133605092909203) (lf 9298023799943902789678) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129722499121) (lf 114362027737124) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 33537319477269) (lf 3441021) (lf 8117504222524730900500) (lf 33537319477269)) (node (lf 138001260109995) (lf 1008898681950502936) (lf 8117459208518689669180) (lf 138001260109995)) (node (lf 794709) (lf 9298113878533520130106) (lf 794709) (lf 794709)) (node (lf 1112522164304265398) (lf 860288695843356722) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12953329809) (lf 1080953531236483100) (lf 111057922768932) (lf 12953329809)) (node (lf 1728707) (lf 1135024762163740696) (lf 1044949470007853136) (lf 1728707)) (node (lf 1135028616763703452) (lf 131949449314380) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056431) (lf 1044957722384859206) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1335431) (lf 17249050817) (lf 990906280049344592) (lf 1335431)) (node (lf 56628540137479) (lf 107214061633582) (lf 7748434242956652068902) (lf 56628540137479)) (node (lf 7047012421) (lf 8264925057125391384604) (lf 7047012421) (lf 7047012421)) (node (lf 843877) (lf 8265105231896812109908) (lf 843877) (lf 843877))) (node (node (lf 9887797112474035109892) (lf 3162419) (lf 7231925394598193938444) (lf 9887797112474035109892)) (node (lf 91277957943850287122169870) (lf 1080987066810892384) (lf 909834881834975280) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 7600923341861002149928) (lf 1712209) (lf 1712209)) (node (lf 128108541542568) (lf 76973062479884) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 936830091722620948) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855638) (lf 1134986279256686608) (lf 8560280139982768406578) (lf 93696104730989123407855638)) (node (lf 7852433477) (lf 9298239972726016966702) (lf 7852433477) (lf 7852433477)) (node (lf 7852679219) (lf 891803992060379174) (lf 7852679219) (lf 7852679219))) (node (node (lf 103914386137229) (lf 864780748316999696) (lf 801734195516096548) (lf 103914386137229)) (node (lf 12685107357) (lf 954863182198259736) (lf 909834884116725828) (lf 12685107357)) (node (lf 138003542139091) (lf 927847084408291392) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 909832140437930040) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1613957) (lf 3293453) (lf 1098993765584724050) (lf 1613957)) (node (lf 8486322024707295297670) (lf 1135014320964337722) (lf 8560199068592405823526) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 8265006121918684200988) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990891) (lf 1008923972329013334) (lf 1990891) (lf 1990891))) (node (node (lf 5301985295) (lf 3350935) (lf 8560172032700990390284) (lf 5301985295)) (node (lf 35737416572945) (lf 927820693310210064) (lf 111057922768944) (lf 35737416572945)) (node (lf 62127843418129) (lf 8265096200508301541416) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727060930637) (lf 891817739512496148) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5838921751) (lf 3260781) (lf 7453313349478921994260) (lf 5838921751)) (node (lf 35737953558553) (lf 8265123208911926280208) (lf 882806689282687032) (lf 35737953558553)) (node (lf 134704470204565) (lf 963870381587398710) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867123) (lf 909832139498405930) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 188431) (lf 107214061027352) (lf 1044932977064558628) (lf 188431)) (node (lf 516155) (lf 954868679756480536) (lf 8117477228414757322822) (lf 516155)) (node (lf 68725718605901) (lf 1080969471739166784) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658419772) (lf 105015977803836) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11342585991) (lf 3490077) (lf 666609713886167052) (lf 11342585991)) (node (lf 15637881001) (lf 116559171977292) (lf 7674728333653995716650) (lf 15637881001)) (node (lf 59928551710733) (lf 8265096193911231774748) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852564517) (lf 105013293342740) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389090458612408334) (lf 3260743) (lf 9002947933666353479692) (lf 10035389090458612408334)) (node (lf 16308953267) (lf 756683907336044560) (lf 7231952437086679138354) (lf 16308953267)) (node (lf 50033618231379) (lf 819750797746552878) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194319) (lf 105014769303588) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537361555) (lf 3342709) (lf 8117450179329202356244) (lf 10537361555)) (node (lf 105565532897448) (lf 963856087935844376) (lf 9002947957855609290808) (lf 105565532897448)) (node (lf 1108007568553853078) (lf 7822284280641524072506) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 114354578513968) (lf 2023543) (lf 2023543))) (node (node (lf 2214830097) (lf 131954482479128) (lf 909834881834975268) (lf 2214830097)) (node (lf 1153027620231151800) (lf 1008919572671741976) (lf 8560280153176907939914) (lf 1153027620231151800)) (node (lf 123709890978005) (lf 981902372551442508) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007727) (lf 107759388057668) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10403029131) (lf 3309863) (lf 76973061996556) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 1008922875703066708) (lf 882806686598234160) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 1134992876326813724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911047) (lf 882810539720867852) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570453523) (lf 3227987) (lf 81371108507668) (lf 5570453523)) (node (lf 16443220117) (lf 7084387473004291375120) (lf 8117459203021131530290) (lf 16443220117)) (node (lf 8929206032956583854226) (lf 1008901980485681198) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 111225344864161882050265136) (lf 120959097602084) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 51131384569869) (lf 3359103) (lf 8117513229723985657876) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 819750793317302296) (lf 8117504244514963456060) (lf 9224227824150620029082)) (node (lf 696345) (lf 8265123232001670463546) (lf 696345) (lf 696345)) (node (lf 8121131113) (lf 1004410480989077554) (lf 8121131113) (lf 8121131113))) (node (node (lf 303139) (lf 819750800632234030) (lf 1044949469739221028) (lf 303139)) (node (lf 125908377182341) (lf 1135026961187029016) (lf 1044950569519480914) (lf 125908377182341)) (node (lf 778331) (lf 8043735292514105196622) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 1098987168514957382) (lf 1958111) (lf 1958111)))))) (node (node (node (node (node (lf 548869) (lf 8658067569) (lf 990902981514461258) (lf 548869)) (node (lf 1400995) (lf 95668450983982) (lf 1044956066809085988) (lf 1400995)) (node (lf 1630279) (lf 1135039055815114776) (lf 1630279) (lf 1630279)) (node (lf 1827031) (lf 963883578008715342) (lf 1827031) (lf 1827031))) (node (node (lf 11476885643) (lf 3244331) (lf 846753699786522636) (lf 11476885643)) (node (lf 12617859212) (lf 1008923975214694486) (lf 990893079265738800) (lf 12617859212)) (node (lf 131405666967751) (lf 783718702192640040) (lf 131405666967751) (lf 131405666967751)) (node (lf 9076870068535266164902) (lf 909804096918732812) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 3359067) (lf 9002758786880050085908) (lf 12013723795)) (node (lf 134153036562580) (lf 7896071233846752313360) (lf 8117477217419641045042) (lf 134153036562580)) (node (lf 7852433491) (lf 954858786567913518) (lf 7852433491) (lf 7852433491)) (node (lf 141303419314385) (lf 7248535588) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 85837127663780156267462668) (lf 3506559) (lf 1044916484659019796) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 954858784151683096) (lf 1044938474891575356) (lf 68723839311931)) (node (lf 991257) (lf 1080966173204283450) (lf 991257) (lf 991257)) (node (lf 113643749955258445950943288) (lf 990896933328093234) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1597587) (lf 3162371) (lf 114362027966544) (lf 1597587)) (node (lf 100617059377319) (lf 1008913531129298998) (lf 7305739406784581795878) (lf 100617059377319)) (node (lf 7047094341) (lf 819740899189112860) (lf 7047094341) (lf 7047094341)) (node (lf 942187) (lf 8855419056655101018196) (lf 942187) (lf 942187))) (node (node (lf 10537246853) (lf 3424567) (lf 7453313345080875483148) (lf 10537246853)) (node (lf 855780147877691534) (lf 131952335061104) (lf 1098986069003108400) (lf 855780147877691534)) (node (lf 6510223439) (lf 864783495485456424) (lf 6510223439) (lf 6510223439)) (node (lf 8255283307) (lf 860278798225293332) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537312403) (lf 3490145) (lf 1098959680723877908) (lf 10537312403)) (node (lf 101717107859607) (lf 927820696129224720) (lf 7231970454783723536440) (lf 101717107859607)) (node (lf 64327672045589) (lf 837769594302578742) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896691) (lf 990896932522786854) (lf 16577896691) (lf 16577896691))) (node (node (lf 8117288054694580748428) (lf 954870333050617872) (lf 111055640854564) (lf 8117288054694580748428)) (node (lf 12953559197) (lf 1135007169977434136) (lf 9002947964452679057476) (lf 12953559197)) (node (lf 120410684874907) (lf 9298113881832055013440) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 990893079467360312) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2617434119) (lf 3522833) (lf 120953527591004) (lf 2617434119)) (node (lf 31339370061863) (lf 954868679756505152) (lf 9002947947960004640806) (lf 31339370061863)) (node (lf 981897982089117834) (lf 954848888547278876) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1597603) (lf 8855446081551400173658) (lf 1597603) (lf 1597603))) (node (node (lf 11745222795) (lf 3506497) (lf 8117459182130410602508) (lf 11745222795)) (node (lf 11216124835161333678120) (lf 1080943082922508304) (lf 114356457701424) (lf 11216124835161333678120)) (node (lf 132506252353743) (lf 963862687287787560) (lf 132506252353743) (lf 132506252353743)) (node (lf 13429788191944845590604) (lf 936830092729516052) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14429905047) (lf 3408241) (lf 9002839851673342902292) (lf 14429905047)) (node (lf 35737953443865) (lf 1008885489422041104) (lf 8560181064089500958776) (lf 35737953443865)) (node (lf 9003002017000365523092) (lf 1135007169977614390) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724918087124272316500) (lf 105014769844266) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1319063) (lf 5100560408) (lf 909828284765110308) (lf 1319063)) (node (lf 1564855) (lf 105561169854488) (lf 9002947965552190685254) (lf 1564855)) (node (lf 53332555767837) (lf 981897974504865868) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664395965) (lf 909834883244310596) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11275387012) (lf 3473695) (lf 8559955859918876213260) (lf 11275387012)) (node (lf 10994736881380318601250) (lf 123158389325900) (lf 909820590465564714) (lf 10994736881380318601250)) (node (lf 51132727140365) (lf 8855401011470265925660) (lf 51132727140365) (lf 51132727140365)) (node (lf 134155989721284) (lf 860268902083624972) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 10805715085) (lf 3260747) (lf 1044912086612508684) (lf 10805715085)) (node (lf 133603213598867) (lf 6862972500923845558288) (lf 7674692309255023198258) (lf 133603213598867)) (node (lf 102158438020456222074355730) (lf 837765196256067630) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911023) (lf 105015977410596) (lf 16040911023) (lf 16040911023))) (node (node (lf 14698111123) (lf 3449251) (lf 891794097328144404) (lf 14698111123)) (node (lf 94902964506261946789871642) (lf 1134992876326060056) (lf 990893080339775544) (lf 94902964506261946789871642)) (node (lf 5839167513) (lf 954865381221695546) (lf 5839167513) (lf 5839167513)) (node (lf 7986798647) (lf 120959097602096) (lf 7986798647) (lf 7986798647))) (node (node (lf 6509830169) (lf 783715955829489692) (lf 1098986069003108388) (lf 6509830169)) (node (lf 565315) (lf 1008922871206674456) (lf 8117513262709334491216) (lf 565315)) (node (lf 139103053766813) (lf 1008926169741606988) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 936857586962661446) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1106053) (lf 8658034785) (lf 1044957722653294666) (lf 1106053)) (node (lf 10773348921001831055364) (lf 963877534318641198) (lf 134148204101668) (lf 10773348921001831055364)) (node (lf 118211393151111) (lf 7084306414808068325404) (lf 118211393151111) (lf 118211393151111)) (node (lf 141302345474257) (lf 981897976518230094) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1155085) (lf 3457327) (lf 936825693676109836) (lf 1155085)) (node (lf 26941189349415) (lf 117658683899990) (lf 891816085010481200) (lf 26941189349415)) (node (lf 131405532717199) (lf 819747499211669544) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528037642281) (lf 990896930777956364) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161436819) (lf 3490139) (lf 8560054943508725055508) (lf 14161436819)) (node (lf 65424767508531) (lf 927820693310636048) (lf 8117504239017405317170) (lf 65424767508531)) (node (lf 51132995624981) (lf 963865985822670894) (lf 51132995624981) (lf 51132995624981)) (node (lf 140753663541456) (lf 105014500917286) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 103914386186381) (lf 734172510832263184) (lf 828753594659684388) (lf 103914386186381)) (node (lf 1423205656265465914) (lf 1080959575597105176) (lf 8117459212916736180292) (lf 1423205656265465914)) (node (lf 67626206978123) (lf 963875879145537600) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 1098976173398417458) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 990907379560972370) (lf 2483134469)) (node (lf 127005875314855) (lf 927843788759089210) (lf 8560136018197622521894) (lf 127005875314855)) (node (lf 50033081294923) (lf 837755297698627612) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990885) (lf 1080980466855444564) (lf 1990885) (lf 1990885))) (node (node (lf 1140973575) (lf 3277113) (lf 8560117989505461846028) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 702640708586242064) (lf 1044943972181000240) (lf 8781505959233624260750)) (node (lf 53331750412305) (lf 1008898681950797864) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943819) (lf 81370236190740) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295474325) (lf 3260771) (lf 7674647256766074994708) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 8855391997673941401616) (lf 8560136028093227171896) (lf 7010591510958326464662)) (node (lf 121510330785941) (lf 7896071254737473241142) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880275) (lf 91266713640998) (lf 16577880275) (lf 16577880275))) (node (node (lf 8117414157133615890572) (lf 1008913528579162128) (lf 7248150564) (lf 8117414157133615890572)) (node (lf 139101174472861) (lf 981886979388424216) (lf 8560280149878373056580) (lf 139101174472861)) (node (lf 9224371956933029609626) (lf 9298122889031309770816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558125) (lf 1098983324787834936) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1368199) (lf 3326229) (lf 127550597431391) (lf 1368199)) (node (lf 57727649128485) (lf 1008911880586788928) (lf 936842186350526506) (lf 57727649128485)) (node (lf 59928820162635) (lf 1080949679992700956) (lf 59928820162635) (lf 59928820162635)) (node (lf 7852597349) (lf 9298239996915272777818) (lf 7852597349) (lf 7852597349))) (node (node (lf 13892968591) (lf 3227973) (lf 8117477196528920117260) (lf 13892968591)) (node (lf 32439284424723) (lf 6420169578360718196752) (lf 1044956066809086000) (lf 32439284424723)) (node (lf 131956429430990) (lf 9298167911833444024360) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584211047) (lf 990873288258060308) (lf 7584211047) (lf 7584211047))) (node (node (lf 10330428900450345598996) (lf 3539313) (lf 7674692292762348781588) (lf 10330428900450345598996)) (node (lf 11511308769138242404392) (lf 783712100156669976) (lf 8117477220718175928376) (lf 11511308769138242404392)) (node (lf 135804116164807) (lf 9298113876334496874550) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549875) (lf 105015977410608) (lf 16980549875) (lf 16980549875))) (node (node (lf 1269903) (lf 113262784528408) (lf 101162317971492) (lf 1269903)) (node (lf 70922862534705) (lf 117653516156952) (lf 1098987168515063878) (lf 70922862534705)) (node (lf 68725718556749) (lf 1135020364117164108) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609606779068) (lf 945863680263340100) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1006739467) (lf 3195173) (lf 76969035464716) (lf 1006739467)) (node (lf 12550791339) (lf 981897979403911246) (lf 9002947950159027896362) (lf 12550791339)) (node (lf 59928551661581) (lf 981870488727535644) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927719) (lf 860278797688422412) (lf 7449927719) (lf 7449927719))) (node (node (lf 936836693155233932) (lf 3359055) (lf 81367081975828) (lf 936836693155233932)) (node (lf 16443187379) (lf 8043564121643404345360) (lf 7748515314347014651954) (lf 16443187379)) (node (lf 120410819158163) (lf 8265006131814288850990) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129856946225) (lf 108858027065380) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8043618171440365453450) (lf 3375485) (lf 909808495837659156) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 864783491727163416) (lf 1098979471933669432) (lf 103916399648939)) (node (lf 991319) (lf 1135009369000869946) (lf 991319) (lf 991319)) (node (lf 16577781975) (lf 7248535600) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805813393) (lf 963877533110681628) (lf 936859778536783908) (lf 10805813393)) (node (lf 1614019) (lf 981902372551442456) (lf 8560280156475442823248) (lf 1614019)) (node (lf 139103053717661) (lf 1080987063388209228) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105567) (lf 990900776048754758) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1597573) (lf 8657838145) (lf 1098989367538212938) (lf 1597573)) (node (lf 30239724216359) (lf 1080959579020197934) (lf 1044926379994775590) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 7084333436405832597532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153045214564941984) (lf 1080977168320561230) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 42333143965709) (lf 3244337) (lf 76973062094860) (lf 42333143965709)) (node (lf 61026184060967) (lf 1008926176385433690) (lf 103361341259824) (lf 61026184060967)) (node (lf 8781650092566125297806) (lf 8264979106917989695528) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132506789388457) (lf 1044912086343999500) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 15944596496389) (lf 3277149) (lf 882786895388868628) (lf 15944596496389)) (node (lf 65424633258023) (lf 1008885487811264528) (lf 8560235103986494619698) (lf 65424633258023)) (node (lf 6241820741) (lf 1008901982096457774) (lf 6241820741) (lf 6241820741)) (node (lf 7986913395) (lf 882810541465698342) (lf 7986913395) (lf 7986913395))) (node (node (lf 103914654638229) (lf 819744752043212816) (lf 936839987327189028) (lf 103914654638229)) (node (lf 12953559227) (lf 864791188308672536) (lf 7674755369545411149892) (lf 12953559227)) (node (lf 104576584825608357357961242) (lf 105561169952832) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 882810542673657912) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630814725) (lf 3178765) (lf 115461539594322) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 1008913531397734458) (lf 7453376409769309945894) (lf 8486322024707362447522)) (node (lf 99740291179273090748661770) (lf 864776895462899740) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990887) (lf 8855419057754612645974) (lf 1990887) (lf 1990887))) (node (node (lf 5301723147) (lf 3506491) (lf 7453367388276404027404) (lf 5301723147)) (node (lf 35737416622097) (lf 837748699420622864) (lf 945866977925742640) (lf 35737416622097)) (node (lf 5436448785) (lf 8855364989270316662824) (lf 5436448785) (lf 5436448785)) (node (lf 15772246187) (lf 860290892853379092) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691192343) (lf 3260777) (lf 6936804515414115024916) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 8855401004873196158992) (lf 7674728341350577111096) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 864791192066850870) (lf 134705007206597) (lf 134705007206597)) (node (lf 16309182643) (lf 860288695306485802) (lf 16309182643) (lf 16309182643))) (node (node (lf 778273) (lf 1134996725959720976) (lf 909824986230177828) (lf 778273)) (node (lf 16980091037) (lf 1135009369000722456) (lf 9003056050843736145988) (lf 16980091037)) (node (lf 68725987057755) (lf 8855446067257749012544) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 990896933999181884) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 134153237332076) (lf 11208417415)) (node (lf 12416524455) (lf 107215269593152) (lf 8560090984400371990570) (lf 12416524455)) (node (lf 42336231399437) (lf 8855364982673246896156) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693637) (lf 1135030259722158176) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389081661512728588) (lf 3162439) (lf 8117504218126684389388) (lf 10035389081661512728588)) (node (lf 11289920815357025861650) (lf 8264843985735028801552) (lf 1099005860212703280) (lf 11289920815357025861650)) (node (lf 1080987069898670224) (lf 7084369475098456277038) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7449731119) (lf 81371108990996) (lf 7449731119) (lf 7449731119))) (node (node (lf 3959644171) (lf 3228021) (lf 7453367392674450538516) (lf 3959644171)) (node (lf 12416639145) (lf 85767007469592) (lf 8117504242315940200504) (lf 12416639145)) (node (lf 1108007568553951430) (lf 1080963974181027894) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549845) (lf 108858027065392) (lf 16980549845) (lf 16980549845))) (node (node (lf 1564815) (lf 119859854393368) (lf 990895278289027108) (lf 1564815)) (node (lf 96718788228421268019740704) (lf 8053686296) (lf 9002947967751213940810) (lf 96718788228421268019740704)) (node (lf 105181121531399715726983244) (lf 1080980466318344268) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1056879) (lf 1044942872669577284) (lf 1056879) (lf 1056879)))) (node (node (node (lf 5033517067) (lf 3326245) (lf 909804095509135372) (lf 5033517067)) (node (lf 15772115115) (lf 113262784872526) (lf 936846584397054000) (lf 15772115115)) (node (lf 1695823) (lf 9298167905236374257692) (lf 1695823) (lf 1695823)) (node (lf 16577798375) (lf 860288693293219852) (lf 16577798375) (lf 16577798375))) (node (node (lf 3422724115) (lf 3539279) (lf 909808493555646484) (lf 3422724115)) (node (lf 12685090965) (lf 7084369458605781860368) (lf 9002893911361545863218) (lf 12685090965)) (node (lf 8929206034056162730178) (lf 927837185985052718) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129454063665) (lf 114355585286180) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 33537050976269) (lf 3473789) (lf 8560226080294565445652) (lf 33537050976269)) (node (lf 138001260044443) (lf 1080956277062172696) (lf 891816087560699964) (lf 138001260044443)) (node (lf 8120967253) (lf 8265105217603160948794) (lf 8120967253) (lf 8120967253)) (node (lf 66528440295481) (lf 860290894866645042) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15100813457) (lf 107212853674012) (lf 1098989367538040868) (lf 15100813457)) (node (lf 1613893) (lf 1008926169741606936) (lf 9003056057440805912656) (lf 1613893)) (node (lf 1135030266232471708) (lf 1135039055815114828) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056383) (lf 108864469827654) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1597575) (lf 17248952545) (lf 990906273606893648) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1135002774548742190) (lf 8560090982201348735014) (lf 88858040197222780681601030)) (node (lf 663623) (lf 8855220867485170778140) (lf 663623) (lf 663623)) (node (lf 876645) (lf 8855401042256591503444) (lf 876645) (lf 876645))) (node (node (lf 9731940491) (lf 3195187) (lf 7305712370893166362636) (lf 9731940491)) (node (lf 91277957943850287122137102) (lf 1080987068958376032) (lf 936856480001851440) (lf 91277957943850287122137102)) (node (lf 5436465229) (lf 7822284270745919422504) (lf 5436465229) (lf 5436465229)) (node (lf 131957033582760) (lf 1098983321835044876) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 10182981046451145187346) (lf 3375457) (lf 945837291111579668) (lf 10182981046451145187346)) (node (lf 93696104730989123407757334) (lf 7822347307946563190800) (lf 9003001997752602951730) (lf 93696104730989123407757334)) (node (lf 5704818709) (lf 1135002771931463726) (lf 5704818709) (lf 5704818709)) (node (lf 7986896947) (lf 909832139229970470) (lf 7986896947) (lf 7986896947))) (node (node (lf 121506572181645) (lf 878307490117713936) (lf 936842186350477348) (lf 121506572181645)) (node (lf 16980091067) (lf 981884780365135896) (lf 9002920942854914785348) (lf 16980091067)) (node (lf 121510733439131) (lf 7896161332227578953792) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 936853738202202168) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000375941) (lf 3326221) (lf 1044956072647655516) (lf 10000375941)) (node (lf 1384489) (lf 105564055633984) (lf 909818391442309158) (lf 1384489)) (node (lf 120410416439435) (lf 8855301932278463594524) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925315) (lf 9298167937122211463254) (lf 1925315) (lf 1925315))) (node (node (lf 9731956875) (lf 3375425) (lf 882782500026875916) (lf 9731956875)) (node (lf 62126769446953) (lf 954842291477086224) (lf 1098989367538040880) (lf 62126769446953)) (node (lf 7584096337) (lf 8855392010868080934952) (lf 7584096337) (lf 7584096337)) (node (lf 68726792429645) (lf 891794096455729172) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12282159251) (lf 3309933) (lf 7674674278363839266836) (lf 12282159251)) (node (lf 66524816023607) (lf 8855419019271705673744) (lf 7453376419664914595896) (lf 66524816023607)) (node (lf 1098999269653364932) (lf 981884780365316150) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867093) (lf 945860936517435434) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 778263) (lf 107214597963800) (lf 1098976173398310948) (lf 778263)) (node (lf 516151) (lf 963875879145439256) (lf 909835983628353606) (lf 516151)) (node (lf 51133398229021) (lf 9298239982621621616704) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658288700) (lf 1098983325056270396) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11342585989) (lf 3522845) (lf 6789068428839538032652) (lf 11342585989)) (node (lf 127555698237606) (lf 116561319460940) (lf 7748515309948968140842) (lf 127555698237606)) (node (lf 51132727140421) (lf 954848890963263516) (lf 51132727140421) (lf 51132727140421)) (node (lf 6778560549) (lf 105014501302310) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090458612408332) (lf 3293511) (lf 8560235083095773691916) (lf 10035389090458612408332)) (node (lf 12550824083) (lf 7822176171160722800656) (lf 7305739413381651562546) (lf 12550824083)) (node (lf 102158438020456222141603906) (lf 7084387489496965791790) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194287) (lf 93464864047140) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537361547) (lf 3252619) (lf 8560172037099036901396) (lf 10537361547)) (node (lf 1531963) (lf 981870486713761816) (lf 8117513249515194957880) (lf 1531963)) (node (lf 9076798001593970114710) (lf 8265006138411358617658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147507) (lf 114362027737136) (lf 8121147507) (lf 8121147507))) (node (node (lf 4362346525) (lf 10939727896) (lf 936856480001851428) (lf 4362346525)) (node (lf 9445602264933595545760) (lf 1080977167783411736) (lf 990902975944425546) (lf 9445602264933595545760)) (node (lf 139103322218715) (lf 1008923970718318668) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 1098986074036666436) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11476770955) (lf 3457321) (lf 1098955282677268492) (lf 11476770955)) (node (lf 12684976269) (lf 1008922877850550356) (lf 891813885987192880) (lf 12684976269)) (node (lf 100949364644900102929432590) (lf 6715398561528040243240) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911015) (lf 882782499154460684) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3277139) (lf 1098959680723779604) (lf 10134659219)) (node (lf 103366442500244) (lf 7822257235954015617040) (lf 8560181060790966075442) (lf 103366442500244)) (node (lf 8929206034056095482002) (lf 1080959575597350958) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111225898279995991998988336) (lf 120952655151140) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 85835946946058649289785356) (lf 3383707) (lf 945837292856688660) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 837765192095219736) (lf 8560226102284798001212) (lf 9224227824150619963546)) (node (lf 8120868889) (lf 981886981401952314) (lf 8120868889) (lf 8120868889)) (node (lf 66528306077753) (lf 891817741525762098) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 319523) (lf 837765199141748782) (lf 114356457701412) (lf 319523)) (node (lf 125358554259650) (lf 1080987063388209176) (lf 1098993765584830546) (lf 125358554259650)) (node (lf 778327) (lf 8265096221399022469198) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 936859785985917002) (lf 1958079) (lf 1958079)))))))
set_option maxRecDepth 524288 in
private def p36336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x507230ac6030c29184e30186128c33180c30c46478c8e53faa64c1f1299151463039450a8c30f1ca305535808250ca364c2050d9150d6021943490a7259c4295533854e032c061806090c7218c0e148a792ce229aa98c05303b154aea958746aa5f1b7c385552d84de0de2a95c8d312b554a60f883e0aa4f21344ad55258196031c01455238c72007c11c55218bd2185aa8fd121252605dc849551d8a0e148428e915aaa370f24061806aaa33077c1c2951782a6060aa8ac0bf03b1217e465885e86f71e6c1bd55138cf61a72a88c57f0aee15945f8550f8db61b64324496592ce25925b5d50f2a222dbc19f8b6aaa230d2c1a28c88aa1f0d341a18349172d435622a846f21a90d068b1850927590cee1a0833aaa1b0fd41f78544aa17057c05081a4aa1320643e555079b5a0e146bc550597ae025c5645503978e0e145da550187e61adc32454ff8c72007c11d437d878a0df2647c6ab00e218a41348933111722f4445434186820d1c19e8c8e8683329c1a08d3686772e945bc833b178d53f608284fca9f7013c11d54f98d0619fc40054f784de0dea16ac20305a953d615d8cf289f70fd408284faa9e71e6c1be54f19b2e31441c28d6ca8730fd427d4237840a19ec11b488da8722232a77c0b1053d0dfe1e2837ea9db0f143cd837ea9d717b426c54e983de029407742ad87920ab2a73c3c303e20f6aa72c2a90dc71b9c3718648a9c70804038826a87c7208c1f150cfa19e538c85d845521c9538e86794e308a642faa71c459219f434c867846b216d538640387bea9bf116c22b93b0a9bb00c4a6c54db840201dc13554d98cae0fea469c91d11a5535e07c80330a2a514c47fd44d0241213648e884c842319740fe88ff11f2250c4b5887312a608441a68746a9ab2354427c8bd109d534e31a86370f4d50a63429428892f180c26480c5092d0f7e1e1882303f20f7aa68c82303f20f82a67c6d307820aec058829ca99b201c3c786bd0b7a1f0437f894792e225cc4a354cb818603baa64c3af298f20741f054c590160f4aa61c5fb1026131430654c183ea0f82003c0a50142001c0298028a97f19543da86c6a97b1964355820100e251bc134888310d9186e411861aa97701dc13454b984e209cc225489d92d6227230dc60303f2186aa5bd4b70cba19649dc54b7a3ca19548f3431d877e0c72a48c3bb292152d60408446a967058c0af8446a963181ca16802902ba0762a57c8bf295b25fc44641818bf618340c094ab924221664b988588f2f1e5c3ca86488473081411c54a981021122a14c2052851528696384552569433686693a529424e5a866d0cd08ae115486d50cda7aa11bc86654a787860f8aa52c1b901b5179e3cc85e70f9d528e0aa8598a943117422a90b8a93f1b4c15a8700913f1824067889ea93b0204225549b8bce52661db87d0a92f1acc3245495a92a4e9423690daa92b11ac23890b8a1af435c9f8846f2741524e46389279252249aa48c1ed07ad523e1df82170da60a7c0de831ea91b00fca1e8028a9171e4c0ac836a8f470f143d186d91001522630185eb0c2d521e30283c50f4a2002201c043080506be0fc83e2835b06b40e281aea90b194c1085483810e18ec31c863504fa0594014548181d20192a3fc6df0e1d51f607480a8a8f71b14a3cc93b10e151de3d984710d8d51d6127820ea8e718c43158414a8e31ecc2938748a8df07f40178212a8db1aa4361546b83fa084aa34c6ab0d85519e43c8938a8cb233c49dc95f1275518e3da8748905f20bc4ac8748a8c31dcc0a3833291c7238c4b588cca8bf1bb4269545d91c625ac436545b80320044a2cc0e900c5515e32d80350a520feaa2ac51501f2048aa29c65d042551463b981470ab5513e091944d90e6212e4a1884aa897238c4b58836a893010420154478dba1c3aa22c1c9038e0ab43fc833480d71b7c156406980d6003c03454418c06186a389c3f328811b2633d8259064e015c11d46c58d92187c362470d8e1a1fb438954438d52116436354418d6e022c224543f8c921bac3948800a87b040407f81d8a81f198c905489f8dd2125a155c3c905551f4e30486e90935001e0c481950142076407f80068fa31f443f487d2800f0814054802903120654a074003800e000c44f543b8c12125a46fc91d11bd50e64bf894491af25ac47148299052235aa1ac3ef2869220e4b58882926b20bc47f482b905624d246cc82b11b1227e354843690f721ec4b6889ea86f25b443d54358cca14f4202543387de198c20142a787920a9aa18c3ef0805228643d896d110921e64b58878910f22844af8886a85f2494421c94b108550b60a08145005150ae0a1813f00510f861e183e0a853016c11d5427916225fc4b743d587760f52a12c05d00be00a2a11c7f10fda09c415545618af215dc2b08bf2a8431bdc37a936aa83f2f5c6f8856d1bc550760af81630895506ea0d935308de4cd2a0dc45d08ae4cf2a0cc1c9039e06aaa09c42b26e1083e0fe820e94331fc43f4816106f926ce4d98a53133e0aec50249b3a826286415b89b295cf0ae41618ae6a82f505c37a86f12529505e94b86f7270d2c965929415896a12fc2548dc8964b2c946f784c116312c9625984b7093e2c92a09c2b905862652a08c053281f015c0ec540d85720b0c579540b80821012a04c5050a2e45f2a03c1ed07a5) (ReplayFast.packedGroup 6 0x574e1c5880b07a9574605882b701b5573e34b870aab9b1734404860cab9709bc3f487ed06fe073cac755c984de571eac787f506fd57160a995c38f220db2ae0c81f0c3156fe3328404ab7b202caddc3d52b731f04adbc943118156d6113833503a601aaad9c0ab03721c0aad8c0410801563640a958cab5f06e4aca55ad90ee2352ad5c5df0c2d56a63c9842f0b31569ea158334ab4b02f423f55a3893a184aad0c7a50b61567e10a831eab3b028c04f8028ab3716c42d784e90bed566644e886905aa1d9c367886aab2f00fc054559587aa557c06d55938da60ae4ac655918186563e13782aaab1b5594aa786feab171af440385d502aa1e3c21787c12ade1662ac4c7c12b0f217c4bd558582b21e4c1b6558384fa0a12ac0c0c329d155fe0278238a9cb539430654a5a94a0612abec67b047155ee0f99440aaf3058c2d755778da211f2abac685082d55ce0aa85c12ae31e3c2cc556f917a25e2ab6d46f2ad751e4363556982da1e942d755678232060a3ebc7f90ab91c0e1b6826105551bf638187d70df955960ef9563902a0f52ab0c0c501dd557e42288c6aabb030c155555b8bda5522aacc0c32a81555e40b83d52927524c306555592921c02aa9d2a108c6424aaa8c461211152ae0c294ab0c19553e464894eaa9b07dc30b554b83ee5102aa4c1f30c2d551ea6f8064aa8b249c4a65543818609bcaa0c6df055554fe37482aaaa7b19e434e553b84c254e60478284aa5b198c1ff484781ba211c38055219086216aa7bc93511a153be3c78596a9cb1f044a1892087c70f0c1f154df809601340ec54dda8560ccaa6cc1c3125d535e06d86ff108f211c4a754c58dba1262a5dc01900c152e63c78966a94702cc06e5495a346196c8d8548f8dbe0aa2a42c8b912555206130836ca8ef1efc32a87c0800f00fc0034c8f8402323aa3ac3c929c906060f08180a8e30ad4a474341aa3a0d02a29c65528e1511632e9462a80f1954a3b50d7a92a435a5b5c3c52a5926263019520930f1174a6f498588de53724c1c3c129dd26061e494f686772dac19d497f877653124bec1fd29ad25ce1f394d892e31ab4a5d496d90421c3a4b5c3f32971259e2fe94a292bf072ca2241af903e06ba4acc03328a5252e32e946a925307f4a42491d80725202487c65328e90b4e10182d2841707f410543d787760f5a14ec3c10539099e100826684d70804135426d840209b2134c20104d110ee1f5843a8c1b17ec306431f877e0c7a112c1ff044908860ff8220844707fc111421f83fe087a14fc3c1053d10de1f5843686430efc190431b877e0c6a18cc3bf06310da61de836885430f04150420d83fa0832132c20104c90b5e10182d691970eeca0343d387760f4a1e8c3bb07a10fee1f383fa89c70fb4271440b87d2102a26fc3ed09bd139e1f684e689c30fb427045958bfa16522ccc5fd0b3111f6300847c8b2717f42c9485591962152464c8cb119122e646588b89157232c45548479196211a0e1c92903852176494885c91db24a447648f5925223d245ec929121d21164948844801b22f40064877917a21da41fc8bd107d228e45e88a2906324744184919923a2462482c91d120920f648e883c920324744804079929601e24a4c94b129123ce4a588f2911f252c447487f929621fa392c9670e49250e4b98970921325cc48448b392e622ca435c97f10d520ce4bf8832920f25fc48348ef92fe23ba458c97f116122964bf88a482b7250c0ad49519286256248bc943122d22ee4a188ba915f250c457491592be2452472c95f11c9225e4af88969073257c41c48ad92da22b244ac96d112921a64b58868904f25ac41348f992d623e23f3c9850fcd24ce4c487e6926326043f3492f930e1f9a496c9830fcd21ae4be87e68e4b25443924629925e18a2434c92d0c51219e499862890cb24c431441c390d2070a430c8670385215643581c2906b21940e1483390c2070a0adc85502b501e641a8078801b20cc006483190620032416c82d0019209e413800c842707f432a8212aa6f010c29c840486cf0ef41b3436b877a0daa1b6c3bd06d9165e2fe859688f7180423d447f8c0211fa21ac3eb086910e61f5843888670fac21944e587da1392a04c51f28110dee1e2837a87c707e41f154fb840a53eaa05c3ef281554061039500a9e70f14a7954fd87ea53f2a61c1eb2985524640b9490a9b71ab4a6d54ff83ea532aa59c3f3296552d61f994b4a93b0fcca4e545787ce515aa37c65928dd52260f99488a8e70144a39548b877a522aa54c3f32951100e1f78402a8930fbca24406b879201aa154c3c905510abe1e482ae8937182424d45a98c0a16a2200c3ef080110161f7840487ff0fbc1ff444787e6111a222c3f30889125630484948927182424944998c121262198c3c706610cd61e38334866f0f1c19b44f787ea13da1c0c3c507010de61e283788477081411d423d840a08f227fc3f509fd13e61fa84f8846b081411a441787e2105a2afc6070abd1576303855c8ab7181c2ad432f878e0cba199c3c70665508e063942285d30824174427d840e09f220ac3f1082910461f8841088270fc4209444987e61122225c3f3089513f61fa84fc8aaf181c2ab45598c0e15621eec3c307b90f6e1e183da8c2f180c30b45b18c0a16c22d6c6050b5916ae30285aa8b5f18142d7541d87e6)) (q (ReplayFast.packedGroup 6 0x6060fa80c303025a9415546478b9a06120c0c1f52cfa599c061820704c201fcb4c96a7042a5aac0c0896b014a028c13f95cb29a20f841ed87eb06aa191ca148b4d1ca639546398d8117fe31a46a94b4d969a395c35e8df0969b325c6018b4d285a5a6a64bc6bd189a35ac6a08bd318d30e24ae29695114e22d25a6cc97180525ae4b581812d5659f4b33808f03ea029413f95cb29a20f846398e551b022ffc6f7880318d125ae0c081f52d56030cb3e96a72d32081c04796670786029413f95cb29a20f841ed88030fd21fbc1aa864728522d34074804f29f658fcb2d959d291a19ec4b5966b021a1a3c9fe93872c92461c9f0858d02f631b264bc55d2d352d366678b4d16e931a60ed8b6d8baa56225a6cc13192e076cac485d5195d06060fa96ab018659f4b5382a52d32023cb338c69169a07840c08b7b16ee20242e694d72b12563c5b6569190ee219aa6bc6bd16e10606b4896a110262d340f081711af20d5419c81f518d2030cb3e96a7042a0984047966704fe572cb3b94d718122e9c5db8bd90d1e1d8c0a984b90c1a06044918113114e259418d8787059a1cec18254d78d7a535c5d556a1969a078463496ab04c259f40479667180e1734ae594d717655a465a681e103ea31a4b5580c32cfa5a9c152808f2cce5a446028c07101e1734ac4958f17655a465a681e102e207d4061967d2d4e5a646bc83552852191c634860b011e599c1e18813074a0f843f487ef2b9659dc5ac868f2c9219eca7d5649a80217ccb1fc207018603a4027965b2b3a1c4c08681670b612d66604958917692d366bc835503ea31a4b5580c32cfa5a9cb4c9667169a59c45ac80a516cd2d664019429014a2d945a883bf0ec62d8cb1f8b650d1e17ecae58b5716a612e43c896490da22d64074965aac931be44a487e6ac7f1af45ab4b4d98d259f4b4c80a5169935e60fa969098d35abc2c296a11012079c0fa80c32cfa01fcb5382152d320984103808f2d560294051827f2b9658fc1f083db0fd60d5432394291af231e46288c2b097204dc3068923114e0c7c3b4969f18d135e6b1f81e72d5a35e435e8d6d29af054c1c494d69af320240f395891ada349cb2481371246229c18f87692d3e35e2ac4c3892b115ab66c383892d59535ea6b95c4ad5f07d419c9690ad5b31e46c385cd2b8a054ca6b56ab874a57c2b50c1f52d420d54b4856a9a85600a416d8332ad4f0ab4b52c7ed2ce15a8e16f837cad4359f4b4c80c303ea0e941f087ed055a0f0c3f780390c8e081c03f804f00520434a1487eb2cce16142b685571c895a7ea16855c90b7252442d548d80fe081ca46569d8c5a1a62b4dc5731c7d5a660fa835b2d215a5e1668320ad2b0d1409b96938ec60c7ab48c3a507b55a3eb47936b0f025012b47c77d0f0a4dbab35cd831cae31d41c4966aad1b15cc2bf8e1cad17054c1c487912cad2fc6b458c010ade2fc2b45c5710b0e38f2b44c5810aea2faab43c5830b022d92b3fc5832cfd5a161de87910da221aab41c1470abd5a062db8b66acff16042b48bf2acfb0e941455399a19e261c9cc846f27bd0436086810903b131c62e485cb0b6a31c2b3dc03d00cd59e62748556acef59dc2e485cd16ad59de5ec85cb16cd59d609781a4ace717242e585c318c159c61d283e0acdf04dc09c8d3cacdb004400c8066acd738547298e571c9231d4ac58df0acd30d6c3f694a6accf0ea4a63566582c20e740d2566383e617ac30a566190161e3c2de95baacbf0f140b081d8acbb1fa4387565b8dd2033c24c565991662302b2bc8b106d95956b2a8b47169212e458d5655acaa12ec2628df4acab394c25e8df0a9af58840c246a183ba201c04b94d68d3f1a7c31586a0a94b0774422885d294953b60b094ecaca7032c11882acaca313a42ad564f89de1502b17c6e92c5d593615381d3066d592e4118616ac93078425c95ccac8f1e3c3e0564585761bfab21d62103055906b1f8c750baa37c2b1fc5cd0b923142b1ec03b00c558ee09f832eac7323cc4925637828e1572455c8ab1265539640494e4ac6b5494156563387ea0fcc2d556318d9656cab17c0cf055958b60b081a8ac57215447b562982ce0762b13c5af2c4b073ca1d561986b2529c3f587ed2c31588eac38184ac43217445b558982a61e44ac48184ac3f09c4155561d917a22dab0dc1cf0b5d585e11382a9054e1fe4b0b5619844e0ab4b0bc1d3066958562749450ab970e5cae54157813a055c038836cac2709bca9fc0cf2a7d58463fb87ceab8307ccae0560f80765836a6f8028ac1700f420056098d02105aab0c1f72ac1581e0b185e10355555e0f69556a943528494f560583ee206ca20560392122482b00c62d293957fe1ea95fd830a57ee42e88c6abf302cc06d54d78d7a535aafbc81f288157d640c947eab97572c13783e1038a0724ae355f38fea563aaf8c821298157bea12815d287a0692aadc81b2ab5057e0ae815f284953b613794ecabdb0984ae1c1532b8557ae0ae815f0051570e1c495c2a98f07d4a6348f1921223c2348c691108d04a60ae8129035157a63f587f30f9d579e41f894096d705845b595c90352040ca9255e588ae4a92af1c76b1001578621795df8dae11f2398c7311001577641083e0abb7507424d55c982c25722aecc05100c5575e3cc85df0f9d535e05886d329ad57560a983850309) (q (ReplayFast.packedGroup 6 0x2e47888a471e623b6c0ab8f2b0ca61d0c019946b10e224ec1e283c914b20d84786807f04fa3cb478786a30d6e1bcc78f86c308b21154b704a598e8602e47888a471e623b6c0ab8f2b0ca600cca358873117621b444e96f3078a0f0c16b838d0e4605ec7918f270a5a5b0452c8d5c8173291c79881571e563b6c1e283c305de57147898f2304a25bac05c940aadd73b6c0ab8f2b148e3cc41778f130706194c3a1803328d621d442696f30226072c0e883c7078639bc0d28177184a046c287c345188102e65238f311db6055c79586530e8600cca358875109a5bcc05c81230a26143cb70cf172d823c9a05cca471e623b6c0ab8f2b0ca61d0c019946b10ea05ec1c48f270172144c78b96c18cca5baaa05c25f1925291e1c18edb02ae3cac3298743006651ac439895102261cec1a783052b8a3c8c28a94451e591d0e0ab8f2b1d4e291c17d8f310efa3b6c0ab8f2b0ca6502c11f820d10e625447538a4705f63cc41a782f71e2a1d0c3da8f2ca8173a9c52382fb05ee5b840ab8f2b2d823b6a6d6c3c707920f0c6b2ccd7068a2e02523cf131db6055c79582510ffe1fc41e186d58daa3c3c523870b1949291e3798f2c8dab097c0abcedb02ae0e4e32c8f2c82af3b6c0ab803328d621d443988bb0daa3cc43308dad01725be4523839307663c52523c5011db600cca3588711276291c78a81771cde502c52cc51f1e2d291e3e38f2d1e4e5b642e886c681732134b798edb006607f472f83c507720f1c1e483c30242048c0ed8a591aba33ac6968a4702a604dc6d280b92d2929664268edb00665bcc091812103b607f472f83c507720f1c1e483c30eae370452c8d651a7233d4b4a8153026e02e645481c3017202d44184dad8f5236b4b7cc6d51e62140433081570a123c8cb6ec72b0eb536b636a8f311db6055c019946b10ea234c42696f30242048cb6e8dad1cde05dcb7bcf1505f205347894dad8b6607543fd83c32dee14b42ad85870ae236b2b7bc08f03b6397c1e283b9078e0f241e18d5d19d634b41c48153026e3c540c2827f10ae3c34787829110655bae29b940aadbb055c76d80331e4e05e42ea8e6f07f65baa36ac34f1db6055c019946b10e6254443a884d0daa1484b6e434f8e3a0d3c78856dd82ae5bcc1e383c32dba34a2b79c0f901ee3c8cae28f10adbb1d1c76d803302425b5c1a28f128dab1b54b6bc3c707865bc2b48c7470f5715cc27146d58f561b5473755c5878a0f1ca9dc10f0e6e0ba23d5cf2d08de3c5c3bdc6632d8d1b5676d815700661b54a358f1310e6254439d811306060d3cb7146d58a0214a478b866328150d3e1e283c70e2a1c6c174810f1e45055e76d8e5f078a0ee41e383c907863a9cb6b838305ee0bf41788f131e623c4432e871d1e5a5b641d983b102ae39bc13f8f0f1e1a0934106887310e2254449d834f14b2359469c8cf518861d0c3a486c706c60d9418786d50ba2061e42b8186869f3b6c75396d705fa3cc432e82f71e26055c7378f0f049a08344388897007e0ec4796834f0d7a0b2c06980a901023c7c22a96ea869f3b6c7898f0f049a0834438893b2db20f241e186c30dea3c8467482bb01d22c0a0abcea72dae0ec479696d91db60bf4798865d05e23c4417b8f130706397c1dc802f28de5b74b79886d10ea21cc43887af0f56227441e8951115e24ec361953b1e1e0934377878100761c743a38501069e0c3c099893101e222cc16b95c502ad1b5632e81fd0ef60d0c435820d0daa5a42b71c7810e8d5b5eb6b8f11078a0f1c08182e90e2a3b6c17a8f310cba0bb47898f150fee1fc41e18f2d0f961ed469c96e310e625443a196f5868a2f22b71cedb1e621974b71820cade75b6476d946f2dba55aab6cc6ab2db23c32b6bc3c707865b5cb78c25d06b95b5e7878edb1e5a196478a803b059a0f141e48f1306020934106887112760a2c141807f2db209f435b8f1f2dae1b1c36187b90dea3c9c790819f28f95b5e22a96d6addf20e404d56dd88e211bc7938f170cc65b72b76cdbd068a34d2b70cf2d1e2a1fdc3f883c32dc23cc2b75d5351e2d5ba678a83cd1e1d5b9e19f833d2dcb0484a938746adc73c547898f310fee1fc41e383c31e5a1f2c3da8d3906863702b70c7cb0f6a32a2b6fc64d0de61b0ab6ec46f2a6e3c5aaf3d5e701395b6e038809cadb30f141e486a30d5209f40458f1ea9c71aaca714839907221c2b6bd4351e2d5b56090944d12515b4e3118692ada300cc090944d041d5b3e39180fd09c55b36a3596cb8e8e5b264a88872ad8f00f4a1856c58cca0ffab61c71d0e8d5b061278f0ead7f1caca7e4235809e08d2b22c6d32c8957de26395f6a98b132ca6256bd877a1e4443556bb914a22faacac81503d20b0caca56b9ab5a083a39ac637082a1cd2b5bc207040a0aa239ac4f50abd1cc639a8730ad6b1e443e0561f80525494b0f56b38066082ab58c09703ba0612b57c66528915ab640f81f7099a1862b53c74d0ea61b8ab52c2ab055a09cc1158648ad43185cb4dc7eb0ab959ae36984c305761c02b1fd63f1ac559260fb84cd2bed58fe2c38ba8abf307342d855df817a577aaafc7eb0ff21c2a0d8c927117a18340d88598a9af05b43d285ac818302fc0608028a91b557c1eb4d8182a61e441b54c97901216dc3064c6989a651021f0c3ab07c12d360f584af2bf125ae3b4813d063d) (ReplayFast.packedGroup 6 0x32ec7458e671cee32f41778e9e99775a440748cbb084a3e7a65dc0372b8a0bbc65d9033197a414a65dc1d50fe2072c3fd825d0ab61514a208cba997b3fec1074cbb8a3e32ec2b48cbcad2303a42128ec49f7f02e41208ead017209047df8f7105de3d327dfc0b9048200dcae2946b1ff63d8a4a5c1032b8a02e473e8fcd1d7200cc4a58fbf1ff6083ca31c2411ea13fee38d851501f221b443a887311f221344a884e3024215cc3a34fbf81a600cc05c8fdf05de0bcc7cb8fb10486083c438889701d23d447e483cd1fb61bd4165494b806657147e680f901720f141e38f510482083c43a884d12963ce403f972d0c7a0ba400980a902e214240914f9d8a2a1c6ca31494b81723d4412080332b8a3f34107887312a221b447c80f904c2252c28a871b2d2225f24a5cfdf05e60a0a081c77f2e2a18f41788103129639f27cac28f079a0b124a5d72d0505040e17680b9006e040c4ae8877041e0e4e12082431e99040e17697150e2a0bd4ae281031d163a7c73b85112dc5040e17882ed2e2a18bc31e863702060bd4ae282cd04125c3c7fd972d0726252c3c08f369297252c3c08f949b5b0cfc1a58b7c92971c543a4803f006e190c3178637017207fc4a587b710da220c7df828f1b5a25c47d48fa51f3a1a740cf8081284a02a27dfc7811e9936b605c83cd051e36b21c9c0370172414c1c98fbf1e92090c1078871112e1a643768f71079a5cbe14782c6ae5b0f141e48ff09ff7571417a970f2e2a1c543a3803f084a106c81595d91ff55c3e28e850520751dfe214877ea05703a4815477f81720914106887310de25444158fdb2e1e3f6c05c866d048a1a2410a87ff0fe20f0c349877f1fbe0bcc1778fb11f2e1c2c7a8825f079a3292b95c0d300c55ca679c9727851e3d423bfd5c51f9a1dfc38d8f9705d60bb47d88eb90a2a5112a03c6ab280d5c961069723a8f21b0a738ce712e0a3a12b90c2bb0d855c6615d82c3170150e6395943887273ebc17a8f74817302e4b8c8392ae3f18f413e571d81f20f141e395c505d21cb481d571b81ee03e477195c51df15c661e383c904b608da049c093104d5c0682b852320890e4e05c970107255c5e4158692ae2b0f141e3971382060ba2b88c2c3057633aab87c6f31ea15c3613e8282ae135c141414393ae120e4c7ea4ff180fe09f21c9c39308363fc2b85c07101355c261c9842908463f02b83c45528d95c161e283c92e071adc045827cae0302e4b6383c9078e18ac027823cadff16146ef56fd85860aec67456fb97ae5b56b6a8d44adef2c0c57482b916315bce31a8448adab0cf41a28d96a8bf08f400794309e2f193c78b4f3197f616d46004f2d878e0f0c1ae4f2b8c0202f40e14f27956a0cfc55c4f2181ee5b5278dc47701a6517a78bc71d14b13c5648088749db720c443a4ea785d20c0a737c7f703a214c429b85ac87270f1c1e4834f8d0a016c11e40b99e363c9c1a78f210172119479640b987263a9c05c8f1708060e4c75380b91e2e50d41a78f211e361fdc3ff87f10cc63cac3848f2d0f921bc46fb8f1b1e4e0e4c75387b30f723c521a7c0b91e2e0e4c753834f1e56291e3318402869f3b6c3298e6f10e6254405c8f171e363c9c1c98ea7286a3cc41a78519148d39be76d96f31cde51bc79656f381d20e4c75380b91e2e010cb05812f1e27018c3a1c019015102e678d8f270e863c6c79383931d4e02e4b7985231e255bce76d96e9806e197c1fd88d528b321dca354f1b9e363c84a2c84251e2d3c5678a82fd1e6151661c98f0f1d4d3c7e436887510e2235c41e893b086e026c25886c29e370e4c75394591e565bac78b8f1f08363c6a78fc05128b23cac1c98ea72dd63c5c05c8f1f0a3a3c4e79882fb05fa5ba47894f1fa8b23cac33c841509023c7cb7983931d4e14bc0828edb2dd63c5c01b865f28d621d446983fb08ae39bc01f819f02655bcea2c8f2b0cf207543fd855b1e215bae3319536adc301cc43a883d01395b662408712a8b30e4c75384291e2e3c3e021853908013c36021840087270e4c7868f0e9e47166ca4e4f1180a2105a786c3930a02147cb628f169cbf01cc04e4393ade63b6c019945910da21d4439889d109a2544091812107265b8479896f72dd65bcc7868f2728b221b444e887312a23b6c0198875109a048c09083932dc23cc479696d910e224ec05c8e5f078a0ee41e4838507161b0440a96fb1e260bbc78882d30e461c8438f81371e460c7c29688a719c61b4c49656fbade6516476d80332df321d44268156add75bcc7868f2728b221b444e887312a23b6c0198875109a048c09083932dc23cc479696d902e221c449d80b9078a0f1cb758f15070a05dc1c582d71cde1b1c78896c10e5a3c5c174846100260084a3e8f20add702e417c82f31e263c4419e82d4adc302e40ef834f0e921d1c1c5880b06963c541e98f1311860bac4538f112d2a0b521c9c3931db5516676d8033072651aa786cedb03fa3c3479889591e1a3cc41a7887312a2514c7964f0d9db600cc36a8f170cbe3c3443a946a9e1b3b6c32f803311a60fec3a1c46b1e591b5633296c682af053409040b99db6055c79586530e8600cca35887312a23c3405c8f1502ae3cac76d87ff0fe20f0c17c8f1304a21b52a05c05128b13c3e2908f309e1b3cc41a78a598efa14843a34a478efa1d1a05cc3830516)))) (q (q (ReplayFast.packedGroup 6 0x21b443a887310e22134469893b05fe3a6c44e88831cb601d473884550a3e0fea0adc3611ce20e2474d80b588aa1aa436340799136040c03c80b481f70c2c1a840b59d7200cc7bc8e6305fe0c140b98fdb0cb251ac436887510e621c4441889d109a24ec03a8f3905c65cb203ac8bb067203dc05c83b906c21aac0ad82d705a6099c13587b10f5a1c7c18a828f05360a6403a892f016a070c0ed80fa82e73ae43d487551fb600cc731865928d621b443988711106227445d893b02b63ce4b9686a30c6a3d4436086f30dda1a647ea415b81ee02e41dc83610d56099c13582d7071e0e4416986c105360a6403a871f0e4220540ba831529b101e618280791d62056c130828282b700dc32f946b10ea234c79a851f2e0a0fec7c084551f1901e601b865f28d621c449d886d113a220c03c851f02b63aacb82972d1d823b54351862d0c7a115436387a90eb5056e1b0815b04ce0994313800b05ad056e76e80b881f70d8445d838d03ca202c1eb88c7117e070c43580fb00ea1e3c0ad40b5878a0f0c08d838b175101e632f80371cd63bb4a3580f707ce02e40ff83b9078e0f241e1886d10ea2134469812302420fec0ba81731dce0e146968ceb062a0b4410d821910d2209c3518431016a5cb403c8e6110c13b9e1e28ee69ddb03dc32f8037078a0d84a358875109a0484773c5871ae539ae05c83c5079239ac755836119c63b761478eac9cd7197c01b97051d823b54670d46b08aa21d446983fa997b147c758494b919225a244dcee91cd6109420d8ef51dda226601c940a852b02e41dc8295052e536243ec81107ad151e24084108a4b3a8c2948f0885c718b431e875a843f088431282d482070f141e395c5020614947748e6b1df2087c78482f50e5a0bbc1798ea305d23b9477390190a26004c00d82e31dba151c77080b9078a0f241e1828f079a337c6758c1707121d5c67a4547814a018a171c035078a0f0cb82972d1de23c1477086a308aa0f341fd88d5119e213c49d81230d8e0e24b1f421f8206149473595c51df23ba410f97151d460b8c76e970504fe3bc47738f051f3a11544ad88d328ad0b8e0818f050206571477c871b0a4a39ac7748511043e5c5475183c5078e0ba400980f10042006c17187490e8e00d405c8f9d28a63b9c77e82eb03463b940548ee1048e034c147887d1096048c09081db0a8d21f644c88d105921af4a2b47ab8f560482171c5110e360f9c05c81ff12a6254444188f909c613942a5858b05c65274778894b12e10b8e05c81ff0d4618d431484170ce63bb210fc21f1e090b161e283c9078633a41c38ce0843f18f4b968edd2b8a3be4288871b01721aac10f800b2e363a8c1788ee70f6a1d244a98883129609a210fc63d2e5a3b74355862f0c6e571477c85110e36087c75182f11dce1ed43a4902f12ae240449d84e5197a52fa10fc63d2b8a3be4288871b058a256c10f8748858b1c6c801421f8c7a5cb476e82e30c86571477c820901721ed43d98ee71dfa0bac0d18ee51dc20a3c1628039043d0b16b968edd0d561c6c03682692006222210fc0b92e5a3b741478247006a144438d8029008a02a480180d310fa226c10f96e7058940be1f380b903fe24fc43286c10cda1bb434c8f00a007144c48088d309ca515c65ec58b08aa5274778494b851e3b823bfc879044514960818ee90cae3c12081d5c50172040c32f865d1f9a3f7c17782f51f2e3ae4121803320325acc43a884d029714240ab4103878a0f1c3bf81031296052c2928cbd2dc63a7a65ec94b02061dfc0a585251cce57147458037197a02e47cac2411ce51496ae280b91f2a14948199003205e09047b5502f806e32f2801c3c5078e5b8c8294f3f8ae2138a1c9c0370726083a292c0372b8a02e4b6b85010a261494294903b205e198439682ef0eb63e843d487c70486083c81b88711276400c36386a30d565cb479f5003a06e1154b849002adaf5b5cb8e873b2df25cc61d88306ae3b0e4c01b9019041e21d442681232e1f05c4b7cc0391e255196009802101510e4e1c980b8a88b0feca3286c29f2b00dcae28ec91f2a3acc1778ed90a221c6c1758eb71e5a08fc107887312a2511476a4f9586723e5418383c5078e5b8e39682e91f7f004c00d80629f2b571417980b904863b2401b8ed90a221c6c107886d10ea21cc438888310f2234c4a8889707f61d1c3a48ead0172090c05c827f1d563b5414786ab0d7a0b1c134833f1977002410f414b929600dc08195c50172034c65d824302963b247338f951db2144438d820f10ea21cc4388ead11a6254444b83fb0e923efc13f8eab1daa0a3c35e82c89f7f0ce41834f95ab8a3b2405c824301a600dc179820f1d6e21d443888d3112e14141fd8ead1f2a3aacb828ec108aa3b520a5c0b91976090c4a580370206083c43a8873109a234c4a88fbf0296147c80c80b9006e5a4612196f9041d4066078971c8297515c07480390a521cec19c95c504120f141e383c30676017418396910296048407880f905d24064321844d00520204801414b8a52052cb715691ab8a5154b4856e3870657142a387470e365a4680c8461206d151e39d95c5059a0f141e383c3068a0d2c6908d2d02a6151c2d9818510ae22c41b58d810e321d227dfc0b9006e090c1078875109a571474580f90a26055a65dc94b006e040c3bf95c51f7e) (q (ReplayFast.packedGroup 6 0xa14145839b04f919c6039845d013510c603986a908610e4e0fe83928a8f132420a443188ba10da1dcc8ff28dd0e4e78a8958852b1fcc3f582638eaa1f2a10dc7732d05061e316862b090210540bac0190891056ea7b83fa82af090410741238b3653f203ac30b1ced011e44d8103008e140403a80370cbe055c18281751cea399c73d80f728d621b443a8871113a213449d812302f6056c74782d70a5a1c8c7454175830e197c01b850104363adc0ba80f710ea21340918171084a0e347da421b806e197ca358875109a061c17f821b0852106c2128ed11d7a3b1412e80511239086e28080f7024604840b8817b04361094218421b83aa1fec296855b078a0f0c2c385712a0d061e32f80370a0207543fd83c31d623ddca35887510e6213446988bb07f61d5c0c3821b02f60e241c28f871b8214b42ad856f1b5d086e75885010fe2072c0e88123024a03e47c2852d0352185cb43858718e9061e7bb8eb10a020f143f881cb03a2061c091839101f23e1429681a91f0e185c2e48c32830f14040ea83c50ff60f0c0bd8f870a5a58fc7c2855b071603e46bd85710241055e03a80471136040c0c383030cbe00dc131827f02ae3ac43d68eaa82af00dc14a8875109a21b4441821b1eea09fc79a850101723e347a586ab051e09a40058156852b197c1c9421b81ee00dc28080b910da21d444e884d0246048414a830b04360b5214ac171084a0e347cf421b8e461fc40e583c7043614b430b85870b063552131c501017239d47338e7701ee5a420c3c89b00ea011c2808103030e39d41318e66830f226c03a8047020609fc32f803707ce140405c81ff03aa1fec17c81871d623aac76a8ed90d561c74a35886d10ea21a446986690ce60fec75e846108aa3b1476080810902111cb288410830f0be432f80370a02061c07b829520ae51ac43a884d11a6048c1fd817108c2218214ac65f006e151ca3541878cbe00dc28080b903fe3e347c889591ff621d47c288d307f611ac23084551f0e3e0c7c0859b296a120420d8f7e80eb011c280889b020602e47bc8e7d1d7201d41858315062e3e5c0c38b7d1fb61ec401981031ef203dc73e827f1e7251ac43a884d024604840ed8871112e21cc4a8886d113a1aac1c18e63017207fc1dc83c907861c7416b874928a60d8c1b287af0ce206147a882951406215c1209599058d2df632e87b185f23f7a0c3ceb90066061ca3586591fb5061e7d88f791d7203dc019850110da21d447c884d024604840bd8fd1060a03dc280852d1f9a1c8c79f40758172518c07b803310f63f7c03a8fb1041603dc280886d10ea227442682d502461c8c0bd8fcd0a5a3f4203ac03301ee02e43d8821e808f226c03a8047030d21ee32e871d041e088616a889d10d9087e10f886d041e188430e82d510f6088210fc879113a087a3d8c27f2e51061e73e827f1e72040c7bc8eb901ee0e0c05c81ff07920f0c5be87b1030e30a467582f91fbe0ec41d989591fb6306c684886d03be1ecc44e8670985309fc79c972701711ec613f8f391d7202e41e383c90a421ec25bec27f1e723ae405c83c707921c743d8cfdf05f23e5c7a8830b029a0a3c5be41879d7202e41e38f9706161ec2023c0751136040c0c380471ccd1ec60a68b9c808f147c0818e75008e39c432f803701721ec47ca820e8f6321d446983fb0cdf115474d404781ee396c32f803707ce147c0238e7704c70be43378e9e808f02e40ff83c507720f1c1e483c30616090c6928cd91a5a083c1b1828f0532098c1d883b310ea20c46148d4f008e077cae98219906622fa0c3c187197a061c10c851f0f5a147476c47ad8cbe00dc05c82f928d63acc76a8ead10da0c2c12186ab051e220c43c8cbb04d10a6e0ef95fe843309fc28f8eaa830f09fc0c38eab04fe3cd407b865f006e51ac43a8873109a254409082191e92053417c8f3684331c7414d4187830e08642148f8b1e9602e41e487ac830f086432f803707ce02e40ff818701ee1ec4122866d1e42083c436887510e6227442688d312a2048c1fd817103b6109c430871d0e921d1c43482d70baa2014355958890c340acb7c47b18432061c3379053043202e41e48f710f5b0c0c120828f04ba320a338c2d505ae0c2c1b181852bf625fa337c65f006e02e40ff89590a8f1c7407b887510e621344a8838f82420a6e2c38746830f197c01b83e7070602e40ff83c507720f2472e8ed90e3a51ac76a8ead10ea21cc43b86ab051e234c4a8886719c60ec41fd87490ce219bc1b18365183611ac3d7886b030d086610c838f053510c61c6901c871f197c01b8ce08433086432f80371f023b0407b901128d621d442688d302460fec0b884611ffe0e3607496f88433086414dcf8d01720f1c1e48f6d051e336417c826786163eaa10cc65f006e0864758826510da21d447c88d307f611ac76681a30f8e17d42c5859b1d9205ce07e817284cb197c01b946a8433197c01b81d50fe2072c3fd82f928d621b443a88f9109a234c1fd846b0432068c3e385f50bee10a420d858b0b3651042ad82651f163dfc33c854684cb03dc0908173043705347d0421981720f1c1e48f871f4a0c2c66c828f1ecd05ce39184e480eb040c03a8fb102e60bfa0bac0b9041e09047a74173878e0f0c214835d00f309747dd40759136040c03c8e7d1cea399c01b865f28d6) (ReplayFast.packedGroup 6 0x2ffabbcc5870afa38babb2c5832ec95ae60b296b906f9355e1a5833d1aad5dde0a084fcaeeb2f0c2c38db8aee70d5c12f577185b234940e68336a927205ca4988caaedf177c2d7576d86b65a42bb5cbff0b023012bb4c581178d5d9e01b83faaecb161c72957638992552abb0c10b03b15d7e2119392a837506c85890a508aa429abaec28d2eb70b2444a886f04195d66339840aaeaf11544b95755851e4912ba9c14706695d461ad83e2ae9f00dc107477f8efe21b2a17d42f01ad33863398ce0ae9b1984183574b838e5102ba4d3e121ce115c9da574783be5d161c5897eae872424460570b805e5c2c41c820eae830554b119646a8bb517421c573f893a5102131c7f50fda098ab9ec8a72a0d5cee29496e8ae73105406582a6ae6f5c6c02d86e9289d5cd61b78302ae670594a12572984a6091c8cc5421a8424d6c3799358994b015c11d4c8d96ee329419e8c8cae4f15bc2bd8be2ae4b00f4031571da3ca41f422b91f4ae1301342af4cc596ee33442b98cc4a4135c246028e2f0af2394a8f0d1e123ea47942299208ae37016c11c56e380ae5b8ab8ac585158d5a9606396a4ad7720440f296baae135c245ff857717d15c262c2857f1c515a262c19688adff1bcc9d248a1809e013419b42239142088ab73c28f191d5b8e193823aada75b8c37a96d2adc7482c37b91feadaf106c8f456d38de647f2b1cc0112c715aeeb4a96bb07a547b620d91ecad7f1e0490656b9820e0762b52c07f054d5a460fa94a6ad1b120c38951f1907a19c28f0d1f123c211648ee51f188aa11ac8f8568782da16c2b41c05119795a060b0837cacbb030c153564b924a252437c563fac7e477422e9072ac7f11bc22a9076ac7300640315637a7724f9422b90eaac5707bc0d2562980a21052b0fc00b0139001e1028006a057130c81556078cb25c9265dc02f19750ee601783b899b3113c66c55ffad6e587aaf0c6e32d4957563fa965c9e6f00d479b4c29805e30a272dc4551cb5191e0f086468d4312f43505593902a564a2b0d5110ac13fae2dc8feaaba700bc10755d18066083a718c0311c6102d632b80b49e570f0479555cd817a5782ae4c3a12b9156a60ac95a8ab7707a4ae8540b8286502a6c0c3891b0153b61d194ecab6f077cae9547183e6581a4c4c1e12b99261640d898887cf0f9c4c241af878606ba4acc1fd12b10d0e1a1876328e1232e40b88caab5f14d4b5f54c5818a5312accc1c5039e03ba91cc66b0cda48e275bc5151d6d55d603895558d5609a273bc59b0895018601b850107f6018446a823f1ced3c8632880371e4155163b99636aa4f19d433b880081f7090c07d43e183e20f82a83c7630639399e1378e66a9e701fc03d82aaa97f1834b1c847ea8fb008400980eb033602a2a31c1630b59515e0f98614a8ab016420947358036050439a544f8cfa1052a22c05503b1507ea0f84c1097e12cc58c541fa83e2d1425a8b16a83f130c25b8deea81708b419a539581ee3e12828c66d044527569c993950f664e3a304c609018a07624e9c9d313aa192281dc1df03d207945575037922a23f2817c1ed03ca30022b0c561180215842b38e3ca05702cc812c8c72033211406e500f8dc21922801c7f528753ffe0fc964a9ff71fb43fa87c89feb1814b14470382a2073c3814feb82aa3f327ecc1e103053f360f081849f77077caea4fb5867e0cf46004eb780663ada7d5c71d05a93e8639584fe9f2b013c03147ef88461fba7c2c033289e083a7c0c6650a6e101279ad44d1e691fbe76c842b1fd61a243f74f7f807201fca3e4f77841e21d4426814b81f2052a7bac5150e8d3cde2898e309e6b00cc0904f2184a2083a78fc25729f525c6100828f12e139ee3a38e7b0d253c6e2838e208e831df43a04ef98b6a394277ac02f121d3bb646b84308fdf1ff43f786030c123bb22c8d62b08f9163e2c8858f29b13b7602780668b1b16340b94ec58b0a5a3275bc71b1d8a515274cce991dba3f6274cceb70c06182477a90251df23a6407484d09df33be4807845d20a13be630286091dce111277aceb71dea3a6423490509deb3adc3028609296a403c22790509ddb1c2c2674ee78c5a5b1a416c93510593ade7768eb70c06181c7734eed8c06181ca0f4ee78ae65bfa417c82f11a13b7676c841b1fe938c622b83fa9a27393c15c8d129a13369c71882b91a113b6630386091ce13ade30186091db2409475b84ce9db31ff43f78603093a1c2476c8edd17a6128c5ff4edd894212b45ea4ed98c0618245ee8bcb09722f7a766d5b70f793b2601b96b907f53b16a9387489d7b0ccc19a82dd1d7308bc3244ce399c63ae45fb85cd17f93ae62dc85c118053ac6758860c9d6f1ff43f7870a9d673aac1eb4eb1aa8a1c02755d55511893a2e14782229cf7254449b4e7790ee083a738c051082539ae2ea84bd012e0774403838b058656bcaff4e678f4a05b41bf4e6187160e245d44e5d90161e3cadd4e5b8d52195ca224dafa0ba446c22b91168e431c843c882d69af7081412f4d4f80b655d2692c39f29e5338e5af968116c129663278a588f57213448087aa99c301241114cd980e61aa478f4cbd8cf2105241dc84b107532eea27946e985305dca27946a983718d411c4b7d8d6e112a501c87728dd24761db828a90c35b4c36047b18d52117421886711e361b0a3d7c28d0f5b))) (q (ReplayFast.packedGroup 6 0x39c0708d5e97bb288419f89be8faf1fb419c96910dba1b2c4ef8c0116ca278c5c88be1178e2f5cc159797017a0f3c2e594bf08121f5c5f947358fda5db439a4bb181d20a1239ac21918ea5f54c0d89d916c2276c39a870d0dba2f743008bc303be1b2c0748ba10ec62f0c408828b300a0e0c1cd8c032f9a5f4c5d8473580ba1b7402f87f90e0a1a5ca878bf10e6a5674bf6581b843231d42c097d4b00b0ecc14557d58dba1fd43f68c0116ca2e445f0976d17ae172c25381e113c62f1c40b860d123e24ac47788c92b9a0f4c5fd83832a0605b4bea4c758fda5db463a47d78fae027cbf64c758b0e31d2bf1c383051531d663a8218af43295c19e8a2a98eb6014c0d980b00be31d4076870d0d2e35febf68bf098eb606c02e86dd303a1c3424e98430fea1b2c1d9839b050a31d4c14984d2a2a5c0c0ed8021026a0524acd8d7f0b065e846dc8d171c2a37c42fe842f07765f8ac21d81b0515607638297d105160a141cd9514b037017436e944f00be027cc028bf10fae160c55047d7a85a1f5ac02c58315455f8e05e8590afab0df41bf820904ea0b7ca1257618e9e0b741804f2b8ffe1ff4083976084331fb4bb6984304322ece1d8828a8433610cc0a968b04320ce4bf1408d84ea023210ccf2b30866054b4581f7050a0a2c1c183b30736545409a82190b0e2f145b18b8f17662f7cc0d97d52f990866c0e98051cb2361c70b8dbd1a36076c0a9897f077a180405e8218b02f605c9b555158ffe1ff4c14984d2a29605e857846f2675601e2ee954cae6705a4b9957e3850a1ac4c03568b83ee031426480ee9e5760540fb98430ffe1ff43f6828505160984358838307660e6cc14984d017e076407781350992601c19c954d1e566074c0b968b17762d545e497e32b1617745e0568bb0365f3415c88bf17262dfcb458b4e9e57161cc0281db30a633cc6e08d631b3a570c0a98f2ab0a70ae4c288ce71a3e5a2c45f5851902a0f4aa6ec27506de5372c27c33304ae0cdac26c087305161160a38bf0b00f601c375867f04bd610e3f6976d30893be677c9842b0972a842c189deb09308240859424b08f156c5f8584581d21fb4aa598149abf0a0c6af820728495f3640883d2ad730fc4be64d5f8ffe1fd43fe82832d7260a261ecc3d1abe0e246dd4c2f870e30bac21d6411cad3be6b208df92c823be2c20c10502650c6609b83189a070ae4681583fa7021bcc9bf583d85723402c1dc45722c160e615c8d18b06360c42d858378d7a5392be6c3f32f9a60d60628494b06730dc35e8c42b06316bc27785f6addb2e8c19f8bc49aaf355cb76405780ae53e2b51c7f505065a8cc14582f8bba158ac15c1ed305560b66db96bb1aa560ae0f081e716a9502ea0596a8ae4f15745f845638ac615c42c3857d1c41158eb938beb0ac62fcac14c6b104f96056bff85830b026072bffd7ff0b0e6052639cc731879609eaa28bf0b04b1984be15823aa9a133ac10c67d08216076c0e8c04b03f369415c8d06b00b6014620581d978e0ae45c85817b02e2ee2c0dc1df03ca2d8c15c8b4eb0332f54c0bc2b9170560565ff8bc305722e32bcfd79f17a5604ebca8b8cacff5a7c5f8d67f17e160461d9874f2a115a7ebda969eb01f291424f8a4285cb082432482e52b3960365e181db1879602e1038284b0136024c058aa2b0131604c04580b8ad22a42c04c56f1511601661082b918f131cec028c72b00f1ffc3fa87fd0fda549cbe1862d0dd5601615c8c1c9aff05540a98d7eb00717542e08de6af9b18e4be654f98ffe1fd43fe87ed29f160063578448afff394c6dc82b91a2d5ff603e807b03b15fee02a8414a9f353e411e57f98ad62f8aa45c2cd29155fde16c8d25039a0ccabfac6af29515fce2c18db898eb160c63a4f2b9e5622dabf8c5830afa38aabf7ca511486128452257ed8db61b74b1487f92a1e1cd42ae80c1038e03babf5c02102655fa60e78380afa3071cbe857e7a84e5ad2bf2c35b07b95f8e2bd8bbc9b2317046c857e1809a0522befc6012d795f761a2834b1a695f6e0c08bc6ad030e741709680944327141a28a20933326641a2898cac9b081c10282092c995ece3fc940b28c2051ca2797b30abd5f6600e84148e7313c439c57d7874e5342484c6012b521e4c48457d5918e054c79557d3ad7a22fab9ed73d10695f460e980eeaf9f22dc1b557cd8c7e1baabe5c161073a5f2616c837caf8f08141048330af8b5af43c8838912de1efa484c90912615f0e33a8698a01f1b9480757c1873a0df2bdfc1611a495ef6afe83d2af7700fc09957b985ba0cc2bdbc4eb028b156c2ab814508295ed61fa83f10aad5ece10483f50e6e1922b0cc3592c32089c4af57b186b6529abd7c35b07520f72bd6c2dd06655eae01c8066af53081c102965caf4f13ac2ab57a5870e1e44bd1c73f0f7d5dde2ae97770aad333e667858519a95e862c38e48af3f161c6f8579dab525e6e47895ccaf3316c40e6855eab0f1e3c0aa87bf2b0e060abcbc4b3094e2f2abcac5871a2d0da63c88368af27161465957918b0a3402bc7cb8d0b022e42bc6d3592682107499b5789af1247f41209242af1722544375789849e09248cb44758b9e0fe423a578789a21c32bc2c2d928c15e0e5b48587190d5e060a38336aeff4fdc127920092d7089c12f48ab877e1da4455896aaefb07142d6577b8b02) (q (ReplayFast.packedGroup 6 0x3212131c7f50fda1f2c131874f2a1d5a261c29688b0bb617425984bf14d1617653284b51539616e1ae82eb2f01606e370949d30692dd65ba8ccd8b02160c5bc4b7596ea161c6664b9b867e2e6abf6d7ed2772141c9d557ed8a0a14749ff57e78e6e5fb241cc83904155a1e32b94b69abf1fd43f68d5f0db21b7436f96490766601404f80a505061f2c3e794a9040e09f43ab981b0be20fd4b434d5f8fea1fb41d987cb0eae357cbd498632fcd6036c0692af08364a8ac06c42308524a6ab5cc44f08c24a726afc3b3300a357c07496b89b133624c2d92a308324aba6c4d29f255610749624d859b0a3622ab2d85d096a12fc6c94eab902a3aacab24c5798ae12d42548c4498af313c24f8c56ad13054c14d4d2b868a34aaa6ed0b108a24d4a7dac4a32b9930aebc6842708424cca5a8cb5118553626c15980c96a30d2c5a84ba3867e0d2c5d14d558d1a1c025d0c757146d299e7da8d5506962e82510ca211b1129560aa85b91fb128deb4494dd14a9289e5138a7313e6299c51b8a970ec616fc4845865902a0f5a5eec33f06962e62510cbdd06962882c31c7f92f6a158ac30c8150dfd617eb44979eb0b71084213929a9aa7354c19e8bfe94ab616c60049c394aa16144e150cfa19e161c2c08bc2b0bb36542598db6b0b715ec5f357f9aeca2ffa2b6ce210ada2faabd6d54f2ac554463ed836c9d8b3b14a8897f917cd3af61ab97c71d793ae61ab97c7028e5d4cbd68eb8b0b309c404f82849b0b60ac0f281df16c130ce6c28387071630ca6c2cd85070a31dac2bc26f02c20e841bf54ab8b7a52aac2ac26f07460a0ac29c08f0501613624e954a985730ac19e8b64b08b07940ef8b64b06309bc1cd8282afe7133cac057e787665e863fa87ed2f331f2c793874f0dc552164c494852b855d66b2885f29aab3ed46aa4d27976a0cf4693539982ce60c2867d7f3178d3626bd089e2986b36241c3838b1869362663e83851b113a9e5f5833d1a99356675383069a3b302419e8d588ffb0edc2f346af8d5e120c22246b18ffe1ff4358827d309a020c0ec4cf59a3a0b0c67a4d0d83d634324c3d0cf2732261c238846d273955be2f09548a957202c1c395a92ade5ad2686c0970b9652aa5c2c207050108666868219170a0a2c1cd86d9050a58e413e422580920892b88d70305095a8e1cd828aaacf174cab355798d7a5ad2a98d7e72b8553d60e3861699af17a43e64ae599ae2b925c2c2192a622e140f994f4aa2b1784abc54f58142029cbac94f4970b1fb4a9883e1170a0864a8a8bc32f322b12a8ac219170a1fb4a9883e10b0e2d1ea8a8b46ac1b00e40544d919b223662a98c2192df153d61d887ff0ffa0a0c103982902c25a8cb06540dae2250346d154bf83ca076c5684d1d99ea0adc68e540d856e3412686cd0d0fda5f52575caeb160933de9ac877d26b92bae59782b915d52e261cd837e970b1fb4bea95310dba53d45c284bb095e33dc15b8d8a970b53d4a9886dd281a1fd43f69845014e02842c2856b0aee2e141db87cf0bde2e1c15b8bbc970b07ac36587f9170a0adc05889c317922ee45dd8bbf0b9252fa5c2c1eb0d961fe44dd8b9317062e145c485c9016652feb4f8407297d6116a06858529ea54c410c81eb0dba203c0478023007261140548843004a2494c0d96770c1961160f580d70b0a02cc0588b84b087097c0278af6a9eb5034305821929e92bd657a8b0caa631fb4bea9530af2f250c3dd4cd799ae0b0cbcb5531843250342c2971880af1ffc3fe80572a6208f2c0ec2b71a01503610c87ed2faa160ca06542fa85e1832c0dc7f530223c9ca875521aa42035aa7ac58529e95fc615c8aceafdb043c27e47c98bbe1f2266bccd71a695f561d297e49aff35fc1414ea787363a9abe9c2bb182d33d66df82bb19e95d6600f8af69e4f0ecc1314b0b87620c0257cc0492eb12bde01c806295cb2bdc5728af895f72bec793834b068a2bda57dcb0b15920cf457d4cd78576335a5d7c78f0f222ebaa5fc809297d5ece00b8025015150fe3ff87f50ffa1fb43fc83b305061f2c103874f201e1ac4a1f5797856e336a572c2b915c95c5667f82b71b292bd657a82b91695343610c8ced9692161cb8c4b0799da2c1c5764b459a1a2d12676cced05760adc6d554f5ae2a2b22686d4f505865eca676cced058634325a2d79716892c1e58382b9166d5e6615b8b8cae2b1604562540da81a2b22a8acd17056e36e2a06cbc7056e2e426decb491b7a50342c094f59b6e0adc68a540d85860aec2c08cee9b7b36f4b8a8b449b7b1604bcb4b49969250346de82b71a355036a0694f4969354545a45719af325c6455c82b915655ece15d8ceeaf332f1456382b7171d5e5e57882b916115456a068b0aa9bb161cbf84d7f80fe02a263ac1050a7d008e00a802301511d0e0078742843308645d4c0a517651cd61d881270349086610c96490e691f5e3fa87f92f311cd610c87350dba1b6436d87d717521a5c38647d78dba1b6436d87d717530d5cbd98bf08faf03a4c0580ed00be1fe43188d5f17620d5ca6e98452a291cd610c873506720174a7c87ed2d22097c34b870518ea1b74a27805f0fae2f746af838307660e6c5ca8b5102a62ea45e1833f17412ea636e880f30565e5cb3b860d124221640c2808f301635fa5a8cb55067e2d425cacba9067e2e526afc28b013e) (ReplayFast.packedGroup 6 0x18cc31885fd0bf217fcb4180510076642473f990d005203c427388fd11ca640c7e3848d320e50f2c86c0512d0617ec064808128761fb457b954b2f3d642e0408028b2131c6c2fe85ff28de21b447c8cd98a0e137a361c4251fba3bac73186330c62192c31585f9313e01443618ebb00760414014806d2ffa39fc017946f19b221d44388fc7107a24ec045809b1e76130ca3457fdaffa641e0738af68d8710947758959084a3f7429085fd0bf621d43618919320a3f4aab6c07f00511b0e2128eeb00663f74290862d0c9621b4439887111ae254449d99031f8e3c8c73f956d0f6a3ecc36196cd0b0e1e041dc8f9901ee0bac7bd46c3884a3f7432586270d861bd47a9556d8e92189cab654f78bfa17fc288871b29ee25cac82c7b30bad53dea7b84de80f701ec040943ab20718042fe86a9086510d60398434b20364042128fe0b20310ac3bd9054b1ff140420058fd82f21762270c5fd0bfe03e427058fb886a63e646b8912b1ef041401458f58e460b52c79c81d07b9142e28596e882af197c0ab58f190261832a49c1ed29255cf607a80f301ee5cf2c77c75d0ff20c7c10a82ac96fb022c5be58ed8996030c03598eb80b663aaa08d411047963ae3428414b1d31dbc2ae56b18c6a18b434e561d8f260564ad4961d06d958860a995c32c425ac2b66c65d2d99590e0a996432b85639e8c1916108a645bac71c71331c61122397c7330e5e2002c72c76b10021ccc2af58e3818e0aaa163cef5049e21c444b82c6b1c332f433c97fb00b601aac6fc67b0475637639487271001636e12c9512b1b30af40f484ab01b9635e093812d2a4929561c58a54a8ff207c266947ea91b07a4a4658d587065342c69c1e90166205436884b1108d63462f48612a89719c4a258430a91b523406e58cf85866192c66c4c70dba207c38858cb818a53a2c64c1a7011e011ac4fc55100b2105aa06c62b0c5e0514bbb84fd00361052909d2d30a2e4a9a575d40d15d54636909989f04a2092c8c658c78d022002c62d5270d31630eb5b80292a4a013c156522b8482093491558c1840a0aba7d0c5491f42150202ac055082562fe0f483d4a05707a440a902b07a92236369829f111a35564068d54b17b523406d544d8ff20cd208dc033041e513408d58bb8c6e1a62becc63b2fb162e631b97fab16f0c1c17f872d05d10196032804b00a21262c5ac4b12b29484e9449213234162ce0288064b1634b2c9518513224562be3598444b15b17bc3e858ab8fea1fa438558a98fea1fa43f7870ab14f3fc414158a5a82e4a4274cc3b30fa11fbe34a86970f2d04963f78e98823f0494002811e9db73b6c10558698d525b7a758c81303c23ac260ac42f0da2201c35e85bd0f1e1be44a688bd11ea16640dc847c9817302c60a82b9181d56b607c80f725dd05f60bc817d222933be1d294d0987b0fc4ad64c33986630f2642ccef19094aee951909508ae4aeabc6d33708524d62615d78d18564cec20c9346990f321c15c8ca69d6f197475b4f9d8caa3e72350c2bb0d41482e32f920ab023067cc3454bf83c652fabb7c7992edd5ebe3ca9810aea72074bd755a58dae5692b8dc6592ba55a063cf96809abf1dccba94ba18d0a5c6a030c13100c1163e2fe858e96d70e845b545918c0216423d5c0f90f551a4626186908ceb0eccc438d5f0cea1fb4aa598912cda1fe45d0806700a259fa5d0c3b300762e8418358a3a51249f420e927eae130144b8458a18eaa1a72c4fd217048646b2b9bc67f2e6d6276243944ea4270914909589b88d2113c8535893857e0ae464055ad8cfa1922a91d8931be9434ead6946ea19b4334869846108d2113c85b4347aa46626c1a38d96b1370d241a68bb8b1336264c4d846108d24292c4dd0a908de4cdac4cd35b267a118c8585897889e4cd2c4ac1f70c31624e6f7858517a950fe3c0878525ad0d1e1a38bd68ceb357ca1f83b30cea621c386588f81d21c32bd0c0130036019a2b6c56d1c555dc64ec8573150d50fe3fa87ed07661f2c1778f272cce357c3fc966d06ba2284033943f002e028cbb897a130520a22c35d86b0a3a147c893588781d20a2a869d0d308a2118c9ce50d3a17e1134869581faab628da717d81f1c5d5e26bc4938d08464e8abc4c42908364f0aa0ad789310d384ec13835c894f623ca0a8e13094e372ac48c015003a019aa8ec051289d460620d8429084a4f0a1a0c3412a3a147c2829180b11f50547098dee999712d46654cff856233fac46c20d2d921d2a709d4150966127c7095871809e61c2c45c1cd0b59233e48a88ceb113119c236929e9a0b0ac415f8d04b10f46a49628245242962161d495f0aa130ecca845883870a35aabd0c3b32f4162061378b8899df33bc15882bf1a2932166428ca2b0ff2ddc5b782b916d1553eaa79864b0fb0b641bd564b9026592c306587b8a9228dac30d5632a9f553cc3058798a12146c9fd517d8a421464283917c9907320c64f82b9197d48161a0951d0a0a4812a91cb7119660d2c64d543f8cfe0ecc14182a52a4650fac3bc65328095e86bd497a0a417195c328920ab0eb194c32c865f276961ce226923eb0e319fc11c586fa3fe11548f75495a92a197432f92a6b0db1c743a4586ba54e148488b5869807e14bcc2058678e361d2233ac6751e4e1a72c31c3b317425422677cdb7056a33ba642cccb0572))))) (q (q (q (ReplayFast.packedGroup 6 0x1774abd954b0c360e3cc8085ff17c60ffca7e889f28761b745838d9f1bf760f4c938fc69b3f06ec0db85ff1b1e31245e7838b2b6e57ecab34be39c9e127422086130bbe552c2ff8b3b096e379256ace4f08820e3cc8086010bfe12746fd8ad50e7e2f8c30994410bbe0724704884f28752f8ec808ad50e7e37ec7278441071e18042ff881f103638246f28e43092e213e42794fc95ab393c22085ff093a2f8c2ee84eb0c26515c30a881f03ee2b5458984c31bc12b5625b85ff16762cdc56a86bd0baa411a5f1c4411c9e12742ff8dd117c6207c25a8e1e97c717fc30d8d9f037606dc3ec86132a9655ec2d985df1652316c711809717c60e2c1a597bc9bf7393c22099010bfe12743f686132a96177c2ee992b1bf61b74c968e438e7e648425e8e42b2871404c9159418fda124a427c501080a010c28c884f0b3614842838ecab27f059c014593b8a32213aa7ec51d0a32141c7e9859b1f9d393e1c78e4f2d8e64a2727ce4f071e19e4a7e4e4f9c9e58a2c9cd00f0926126421e81d331d21922c94c41f084a3f0a727cbf11c9e1104c68c4e9146d57e636e97c2ab7319e47884e4f9c9e2fc2801c1cd03a6400c2d84e4f888212747078e4f0ff21fd424595f90ab553f6b638a629c9f12747078e4f0882074ca1d843f0282103c1f894fd00520e3cb6385fb2f3e1094c9f54fd8bf6525e4ec85871541393e24e8e0f081a0fc4220838f0ab61fcc3b58e27287610f432480152862298c24e8e0f071e156c220843d07e217ecc898aa10bf6161c4ec4e27839e12342d84e0f8ab2155c0e987f9093111062208b438bfa17ec72485fd0bf6161c5fb4441888226ae2ff85fd1356207c71b84b51bb926ae2fe85ff093a552c4d54b23ab720f4a220cb43093a11042ad81c72882207c3f681d3071e5b1c5914b43893a1facaa587f90bfa2d0a706d5fb07a5382e5e884b7158537f66f584b716812d0e3878b3e93572ccc25b8ddc89d7206cc6844419686110427585fd093a26ac3f6881f167e07dc30a852b16470e3c30085fd093a298c34c86790932371c25a8e0c94c710ac70549ab888213ac24e83f5071e17f42fc85ff2a96510459f81cb16461b74397943b093226ac25b8ddd14c637f24d5c5f90e5e0fd42fe85ff13562ccc6fec54f081a525c4004b43888213acc8085fd093a37f45a1957b1c1e17d43094e0f8bfa1274c80844109d637f459f8b432882072c1c78b231c1e2cac25b8dd2964718042fe8dc7096e2c8a707c3f50bfa17e436e872f093213dca7e854f081a298cc944b3f9c1e2cfc25a8b149c1f12dc2618de89bfb17e4aa581f70fda1fc440d8615021a37f42fa84f909fa125c24c863d0aa250740ec4e0b884a3f5a5a1c81f10362d0c71384c31c1513ae24e81c92882207c2754e0b9c9a1cfc7274dfd8c0217f47078dfc96872cac5a0873f168513ae27586010bfa12d42618dc7018a2c52275c6010bfa38346f480c5096e2cfa220c6010bfa17ec7058b3d327617f42fd85ff1c6a64e43008e0b081a103c54a83f5071e640424e943b1bce13ac324844129fa38942768029084a5b1cc9fcfdd08d200e473f54fd8a020fe4a7e83ff0a423aea275c5fd0bf639242fe85fb0bfe38d4275857b1c4964f628e8fd6b27717f42fd85ff1c6a2a543008e0b07ea0e3c80784eb1c4a15f45fb59398bf617f43008e0b093a64ecc9c8498b27717ec2fe86011c162cf60628b3d096e379ac9cc6dd323564de0e785b0ac37124c24a87f52c3558962d485ab0fea5892c9ac38f07fd56860b695a0b26726b425b8a64b2632cd425b8ddeb25f12d46ef4dfb8c0217fc6fd592d965212f470f592b9bc6379439f8dd09c1f18042fe8e0eb2531e5c4005927889e3f72c1ec45f0a22118c226852920123a1c761981120093da63eb84929c4f2cac2618e268f3b1e743d086489e8b60f46fa450d8cba14343db98669e533d14794828f1ed164960628498b247010c2024dfb9bf6381c39f8e089c0b18042ff85fb1bbe381425a84b71c76531459a592196761cfc59c591f896e2ca2c8ec5f90cf21a047328800b237379c25a8e46b23321dcb8d59178112112ac8ac7f90916157abf5c0112fd5644e33b876b0c9138466e7873f1b99383e707873f1c2154de020808101513dbe29085072a6e3b2a78ac5191fa524062018542909f148476746c39e2a3e72356c90112b501de30085fd00ee1ab421d438fb2021b0c331838f0856413a2ebcef51edd0e3e331864b0c5610ac781841f1fe63c442fe85fb093a582c1c790350a5613a482084650f66379c6f6881b0c250e3e280871b0bae3e74820890311f214e442789531da600cc07c838eb1f3640cc7c90368baf11942eb5911803604cac87c5e128ad1b0e3619900886b18042fe8434b21b14a408f59098a5e53f2c82c52f024540de2fe85fb32093e762fe85ff0e36137a361c4250d8610ac7eb4cd981ce1822361c6330c6218b431584251cc63f74361846908ca113c73f8fd31f8e020479194a9293a3f3c66c88f912a63e7420f8fc3007212340288f11015200a4a1680e71fe93e760cf81a31d763e747d94cd98e3617f42ff8cd88d871094361841f1f85175e2fe85ff0e3614342eb903709bd641e11f820c8baf17f42fd87b30a1a175a361c4251dd61b0c7e799071d7614541c984e0b20f10943618fcf093a1c6c7ee8eeb1cc6) (ReplayFast.packedGroup 6 0x389ca1d4441934240e4a1a85091dad0ffe0dd838f0c5e18dcb628d9f146d06ee1c7849d134a06ec1ff872b0e4e11045a190030ab511061c783ff0e5606ec2fc849d1c02122c70743ff963e12740dd83ff091e26942fc85fb292e1102247c3f507e60fc47b44441a01e2f8cc9c879d0c9210f4a1d81d71b6e20021ffc441037626941ff838f0bfa17e42fd849d152e389454a852d0a6e383c2068a63163e403c324848f0fe61feca2398c4891f156c0e981d528761acc4004441934a17f42fd849d088206ec4d283ff071e17ec24e848f2c4a586c1fa872b09d2153c2068a7d0ea61c24a1d4753871e1b8461e8e07134d123e0dd89a507fe0e3c2fc85fb0ea6073c0eb848f091a637438487f30b5a13a453e8e231ba91d4e21e81bb134a0e3c2fd849d167e1d4c394879914be081c1028a6530ba64cc5529559142653a44f885d51e51297e1f9838f15aa19223a9c5f9071e06ec52f849d167e10f41f989a507fe17ec54386490cca1d4c7088dd4950f26941ff85fb002a18cc53e94310ea5297e39585ad039a0744c8a98dc8ea706ec1c785f909d216b40e681d1322a63744d381bb093a2cfc21e83f3134a17ec3a6d4970c9106ee4d283ff071e17f42fc85ff0bf6127471a8a89150e38740dd8a5f1c7e1d343cc8753201e589c21e864916821264340991d1002109c7378e62968317ec2ff89a515122a1c1ff8e1d071e297c71f87530e9a17f471a849d03761e648079627091a3812595c5fb0bfe64ba52fc1bb07fe26942fd85ff1c3a17f471a8a5f18ca058c0978b2b076206a2595c5fb0bfe07bcc984a5f871e06ec1ff89a50bf617fc2fe8e3514be0d242ff85fb16563ee21a4c2f305fa0be42ff85fb1c7a0e946d48349165717546ef43499d9e3e9c77f8f8906960d2447fd6b3006603dc47f41bb87fe26942fd85ff1c3a17f471a838f0bc6179471f8c650376297e1c1838b071236a46bb816d0f4a0df417783dc83770e3c4d283ff0bf617fc70e85fd1c6a178c2f28c651bbe38fc29b85b30e761f7c0dd81b70fb21efc4bc885d030a118c2348fdc94bb12d471d49a5ab46269452e85dd135529764d283ff0bfe127452e954b165129762ff83ff134a3744069991e934b1274a2081c9167e072c4d295a307fe0e3c2fc84b709862cac5a096c514be29746eb8a630dba19846fd4b41ab46269459584b707fe17f46e94b2b81a617f42ee8e0b0b0e37f24d2d5a30bfa12744d285dd2a962d042c38ac2934b0ffc1c785fd0bf21274a20954b038e07240e58b2b15aa2692afcc1cb288153f61aa83de9edf15fc5e74f1b8bfe312259ec16d0f4a0df21ffc3ff0a020e3cb628491b25256e453143ff89220ffc78d85fd0bf62cf278dc3ff03925cfa248c3ff03921274a2083ff03ae17e41c7849131ba03142fd849d0e1236dc24983f332662c7cc9c4e4f87ae252e4a587869c470fcc1c7849d1c4664e26dbc7f30a9e389a384c0c503ae074c2fc849d100236dc1f8840d071e17ec24e99330f3a1984384941e9b6f157c2d2849289230ffc0e987f9092215726a9cd531b6d388e3328e109c3f18cc322875a9c2338447e98461208d384622f84651fb9381e3328405002a19226f5c6610eb52cfe372840d0931213e25a8dea87ff0ffc2fe849d109e552ca238b3e909f17f42fd849d0883379c25a94471c8d0ffe280849d109e50ec58f83ff08822682700d8dd0e563842220c84f093a2c7c220838f08c23802220c49d0932103c206943b087a0fcc1c785f90bf6381c22086491bf6384639381d50ab511062fd801508822994b2480629c0f0fcc395859b0c92184c5324e01a876126428083ff081a0fcc2fc8e6331ba37eca80820503f6082479d8f191dd63dec35586591c023f3c2a785a5100138062fc8e6331ba14042fe85ff07da1c8c07e84e7120624d443b86290cda1d6c7eb9907314126867ee85050a2e40e42cd9046909f2c7c1c7849d13421cac3fc97b50dc21b944278648963f0e3c56ac665134f198453149a18ff2383c2ad848b2005213e3fc8501093a005442784051342552cabd94410046071c2ae848b2199268636e985c909f1b742fd8441893a2994534954b098626821c7c49d32020e3c21584411c9e380430994410bba072458f89a7109e0ffca1d95f93279269e58f8e4f093a3804a2081cb0392071c22086130bba552c56a838f0bf2269425b8a5f14ba381a4d2c9a7134a381e5f18dfb0ff2403c278855a9bf71e74400943b0ed610f43244b1f9c9e110424e8e010c261774aa586011bf62c7c25b8dc29bf764042208e4f093a38047038e4f093a380422086130bba0e3c1ff8dfa9c0f184c2ef86011c2137eec80838f0882393c24e8e010c2637ec2cd8f6f29f9380624e84411c9e2b543f58e1f1c0e207c21599010c02388c700993d1c875a0cc944e019c0212d46e14e23893a11047278ad50fd664d470fc5dd2ca238260e386149c0f2b547278441071e381c20183ff0bba13a42a14e07893a0e3c2208ad50fd65ed45f18e4f1b3f207c5834be38c6e18ec2069938960f1a645314ad59c9e1104c8086010bfe127456a8b070fda207c40d8e071c8a39046f184bd0d7a2ce40fb84970c2a166c2ee8f1b20712c1e24e8e4f0c0217fcaa58b07164212dc6e24b079c9e110424e86130bba552c2ff8b07323e3742583ce4f093a51040e484410c26)) (q (ReplayFast.packedGroup 6 0xadc6028b9116d634c45da95a917f6179451b4d31abaa615a5b5c6df13c6277c6988bb52b1e0e840e49419014e2daa698c38707624df2686c71b01f25b921e6cc090baa2d921dacbd709722f1c0f683b531e224844a188590c16277c3768a2106760f3415c8b9119fe34345a88d51099e566469887f50cea62046048ad5176934c606195911a620aaa6a8c6e92a7e5644698c261176a5214c028c089a1b07bcbf986e900ba017c0af87352bfd33fe5e3808f014a2d4466dcfbb1fd62ed45fd8cc98736399a1dac60b178e16cc2e185c90b963cc47538c0916a2058c09783b503de06a261ecd571809037e01d98f681b303640da80de97c7146c28c9126973f07341be429b901605542e0829a968302ccc5a45b58b6a10bc2ccc60d2c06166259fc3a529a228da595c82107b92c7e25d8d0c960f0eb4c794ad5900e55e2552c8212d210f6e1aa83da94cb299487590c108c2437251fca43147e00a24e6c9cd139200a254ac46708ca42fa543c0fd31e929f6329820c94cb2994231846f27f129969dc8469274d298e531846308de4fd2531d3b508d24e8a52fca5f193633a415a8d9494bf624c67f8cb094bb18ec319869892c311844b046518cae194432d94048acf2df41434565943215946f1856717ad15962b28f6e94332f346e885731bb127c63158416935718d4b4e49a7840e63024d2d5451742357a4b1c2db065d1b1e331953c842f1b1c4d281031ef23d4410b89631e723f6c05c83c50ffe1fc41e383c91faa1c2c3798ce519b60d841858fb11f2e0bdc02346c78d8e26ac12e89a693573f6c7748659042e0a0c4d2804702063de479c86ab1ea2258c05c8f970616083443682fd110622747ef826900163eaa4d3c2170506269402381031ef23d444b180b9078e0f2463f830b05ee3e5a4d2c2172a710b162409682842f3ba47a882c51cfa1b1c10b83c9078a5c0c7e28fdb08ba1aa405c971b12d221b4379887911ae3f5467084311f8211dcb4146c79ea202e41208ee8842f0f241e297031f8a3f6c1628e7d08ba3d4405c83c707861b1c15882171a511b1e1e483c52e063f147ed82c51cfa11743548f510d8e0aec77489698cb25c8cb8d46c7858a39f41e483c52e063f147ed8ee92e3600bc8f88874858b3f6c1e483c52e063f14354808f04fe3ec47748047058a25a47a880b904823f6c32c820d10e224ec1e283c32c0e1b1c15c87a90f723f440cf983313430e246ad42c59ea202e4774824104fe3ec47ed8659041a21c449d83c9078a5c0c7e286a913420b1436349a1811e3f6c02383c9078a5c0c7e2896988b2113c7e88fc9033e3dfa4b1c0b9051e3ce24b0c3f721ae118c22f90e4909f07940f48ac490771aac363417d82fa41740bd90868eff311c6ed85cd1ba91d4e41d81208e9b12e4c78471181f21454272c71b09c91c2601b803521e1187602080a882cf059c08842238e12187c30e822304d11c26107849710da188c4418268892f1dfc107449190421c2a247cba1019e63aa245c16303e617840d4444187921b9c40041ab83de02940d543dfaa1e1c421c7c35b07bd0d361799460838b0e3c3328615038a0d3439585310eb50ffe29b96c4871f206c2ef8612869b16b43f4861282d705acc9f43498072642a0ddc1bb163e5b1a0ddc1bb1c86298a0dfd6230f7d06ee58f81bb0fd60d24bda849d069a06fc1ff87ed17c60e3cc2e8649087a50ec062941e871f12740dd87eb06925ed40df8be3069a0ffc3f687e9071e17ec22084e9091610f43a64349963e17fc1a685fb07fe06ec1c78ddf06922974220c8190eb50d262ff85fb069a06ec5958e3b103206ec1a685ff0bf6377c22081bf0fd20e3c1a4848f28c50d261c781bb069a17fc2fd8ddf08822cac71d8e3f104236a42808c650baa0e2c1a48fb888830e3c29b8490869b06fc0dd88231036207c1ff838f0bfe26841a684411bc2363c6f284970bba258224bc38f0e761f7c0db87d90bfe1274a2b8bcf18920d2c1c587531d9a5f32220c1bf03761fa41c7849d0882177430a81c50b5a123e2988e108883258c0dd434d934206fc0dd881b103e1fb41c785ff093a39047228de3097a1af459c81f7092e18542cd85dd088238820dfc1bb0fd60e3c2fe849d0e1206fc19c834d103e208c4b489ab109e123c5318d5f04b61a7a4b4c1bb069a258e40d83ff071e258658f875a869b06fc19c85fd0bfe17ec71a834d12c23544a3097e728a10d362fd85fd03761c240df8bf70bf617f458f8a970bfe38d43f5838f06960d341a28db1199235444108eb928a218d42988b0692c317ec2fe8709037e0cfc50c8db0837f269438481bb0bfa17ec4b181bf1c96207440c8db10ea6391a0dfc70913e225a44648961114a26940dd87e90bfa06dc0df85fb143236c44d397cc943306ec2fe85fb1042646a4b1c70913e226940dd838f0e761f7c2fe81bf0fb217ecc8d88191042392c4b18db093e30e3c39d87e30fb210ac3c349638fd225844b188a512861ef44d3c38307160e1c6368d7d14325f2c16695071aa126964d589a18376206c40f83ff0fd60e3c24e8b1f0eb6213cc948a63081a1a62427c5310a6e38242ad4753871e1cec3f181b70fb21bc437a8e4e8e131c242fe85fb1c911c260dd85fd103e213c72645f983ee1852247c48f06960cfc5cf448f97820d1469843ff871e1d441ff448b8926) (q (ReplayFast.packedGroup 6 0xa1c5e3836d15920ebc5b285cd07160f340678be1095e262449088592a0a336a1e6c5cd03560aacac78261176a58845eb43af850e2f1c1b68ac9057a2de40da902f180230240d589e302e20ebc0e482ad2b1e08a45da8791070e0ec45d9819b032a029c5eb95ff0976172407894e523ae454435f811a875f0a1c5e3836d15920af45bc81b518120ebc1b68ac9036a30040678be1095e0a1c5e3902f181213445b543afa05e300440481ab0792278c4ef82ad0556563c10a8227045209c45da8ba5070e0ec45d980a717ae52c4aff84bb0b922fcc093860d292604f43b489230672229cb4b82fe86db06d46008bd709660ebc5b28c09036a30044758287178e0f3481788090c1a247c45881ef0356030c15582610792278c4ef959104e202945da879106da1c0c0ac8bfb0c0a0ec439a960f2c550f360d583872b222ed21d7cc09050e2f1c1c581b5180217340d580c30556098440495911b3e2ed4ae188b7116221744b78fbb2d6a11a45eb43ab89961c4a143c28703022b22143cc09036a3004ae58bb5075e247c49088b110b20eac5b285cd0712054cae18fcd04c2023c1d28286875f06d460081ab075e0eac5b243af981217344c494c3093a25b460241b5875e302426e83af30622ed41de81b5159230240d5881f19de1c3c5e38bd7098e202c0f482bd070e2f845bc860101660f8423982a9044e2e94142808f07622d941e681531f76215c42c88b1106623046c0830d07a511ee39882e888e730246778bc7070e2f5c130847318122d941e6962087c3207ca9786970d2a06ac38784c731c22f846778bc7070e2f5c30183c913c6277c141826104e61c4c32498dd07c201ac0e998e517e610249bc93730f6610bcb10937517f617845b243e18d2e636c2cc43af836a2b2460483af180a33bc5e3880b03d22f5c1f0847b16ca0f341c595052e822d647338bfa88f711ec5644599879216642e3822b0d2a097a2e3d5cf0c911666c6e8731060111ee1d7847318090f866778c0907c211ce0f9847287c32f5c5648bc703d230244058b652a0a0f341cd8b58875f0b0c1d741b58c0630240d583c913c6277c06181f705560984a3f8c0507c253445e382bf16f256441388bd7176a0e1c0da80a52bdd0f861c181ab01860aac130959117ae2ed41d881b598122d941e695c3284e2b520d5c1b5180206ac1d7ccef178d06ae0d583830dbe30143748be10d9620541d78ac9058612c40f480b3168262fc2e388c711ea11f422e8bd6875f0ebc33a8c08875f06ac1c186df180a1ba45f086cb17ae1af425183af16f20afcc3083b130890ebe1f08b65308a0eba1f0c6df180a06d460086e917c22f5c35e87f50fda615c5da956f0b310ebe0d586df180a1ba45f08bd70baa128c35e83af07362ed21d7c6e917c21b7c602881503560e0c30086cb2d6a25bc4bb897b11625af44a488c91b021be4c28830f0d120ce44b58ba483571b7c60286e917c20ebc5e3881507c230240d58b65308a0e2c23d8bd70baa562c5fd8e67176a2d64b5a808f12de22c4af682808b8f0b0c258986088f71b7c60283e108f630220d5c6e917c21b7c60281b518020ebc5e383e118121fd43659857176a11ec5eb8387094606ac1618ac9014a51c42ccd4ab17f506aea66986117f607a42f0816303562b221f0c7f50fda278c4ef9798875f06d4a688c00836b06d460483e111d60eba1f0c7650c160e0c47883a5178d0ebe36f8c050dd22f8425688130fda0ebc30689251256210c464859907c22f1a2ccc1b518121d9436f8c050fea558cadb838716ca615c5da43e1836a30243b286df180a1ba45f084ad0fda0f84a608b651592367cc298b4c875f07840f68b652a522f1a0dac72d16ca171c1d786df180a1ba45f084ad10261fb436585e717f62f5c0da94ed176906d6217879302b256a42cc890d036a23cc23e43af8e5a2d943b2860b07060ebc4788bc68e5b07843b286df180a1ba45f084ad10261fd43f689e313be2784306892b119233fc5e395630706540c4c087cb0e5a3c9c3714cff8dbe30143748be1095a078440989e10c1a249442187652cce0eb45648b4d011e0a2a4f0c5cb17ad1d963b28d7718111d9636f8c050fda1d9456482c305822f1cbea8b788ecb1b7c602876516f20afcbed47658dbe30143748be1095a35f45b28d9f2cba262449588c91242250c42c891f0b9a078440986010d960a344f08227174a191c5da95cb178e0e2c4bf8cff07360a02323c8b10b9a1e440a995c307125af4b5a94770c8e1d943b38c8e9b3f09841379485176935f636f8c050fda0f845e382c317522b226bbc6df180a19d46a8cac905860b045e3975316f123c660086e917c21b7c60284ad0d9640bcaab986118022f5c36f8c050d7a30242e3c7f50fda16cc4f189df1ff61f3cb5383b717d6171c5b248eb8b922f5a2c9d5cb178e0afc15e8c052a862b2226ecc0508f71af45eb4473903e5524a4495f72c922f5c2d985e117d62f8456484a517f60fe4059842f0f1e11cc5f984dd0812164c478847a88e72fec3c7842f1aa223ac2394d51885e23bc48395cd08f611f4ad485931722101c3658bb509b6563c0e9855888e711cc698c08f17652dae5eb8be116d63004beb8bc70586301440f957a96d71724404860d123e241c5b58bc7075707c41d594e72bba3014160835b16f12dae2e4860b0586) (ReplayFast.packedGroup 6 0x494cad692ef2ff601c41f692e9009220c444489de840311bc049820125d2012411184df24a61174975847125e21adc0458e7725de11dc339927523660904b8d886d1052153420544df88de11a404992ed08ba4bac111848308ee080497480490ce60fa40ff8123225200b497982171efa11c497880710c0a1c1c93a82871112237c418840b01e256b42a5859b09bd1816237809304024ba49799275050e0a3c442943719c208fc34f44df8e5e13fa111c46f01260804974809308de1174975871324a601c402483e903fe048c894802d25e611c49789275050e0a3c4448885106250dcad68ce10b3608fcb5884448403024c23792f308d24bb410b8f7d08e24bc422e92eb090232f400c8059088e168c0ec86111129048e237809325e611a4976845d25d6181490c897d02464ba42408cbd0032111a0c6c085090a111a091c09308de063490c847108de024c978846925da085c7be845d25d6137c307897d0d5e048c977854d16fa494c10084450c6a18b41114201809219cc237809308ee102c10088e093bf0a1c93a497d812611bc23492ed08e24bc422e92eb0b364bbc4be847709024ba433980490a9a102c470887728de46ca4bec46f01261174975808f11e31c4c142418d88de024c23892f108ba4bac90c88f10b364bbc2d084df031a11a4976889508ee120424292e90ce601242a6840b11c2222c43b897d0d3e08fcb8d91b292fb024c237921908e24bc422e92eb00d649d414392532e060df41d083a30bed2256237846901264bb422e92eb0e26133c26892530dda034c93a828f050e221444a82c9048246ca491c6370c5e1a62478c09308de11749758b7d24a611bc049927523660a3ca5e41238e5e048a302c46f0126181497948eb8a9a4ba23cac5a1315d06362d1818d0be11e4eb4682848e5b141c97b46bf8d6e0a1226fc46f08d2024c976847125e2117497585010a7614bc97b92ef0caa1c6c16292e90a9a49d426f86052431137e33983ed08ba11bc04992eb09be11dc38996e724a5181601d804f04b6019a26fc45d08de024c97586730092102c47088dd111624d414384df24a6162c5be4223812611bc22e92eb08d24bb416292e90e26494c93a869d00e208fc12d921923660124147802f0445080693a888b050d024e23880930402582c302877b2265181620185390cc64c72100c423012611a422e8471040218140c3930f1e1e44ba302d12b1e1e4bf2100d3071e1e44b20c3c187090250c400780112de61052049c46908ba024c00882010c0a50c433192ff2622061c984460588e21174234960b0126004410086050a0200b4a1886650e5a1afc0c393150f2646e235fc5010d7e1e4c8da472d805a1e548db466b8e365b32302d4310c0a14ac97d930d030e4c12302c605261d080610088eb2c161cb4295809300221404016842311e21c6c314c97d0b0e5b32100c8eb0caa582c396852b07d2024c280845d237646dc07c871b0a9a022c271919d126a1dec10086ab0c5219ac8de48f1a8664c5a475d60b0e5a14dc3b2c77b08464c8a39ac66528611cb623896c70cc6108c98e46bfa5fa14dc98045e789021052049cee72d8e11a422e86650cc6024c98593152646061c3b24093ac16198c234845d08e2024c2f386bf0a564c7421186048d7f198c9829317030e1afa302d307030e4bf2049c3ef2c160ff4319860500520114331850108d2117404991b72372061c39a409381f20fb401681fd12b232ec049886c8c0b582c33186650c561404016845d08e218143969305236e4c243cad30b0f271c6c3be96cc8e5b006c07881130896162c0b38141082e1cd43968789a6461d9621193008e6b46f421191b48e5b256443688f909ca4c5c35fc42325f5181629584ef08964c1a2f3d30f260639dc98645c78e5616d62cd84fc8b33198433192f68b27089c15644dd89723ac2239c33d0572553a1f0c153071206121e6c1e10b7263c4b018596876b004401c958286ab0d5457182c319510d5615f82c116190a1e1479574836b06a4b6081a48357166cad74159850e30140da8d5107c20a1c60281b513c6277c06183cd298e05645e382bf16f21d54af041598356030c1558261076a06d4a6387cb0fa22f1c3c4879b0f3216cc5da8bfb02b20a2c04780a516ca540c1aa8fba876b0f841438c05036a06ac4f189df103a206c5e38c0105860afc5648b790186564415695e1044e0eccc02875507690f861438c05036a06ac1f0881d10362f1c60082c3057e2b245bc80c32b220ab411383b3300a1d3c1dac0a517ae0ed43e88b65097216cca81949287c306ac1e481b50f2a18bc31b82870d3204943e583cd876606d2092c12531b90ebe30395e286ab595c42b4287836a2064a97828707660ebc33d828b079a2f1ca649885160e1d0c1aa823a879b0a1c5bc8593176a06d440c952f075e19ec1e687552a121e645fd81592bea2f5c3c4849d057a2b24a3f84cb180240bc5f088170b690ebe0da83b3050e2de4a8d806b075e2b221e6c1b5050e206434e952e875f0af40e495dd178d0db631b862f0d390a1e0da81ab13c6277c1438c0106da072406397af2bea131cc5488192a5e1a542e382730d7256ac223436d836a2064a9789df13c61a5c1b64287836a2064a97869713c6277c143836daf5e5782143c1b52bea030c30580cf09a106d660481b51802)))) (q (q (ReplayFast.packedGroup 6 0x10bc19693bf083a4e72737ce0b1cc656047028ccd099d398e705818128fe295a72dc3ef07e6261c5214e4f811e0f821edc601139d0e9e0f883a707b5391e7238aa310262aa2723c80d101e2a7a722c3ef07ea04bc2a04e4388aa4f42720c3f307ea58cc2d481cf0fea0aaa71ec8212fa9389e1f783f107e6430c20d90b69c475484710c09707c1384613782809c1f025ca174e0b803e005c0314ccd8bc2333252bca510b02295a06cc94d108a0362704c3892d69381637483f107e6033c24d4dfb839a071c0d44cdb8aea15f44ed4ccd82c658ca651c58515011f4e06787d2990f057409381a88e070e1c3c88702965b5cd4183448fac7e5c721dacda1057a2cb20ffc1ff076a333464383b503fe328c2478cdb31d650ec0348cdb112a1c3c40f87e92a8209ccb3680512f56566422598d10b5933a62e98c4c990f0ed40ff8ca3091e50a46438895028e01a4c76947f29d257d464d4ccdb1da01a2651c1ff076a58bca8d96832a5e207cbc34c818b0215d46d248959a9e58bc73841ff8d3e01441da8069018613c4bd598eb03fe381403445a58586328a278d62f289e0ab20ffc1ff00a25eacc0241ff912a353ca148147190e63ac03480512f56019c01e97a12cda0ed4b9b848f1db207fc6a78147190e156cc75953f0d0a08141e48ed907e203b40ec8bb304de09cc145816f09e2192433382f9190107fe07781810ab65a2c1e480ed287607fcb2888251002169430f4c9baeb217da640cd4f28c20bcc1454b29871254c246fcd871ca63964a428c78912b0ed41e48ed900a258bca2782ad039e07240619547007a25f42698894876b0ed40344895884a5052442c88519d20acc58148379cb63bc230fc72f09f910de6408adc87bf207caa443b5974201440698c9b00ce5eac015803d07be37ec0fa83b508ee03140778481199a22544be88df00e6115c04d8837107e2ca446b88d51c62187c21b43b59bf6014403397ab082a18d41458397076937ee1ef860b1bf62dd2703c2d9066d3806265870c990f1a043b98f1087bf0144c4897ab19360fc47008dfb1c0a1054315863716ea0f7cc3f8587190d0f7e266881f07bd3816b458b749c0333bc5ba8cef1c020ad4b5597f89c03380467798129c035e0c6fdc0512f56326c5d086c91bf639c46fed68b17e137ee1ae877330b60a2a046c169011936de826846f1d2936c61c396b4990f321c6684c9b80a25ac4bd58c9b00cd368eacd85f29b3f11bc22b90109afb17340f094e49aef35dc83b803123b935de0178037216d354635a837304f9341621482168df711bc9f046c98d925ca437d4cff80a259ea675c97d11be115c44acceb04822252675d081049e41b266dc6dd2a39326eb5183b49903326c15b8c8085cb0cc419a82e52fa12d2e5a582bd1b7d2c1615f8b04997f0bdc1454cbd833e515a154d62f30020aa2654cad9056e307a652c3b1060930160a08607021a3014a204c5b88aa4d2a154c7130551306e19d942119893056c3a920b23ca19348f146f7982a1bdcb7f4c15a7461bd49da4c058fd6156a600c1f701dd2fce5978bf3197d2feeb17871297e70af46d14bbd85820b0c64f4bb5a82e60fa5d2ccaf16f35e4c5b84b6ba2c614648ae4b658a3e14748c54b59ae2a2c625a6c20700a20fc401c956c96830a3c3559051001209a2531ca6321ce298c5a090d8967f118459f4b4194c6118485e4b3f889e4e6a594c97d0a3e14745948b3f04a6093c37d90ed05f6466a59fcb292332441492682fb0d912ca6123824904821bec87d82fb24192c366828ceb056a368a583c5f70be62b8e2cd854493c34e642f949df80e6026a4bec97d232609248f1497d849e090491948df91be093c120923c91bf47cc1249194812718f40494895849241ea442c2bd05622ba23d5c3a729cd1e4e06280bf08911bee364918f04924732364c24f245518168e6877d23a1171e36f82188b470a2c03f82828b432cfc5de45998a121eaa26fc0c305590fb606286dd099650ea1e6c15507990ee60f085b90c190cb62518c14850f131ca234239897a5912100c7bb128e1bea091c7732f01024e1399474810b14b42e34053812611bc93a81232432014c0428ef523650216029846f08d2024c976845d25d621b4441828724a65b64042412380a61174237809325d611a409192ec83ff112c1008c1a8247088c042c42325d1014e049846f08ba4bac23492ed010a486423892f125e6048c029867b011e096c0ff8019011608e43c982aa83ff11bc04980852432013c0ff43298d66168422541ff88de024c97981232252021490c845d25d611a4976825b08e24bc4029867b005a085c7be8239047608042cd85a303fe4bbc19486c901da0762194d27522524b748d98659049a3dda111c48131d508065be953f088d07fe237809308ba4bac23892f108d24bb49798123010a4864029867b225200b410b8f7d0b16166c2d085a32b5a4bbc0ff848304021364383880106524b7434e85992366145438d84e504220ee2100c67b042e3df4307861110020764196825b194907fe2d185a10cf61c4cc0084d309a20aac38386112822200419681d880a744a40e98053090a063465e859b25d24bbc07284d10bba17842ac854d0a12316c04b8b28810b024c2378123225200b423492ed08e24bc422e92eb03fe08040428485031a1124389859b0c6a) (q (ReplayFast.packedGroup 6 0x12861f897b50ff20fcc1fa855903a6126c2c38a76840705542fe83e5001a243448888f311922154aef80b3132a26d44cc8a2a8177018452588a902e20fc4bda87f907e60fd42ac81d3093607343f985b111d60efc09a85b307ca0fbc2f8850107b6076c05d8aa3153629dc250842f1aee0034486890711e6247caef860d143a205c2f640bb826a0fbc1f98585152e29cc2178d770176127425297d1135d02ee0aa85fd03b60efc1f2800d1216243448888a711e62154b4a95df0166085450a951b135d00360aa820312ce16543ee80fd2d9e164448180b7017600321edc20307ca0fbc1f989db13c6275c4e783db101e07840aa84a1085e0ee46bb891f120e20cc2ca80b7017603f441696ce9153294466d81b187e25ed43fc83f307ea15640e9849b039a1fcc2d888eb077e04d43ae85b313e6276c4dc89d113c6275c4e783db101e17bc250842f13ca1e3c0d888a9125e1b5c4de85ed067e63ba4f9c3f107ea156416689f70b0a27cc53f81c7039a0ec4b3a49f787e25ed43fc83f307ea15640e9849b039a1fcc2d885b3154627dc54d8a771462247c48395a92f8228ea396c72d0b06161c5514a518e1229342c389b90bd62742526ca810bd627da525ca910c8618c431f86390b0e274a524c38b03be20442d9858506962a24ba385dd118e23045308a8510ba22f44a18155030a52e422e96469487290c2f59808948b1af4bf64a4394f6190c318863f0c7215f44e94a3f82660d02030c061051528f62b486430c6218fc31c858313a526a654695f1135128c62bc81e7194617bc5368aad0942325a515c5ed2e8e5f341c2958f147926fe21794b891d70fc41fa821b137e161c515472d93c616044ed47098afa15ec4f1466b83be05540c1458d8f1e202c3df406187de0fc4384872d05e2018497b841b26010186384872d0342163447582f700c20e0c0898a310c7e18e4318864313a627bc52182f107de0fd451f91b3213a4bbc017866a947f0fc451f841b213e115c5304a4383b616cc1f783f30b0a2a242ee85e914c22a1454988052b0e28863c0941a80c31cb40d08a3105ee0bc41f883f50ab2071cbda87eb04360fbc030841b25ba529c5104061947e5ed43f583f107ea086c00f83ef002e4ba48da909f25be197c22b8a2100c25db40334a3f87de0fc41f992eb08364be2475c2f111d528c60138017026523ae47583f107e60fd42b7841b25f246d497d909f2602197c38d952b1c6123ae1f783f107ea23ac977472d8e1216341c1950d0e5a0c0c19c83b107660e6c1d289ed150628c405e81df12fe28b6b2c8d808e5b54342c689d10b1a0ecc321802707e20fcc1fa8a810ae629ec10d82e92b420e742fa47098b1a0bf417c82f307de0fd439687090a9a28b48d9909d22524b7401795ad0296053442488f909c61884b68824d24e928b6396841b0e130fbc1f883f325f24ba48da912b213e4b7c384865f1e6e53540a5472d87de0fc41fa92ef08364bea2c6c3f50b1a141428f872d05fa0bcc898472d8b1a147428283ef07ea0d04178931a8b1b0fbc1fa858d06820bc41f783f50e5a4bba2c6c3ef07ea0bf417991290a124bba0adc0370cbe114c0ad858c910f197cba742d781fa0d8416b888729b52816471843093d305841bc49c58bfe17f427349b38cbe3b224cfc6752ab91f5e16c8331065e1fcc5cf42258ce60892350c7f30f9511e6364918c817b295c05e8e6f14b503663ab87d0817b295c05e89e901b217ac4e240d9948602f44f4847907be294c35e8e5b011e127405e89e9199a29342de85ed140a0fcc9ef842f148a29242648a53133e26cc40380d9047111e605e89e9199a293452185bd03e60fc41f986192b821fb452984930d7a4f2c52293f108f24f7a05ec3f1017a1f5c51686a1298a294a516ca5103c2202452185d50bda28141f983f5148a5fbc306891f124223bc42c89432b9a577c52695a1145a0f8422e8e088faf02f452881e11012290c2ea81710f5200941f7801707e60fd44cf80a90976261c30685f31242568442c8e2114591a8605e8a5103c2202452185d502e21ea42f68a0507de0fc41f983f50da61af425c874d2c9624844a18e09145a56842f993cb083a4ec205eca430bda28141f883f307ea02f41c48a2d2b421f5c5228a4914a61a8451f899e8faf293452185d50bda281423b842f29722434479980f2b9902f65218171004a0fbc00b83f30fae294c05e90cd2c9202a205ec5ed140a292452280bd148617540b88025002e0fcc1fa849d099a267c05481dd012e389c2178a4d2b42388c5164a4987e20fcc36e84c709251f5e2f68a0507e20fcc350899f0fae291451fc4c930691f5e2f68a050d7a1b4c40385d507e60fd4ac584a3149a56845168ad512f225dc47a89492b4a108c37c45ed87de0fc41f983f51c0a382c2f68e7d030229144f48a5b1cc6294c4038ea7147e28b43c88a430baa1af4ac584a32a6229346be826114a23904aae85dd0fae292452583f908124e4a51fcea71cfa382c2f6818114b6398c5298e05148a27a4013801f004a005c1f983f52b4228fc5264ea79c1617b473e818114b627a41c49831145928feac58a3e9cfb382c0c08a571cdf382c40d81f70c2e17a44e2ca490afa27122f6ce0b030239bc0528e5b0bda295a737ce0b030239bc5268a5b1cc6294c7028a4507de0fc41f98a430d7a) (ReplayFast.packedGroup 6 0xb944fe428185020ecc50f4281843a0e0c0fd89e711d628041cd89ff3016023c7dd885910be23042c683391195008e0fd8022843b07ec4f380710b66172c50996ad0047008cc0541fb876222b2038c07103f6279c48381fb13ce0a0403883b704120c144dd812f0af2282a0fdc07106f627fc14088eb1402285c40a820903be054c1c283b3060a0c04089833907a6231c42e81fa80e3287c4758a010742279c1c581df050208243de9745118e21740388305022608744ff869114221704335421d91d628041c581df02a607ee0bf808f170901c650f83a113ce1ef450b839b13fe26ec104820500e227f40918a0d0ae6286a038c8eb1402077cba288bf1162570c6c0879102a623044a188c710ba230c453838b102a262c0fd82cf05a204dc47981170faa06143e0947700e255d464788890ece20c410e831e91e723ac50081df2e8a231c42e87d52a311ef64758a0113760d2c50d43a1850208241d0833916150e8650f83a113fe1e444758a01070e0a0450b881504120ec44798305025e26ec50581e512fe23044a187c10b9e281a140c8eb1402242450f828107160e1c4f383a113fd0a0650b8909143e1cec4758a01102a081c48689e707420ec44ff88f30f221ef44bd88c9122225fc0f48993014a0a02488c20906720bfc0978e1e921b285c4848a1f0e7623ac500881503be244450881550b821e3c486491191d628040ef8a171212287c39d88150d2227fc0a987910faa243648681be8743082410383a113d12436047980a9217172caab49098eae286c505857f1375241eaad8a1291e71af450348eb874a22b610382828fab1754503458d8b9a20244bd8209071622b4463885d0faa044c181873b0b1a1efc50887910d2227fa456c38b041222b44ff86911422163439d839b060122b6ba3838b0f221efc3c08a1a8d2305b434847d5871617340f0802714aa3f644ff8a1102a21a421bdc209040e0e7c1bd414783ee261203ec00d018a0f1c0a38773309e1824c24807d01dd1f160f985eb034d1f0e3e287d50f8522a65fd965c90ab1ba4c00482d8cf6096ca7d481d86b61eaa407c0812b2d1d765f191208e5b147428393a88e13146428b8503275905f60be951e8d23082410387a5070112ee0f085cb0976383a321d08d253a11bc95e463f97e62ef45828ade8c73205475944a3897a128c55e4631915a21ba2f8c6750e1d17b6b1b90d5273e1174860459585720cfca484591812e42e2250c67509bd0fd633a870a87e71b7438543f18b8e1c2a1f7c8f912a6619a1edc7f909350eb6061859286d309841668368873b0b04348415b844e5dca05ec39d2c5901861a59746804f0e24a8b4017af2e2482006c3f107ea003400b97b50ab21fac0e386170e59007ea04915d0a124ea200bc00d0c8618c431f8639003e274c00b8e45152215fc53d4017801a28f400f8a891ffe02f431f86390c62190c4e983ef07e60fd44f780170a0214fc2a08a910eae0bec17e82f506962a4c1c5932726524b6c99691c102b64caa00bc01f13de18fc31c86310c86274c006802707de005c1fa8a7b02660464a04915d004b140c8ad400d801a007c030400d801a05c4528872c801b1cb400697b50fd6009400b80a907e20fd42ac81c701d25102030c3db017a01841d683db017a018440e8a43001a009400b94c101510186521806107b602f4006808f0942164406989a915122a4c40489ef03c216cc1f983f514c217cc35e95a12b1228ca2c8ca432f660032250c3db074a02f2030ca4307b617b450780bd001a16cc01280170c36208c53080a9093a5924b3394c1151a2a4c1c18397100e1af43698a3300c25ad44a386f887b718fc31c86310c86274c548857f0b0a29ec54485e90bd60f6c54942d78e460b5a217c4cf09b20f96062849a87b7190c318863f0c72274c4f78a491521080e215939083630a2c142839704f902ee40a82b90e01003600f800c80c30fbc1f884292ebd007e2b7857113c500360068027003e009400b89cd0b0e29b2006c3f114965ed43fc83f307ea15640e9849b039a1fcc2d888eb077e04d410d80610b660f941f780bb0406391c66d81b107b605c40ed85f309422a8c54d8a77155212e41dc842f123e35dc483800c894305c41f983f50b620b342c28a73153e1b446928a26840702ec321863107de0fd410184a10b2226e44ee89e50bd61af44e8875b2fd916462c8858714991646321863107de0fd4280857f0eb62ab45228aa88943556c2f489b90afa27b2101ca4b0176018416682030afa16545258061059a02ec101857d2f6a1fac1f883f50ab2071ca20813511d616cc250859103b612741df83e507de0fcc2178d77001a243447995df0b0e2ab450e8aa92b160e2c2f6420382e20fc4bda87f907e60fd42ac81d3093607343f985b111d60efc3ae85b3004e0fbc00b89e313ae273c4ee880d0da224244e0837d0706562c4f285e90f8e28fc4e840bb87e2292cbda87f907e60fd42ac81d3093607343f985b111d60efc0e381350fd6086c03085b3115202eca209649093a1c242f889d113ae273c4c685e903ba080a2f8ca4b07e20fd42ac81c701761c24bda87eb28821274b248061115223ac1df81d3026a1fe410d85b303b612842c882030b2b17a42c38a808b230fc41fa8559039a0fccbda87f30b62161c54d420387de0fcc2178d770405))) (q (ReplayFast.packedGroup 6 0x292e6ab96ed187929266ce833d1a9129163dc87b727f10dc614283710515290e8e29227048249fa51fc65d2ba128f648c893e947725842ac49df805e277a51ac6a928b928ce5df85831b5128c68e49283048248a2517c247049a465a515c5711c7d27ae3ce85ae8ea701cc4f54671805a1d4c3384a2981de566408880c0944f0bac1454a258c4a1cf434945558aaa5822511c6150c26071cb4d4a1f867a0d2c6a24a1d943a106c9a0814d22c9287699b814d22b1286ea5096b9257a1134952413f827e044250bc6d305763552032d92500c91e864d4969e84f710f43d09937093505a613d81692b8d285632f97669427073ca59941d0dc21262508c18903b1283e04381d8932b0d5c4ca47298ff21a0416884148e4f1d6c50687270e521c143838800941b62ec3ad49bf8cb20832301c603137d19f6301867c8c3f180c30f447b8c0611ea220c6030881282e30197fc8e5f180c3974a098c066372503c60328212806301954693ff180ca9347318c061cc24fec6032cbd0436301810c9317180c4c549fb8c06537a003c603000d1e8e30187a293f3180ca1e48018c0620020ecc60303b127de40297a293e7077c1c28e0d2a3116de63885b693df013c12d957c93db51e4a3649eba8de27a601796ee8c0f19cc43446038c06181c5f849e7805e5b324f2c65d30d9278e38e882e93bb0cf46a045b78b72314c2db8c4a8b7316e42e68dec8daf02cc36b82b70539276e40c870e93af177cc4a49d39cc22d4c1c38b54869b0be41a645758aea15f45e949d1974255124b9c0f90a26138a417c65b0a4611ac3d9882f12e5273e39d8302939b11c49524239900e1af411c49c38b8226e24e0c4e90ab12426bcd89088adb07440e598c88ac33b142b0856c937f0164a2249bd82da1e941cd97c88d6717243a6439f88961acc3e740cd819a00a214ac39f04ee0a5432449bb814e02844b049b982aa53bcba19746936f5b2410643778f3a0ddc0b749b5900e1af4b2349b183fa3b6a4d7c5dd0c2e071cb2849ad876e06b233ec67d318d003600696348127003404940df801a037a1a4c00d06911e76006879c93530034c89416b801a05aa4d3c00d3185268e00695ea8fdf00343f7499d801a635a4cdc00d2b4d098e00682629333003475e4997801a5cca0afc00d02bd2656006940a932700348074991801a57fa060c00d0181263e00695e0931b0034b5446e3801a1b8a4c5c00d2c1d25fe006959c92f70034a874967801a51d2003c00d000d1e5e006879692c70034a154961801a50b24a3c00d284900a600680288c93003432446c58f661b12488c2a50509088607b871d0441243648685810ad22a3a486d77115410876405821c8e5b146439649098b7a26fa483c80b1b6102ee36980ba85370e2c14d412581720492479c49d12c1055e01b815691d70b0cc69484f816663621b2c76b06c9164e36f859283db07b442748cb83d2633a455c13f12c522261cf987c90bf06ec763483183763d8240bc1bb1f951f560dd90228f7b06ec80f476983763bda3b3c1bb1d111a460dd90288cff06ec800458f8376406a2c6c1bb205913560dd8fe8899b003414680152a4912bebee982c88ff1704ac343a1b03664921c0c3cb16a10dae0ed956686cb18dcbdb43638bfe22aa1b0c80b2f490c5e290987880af19fc02b4315867a5aea172d2f500a64272168c0c5287507ee40d95d680e3207ca44401d80625b6a00ac01d040a081cb2e8015003a07ec03882e509a9005600e8363002a5ea4168858d095e0b944d8401586c6005400e83170412081410397a92d6e523c15389910ff21b2c3f687f5136202ac0e781c92c9a0e04bd88813133a07b44cd89970bf60e8418a83b3136e0d841d8898e86c31e440f683bf0bf6054c4c485cd123e524c4588833061a0daa18ac3bf0412081410392e724b60c549164317862e005400e8205040e5adc15387ed03920d84b3889f886c300741b1831713865adc1038205054e0724b34431786c617ec00e81fb040a081c266836506c212b4b5b82a70ff21b2c055964d062e288a1b0c01d06c613341b282c30412081c93b8361249d0d96103858d05ca0d9405981eb040a081cb5b82a70ff21b2c3fa81cf03a65934514847f067e2a9a23fc8170776232ca4988c70b6623d423f847d080e10b42ae85af15162a643b4813d0b1d133600e8363099a082410282072d6e523c15387f52fd228e22c6c1fb040a081ca478a74899b07ec10482c30742555c2568a2f0d2229bc2dc85b713d65efc53c44ad858640aa1d0c20706cb0e0c141436380e200740fd8a71002a27ec1728a9d0da218041048205040e5ea4b5b82a7135a0b443fc87ed0fea02ac0e781c92c9a0e045128a35062e5ec45274317877e08241028207058620540f49277249e485418ac36306ca0c5418b94d885cb0814103948e802b007411f8205040e0054a9942d180e200740fd82e505a226b2172c071003a07ec26284b114e10b4625689a2859f1a3475542818fd2552210ec387317d07ee06786e9134d01c600e97a92d6e0814b178207291e0a9c0e487ed18d100764568a07070601c410e80230502284c40f84cd0766287c1cd89ff001a1e444758a01101601c40fd89e703be0eec00e86330c82081431d980b288e1c3c0478a090ff21b2c7dd860110ae2164458886b118236041e98339061e) (q (ReplayFast.packedGroup 6 0x8de11b8109154a0cea5d2c455269d0b9e45682e706fd08de11b8b748aeb4d9c99c846126ad08de11a823702121dec2ba8109046a08dc1d580e9084a28ba085c10b03b12c8e79a979e94ef2f4c5d58bd9290a2d5a1d5c28b02122a9419d83aa948702e412182471dc126e64dc846b08da3a6a4dcd04508de3a3a416cf6d08de39ca1d5c2350ef60eaa20fc41f266e106c9a043ab82120a141d582351372132cb41882d174a15d420d8a429463391405c49b982120a141d5882d2a3628c4b4189b9174928c61f6839b2e0526e651785750832290a1d5d8990756506a2baca3124f908d6c478109154a0cec7008109137208d4a148e6129f6556413998e30c565b1ca0d8ba5153e628c12785752dd24cea033c06700a2388a4dcc10908f22dd22e8c5d10baa38b24cbc16512fd0de616f837887eb077c1fa461f870e0fd64058b228213187c084964907e9042630f825d0c3e3ce4084828a86e3265c79841098c3e3ce40844193832618d4316945e83271eb4008801914ee50c2084c61f04ae546cb248f3706720d6c17b83b105f20e6c386849d099603b4072955f31562a5c142871302125b1c1b8862b0c5a07643d681492b36051426d81931be23be468b4193aeea161c6018b6117ee338c4dc4109946e064c2a28da303b20424bf04f6996c215c46324f618aea375279bc61f1e6e182c1fac3b307ea22b43f7986286fb023c54b9535008d0b9e13b82e706f93cde30f8f391e6d3d464b0855a9e6f3cdc1454f358c162fc451b8f350b6616dc27485aa9e6b160c2c08f35178d3cde79b861f1e730974c474f378c3e09743868e013156187c142871306b62ecc17b82f91e6d1d4e22e87529e6f12741c1860b06722fc451b8da306e2566c2db94930b065da26d1c1931b4615222f8c0e90be13cd661a94929e63021c13e45798c1659cc2bc437181d25b1c14283710c5618b40438f1f2a3609f2794c541021a3e8230fd6ab06b91836086861e802f202400b860c8af359dc2bc877e9e4f1fbc4004ef7844e546a778d8eb0cf2357c2084e099c12357a774c9ef1abe56e2724c41d26c9391e07680e503b12ef65de880093db11544f64e459e9a09047724a31a386090491244479c8a3922044c089088d28be5188a2f1c8d0f5e0ef83d69db71fd43e74ec5824e04b4014424b9d8a47048c8824b23b13b167628251048648ba1e8c81107a13b66859847126d13b3601d97a10265107e212841f26653b2631a949c84430884a3549d193a2048a763c9fb00cd3b169118245265d3af60b585aa982717246094eb9878e258c01481d902160cda759c14903b13a9e0b5991694535f44514459f93f204ca0c9c5490a8a064c2cf85f294f727ec53d4e8990225a2273ec4cb1c09304e2ea8c1284075e248c0841f040539be8558a872135398e01a905a8f471dac3d146878ede1a1a69cc1411a7132d65b98cb90ae632d2655ccb316e215cc6554e618dbe61c272dc35d08f13926955841b253d391e8d4921504864a0a722c425083e4a6a720c9f9021a1512713c44f21a1388eb36967e9c2b3b7470a475b8c5618dc3ad4e21a78a4e9420e93f49c3f4914c3992348eeb25844b187749c2b59b44b1823a9c1f107c21291da9c1b5b5c8ef4e0b889243325e0c71d240122068ff907908ba47ba43fd89b29b909565ba8255110221fc45e88c507aa5dd42c18bc916aa55cc5e04e09b1d65512702cbf1304e63ac0914db988f60c0a6c1d8eb304d154e2a985448eeb19dc3ba4b6793a62d9a68bce491c2a360cbce8d168be320642f84db188564a8a6d4c12f146d35de12d988e9aaf5bec50f8bdd1771287e50f96d49a4b039c6924ad783c62b5a6a4c76d066d153e2a788009a7313b42ac4d338abe1582692c0e113f2251a66ec65b0cbe5a1c9074cdb95524612667ca090e5e1512666c0df008e04325dfc67931d11e8e1e288010f462efa651c7fb03aa157264bc12b0051323ebb2976a98e3357c5f84c6992c2076261ec8190e15052600c8148891b51846a743f590320fd202cc059091a07625f9c1ef034d03ae316943081c703ac07181d8950b0064542423b866a0bac19b4015851a00541e48801055a1db4341823a96f7333c5bd4bbf8f3e1922542c00f15092ef61d7876f0c9112ee0dc84ba973f477c21591e2970b2e148ed842323c52e1621491ec96a715f45a94a8d951a37025a9c57b02b1155669985551b712d462c385a09657079c55c4aad8a9215142f984e917e11ce63ce8738943f287c5564b0bb07645ba582d06120d211548314aad868a34a2554c51f0a42146c9d9467d8cfa10523b6c7710eda1922553c79d154705ac2d74aa1ad5e0c0a54fd1c3239a10748e241498042052254ed0af0efa42ca54dc7ef0f9d15561a28bc280b301642aa4a9195221e143c093889533337419e8b90952f1fc43ff870a95272584a2a4a91a6621df49974a8f8e264332546d6f51a71267645681cf039226740d24a8b915a2064131870a9513085405c81d912c6281a542c01b134d2a0e0e78a81839206a20c8c19b0322076253fca090e620c1253dc14903b10b9e173864894f3095cabf4a778c5608f2539c1f501dd29c61ab834e94df2cac34c4a6d8f661ee494c4a6188464aa252dd755258d295e211908a94ab3cd4b594a5382d616b2528c1cb03ae03ba527c7eb0ff21c3a526c6a92e41) (ReplayFast.packedGroup 6 0x1d6454b47498cce0c0c16e8a96865b5514666402b806e274200ad8052cfa0054442869f193a59b4110835d0f5a0a1451386350d6e29e4675812316dd0056512806903020d7414688850d3e305464e81ff01a65e84b3682210cce0a145d9828b04e631fc17b89a7001e00ac662968b0892261c247860f28d600544388911112e33ac164946b10e625442f689872a8a158c28085dd14621c54b668749196a1df4196856f1985331641284cf0dd2005265bc4b5093e32da653c5d50f220fd25b7ccc519b62dbc2c38ca699b70ae4bc14ccd9462158a64ec8850d3e32741108aa9050a190cb6c980c942f0d7450b94c099571204b799628993b118c1104c8b99462ef263fd65b151d30e6154856495532aa4af2909698175a8cb814b2384ca27441054aa988aa2aa2158c2b116460afc6054aa988ba42224f1c03113c52a96b8f82e8952f09cc5524221952e00f43bd82211dba2aa254bc22118fe2a5c4428c390b0e365c6fa82bf19652a5e442869f04420d1c54b4c83910a1a7a63fcd7900d131c693e84252505318640084df1aa130e65ea8bb9057e2dc25a9c2c118712c365868c8294cf00c473149d1805e00cc830497da51e108c94a456596fa2cf4b81422184420a2a158c2b1187d0dde6808cfd0b0a2e0a193c55d0aae05040424233818229ca110d66d044208cc77387ac84675e84b36822105ee0bac17c8a1713a22fc42b2863d0f59088617b82eb05f201a40c0835d134e003c01e822103fe299c1d8828504e607fc442869f0cce0d74bd0966d00d255141198cab064e183c00a891112fa2d4cb748b84864f15242b1423383fe384a00ac0c313b60f2426f8015064e08cc1bb8e4694cf06041ae80c31802609a4d3d7a12cda276c4d387f91c29088618488850d3e276c333828504e61db470a802b044261ac2148a6698bb2094a434221a92a4a9c8d192750442445a5b4c2b918fe0cf45b44b7396e6322c19e8c9c986330c49094c39857e2c2213ac207021e54ec13a80289863147428c92a097c730c4630838718711d765f1875d0a424b4a62dd43f25121df49464c1f9326126260bc6e305592fde55d8b1b0b0a2c5a5d3d7a112c63b74a2689a696d70cac18142b198160ac460f4b2398160ad460b4aa988f232cc2c38b70954b08cc3244a97a4fa2a4e214928894cf4a8cb7491ac94872aec58d8573162515962b28a318a9215142ee84fe944b0be41454a17874a0d720d2c1c70349282e3278a2488e7079423949ef8986285a4dad7d9152516e62e585b8931f16f44da400dad6e0032049c62d0125259e4ed898e8dc3276c4b3427b948628c20b4c6e104f5031e063816893af206c4eb49dbaf52008a4ecc59b0a5618b422580210c5e13f2100c807040126360c9967e92db145468644738da611ca486c019141522ae1df973c850f207c14344dd8b961372450c3892c85098e4568262910b019c03445d18af2174462e4437910a10da2f8c5f108c2316a2f8d353089a4d6a173c16505cd132e28b84ca8aeb2aa45b544f589ea15d2265c51d19b50fb62a285490bca13fa19bc03901520cce00894ba864b5eacbd0816f13f5019eb24806684ab49fc93e8419250508ee23592c282130cccbe3896280cf09540518109115a03a44558a4f00cd042612a80e701d21c3411d8109149e2284070809f014609fcaac89ef1d72048c4864255821208ec73e870d04aa042426589d884ab08ecbe88109149e22ac19b867b2afe56043448e0504765f440848a4f066622ac19b8e6112da0a2c1c1870f1006276c19c8215298a0fb46a781ff085a3614a288a3709d20952191c285152e09f211dc5f1115653140848e010996293c1f6823b06462e84a9f827100b6082453385f11156531408486dd1c02132c52783ed12da08ec1918ba12a7e09c402d86c70cf208240ff898d0d3a00ec330986b064a0d1c231c463212e5544847446388c64a7c23792c688c711a423192a494cf028c4c64325b13249f4b7491a0864719e419a8d5f0286105a11dc323064a58bc11d8e072e060a0a2f8c10914ce17c45524235846a4a0a27ac4f508be119499e4a6794ce22ac08483232a362a94b5882d905d6629a552d88f14cd2a5e142836f0515299e0848d830212289c63849d9ad06609a4d4c24f26b122ae0848357021222ac051809f01d235dc527899baf8e266a455d80b02123bdc142828b07365c0c1f688ab1b065dca455cef713de1a5434b88ab128e09e43b697b90c9117c67789826821304242f89805021113d69ad933708d64d5a11ad28b08c249f2084c235021213d4a9a80a3013e023c02e80e901ce03845278bf10326251c6668f5089eb042411a828530161a5c34a84f52c522fc451b8d39128e09e432489a92f4d13d602f805d0d2e1a541f694c5099654040458417149e251c27a8f508327612c2c3858113b10426c47870d2abe08d40848d7b00be064caac827131da59fa0c9c109154a08d47008a9731561c3424e805d00be03b40728bb304be0a2c1428193047a0e6c3898635290609f40ec81492b3617cc4c38d57164527761a5833f174d173e99c8e4926891556533855488f7174463b85cf18b90eae4ee8bd2846f0e8c13e4235846a08dca8d98df003619ec1d5955904fe550c36f83c902122fdc383869d08f619841804bf7875608dca8d94292f52028c04f8a4f2cfd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x360e10a80b89aef15c46f14b5d8b0e15bc56049d393a6161c0d240cd9ed2160c2b48b5c819303240664d75ad921882396c77d0c411a1ec1184d2881b1034343459d9a1a156a2a7d9090b3a153c3964d6f8cda125a6b3c6510cba194c9db4d5d8b0e2d5a6a8cdc71bd212c458a472d8e5e13ea384c7090e591dfe3f58d508e5b1cb49d9850527f51a3e347949e8ba317443bf4d53801e64426a8c7f30ff22ef26a6c3872cc134b63f486169a431df483d4b6996d22e7a68bc03120f134363f987f90ff62ef237dc4570df533fe6c9988318992b761a58e5087e70fcc38645b18f3a16c21f9c3f309a1130656e8cb7098232ba675c7810f0a43a2674c57919d237ca221c4430051164625b83f90b21098e40c82630e1d283e0418a0e882321bc3299716868b0d1469041758822104c31a817499c715f42bd8bd69537019c0118a9a99b7353419e8da498270d141a58d2c87570eac6c9437586ea304a61cd299252e1ecc9494c25811630e2287c19f2b2d0e061c08c250a1e2d52666c5c9002d32de25b84b315c132d665a8cb708da11bc9b34cb7a16211ac8564ba5999a32dc2358ba4999b4cf49b3845326a51e8e03380232e061e8ca804c0383ba2b125fac1eb03c22aba2b5cbf5180615ac6044ccb979656945c14cc58bd20362661c0a70142266a65bd33908b24cd265ad33d267211c48524631930a18c25dfc5630cf219dc5df97770aae322c0e3859d0c2d32c66238d8d070a359a650c6592e4651aa61aca091bd51ae635c80a898670c04b898306800f049c0034bc987620a0a35cc08104f21ae25dbc663324517c62f8933d312e4cda5b3cc3313a616140d249d393a62d9c5e48385176d069661a81a4993b3c3c30b4c97a6a21df49aa4c8d88ba4d2a318c5dd29a50d4e1a98631041d31065ea8c1b957612c45e54c138d6a1e9a5f1c06709a12f063b68334974f1ba406782ae8e97041c174474593f25eea310c74b0c421d125bdc1e530c915d60988c96834b06946b183891b8100962f6852114a1007ea04801f0a360092265c4cb0ae92dce6b78d99070a314a581cb0317c6369c1c48d5c96df1094a094b69885247f21fac38b07e91b8e3a887590dc52a5686b88f391e62a52581cbe307160e146ba4a95952a4ec423490ba942f2c0c2588d8a811305ac04446c99b3a33cc6d9979d1ac5157e6c78bb90ae6365a192cbc1237109ee6e68dc50ae62f2a119c1070609069661a8c4080cb07340d24015802a5eac028806901d200e411987ff00ca02e41e387fb07920f0c02680670d92297c192827b196e3f9c7cf8c8d16e62da42048c8919420c2c2af95c51f051b2600a97ab00a201a4074803904661ffc03283c70786019c7af832504f63d3464684a916e50c96796823396de005403480e90466039cbd589fb03123b3429c85f9064911e625984b51aa511062598cca864b005403497ab009a014401c8edd00ce1a7c5ba832508f108ce119801500d203a430d823300d235e403480152f5601440268325b04e5c9c3f58a16846701a4033869f002a00e476e80a504662dbcad88b7b0d922e9c00a806900ce1a7cbd5804d00a203a4220832518352e9e00a80391dba01a4033869f0d922dd2192c0152f56013403480e701d200e476e966d288218543f585dd1c0e0c925b7c069002a019c34f97ab00a203a4101423380d2005405280672f56013402880e701d200e476e97a12cda2e9ca2495b12d5e18bc5b794410c2a1fac2ee83251c0e08ca5d3c069002a019c34f97ab00a203a46c44b7bb1220054bd580512cda00e403480e901ce3b740268b7b28821facb4f8615014a0d74703982f06492dee0338b6f8d3e609c72d8b74961705ac2d84aff96620e1c57f4b058332063c0ec4ae3878e041cb1d4a9f93f22a7a554c7ab01510f763f583dc953f041c17f4a7984fe0bfa085c029020f041c0854a51960a2c2c22e846f22ad16d673b863d0b692746b74841b234927365ea89a99bc215cc6fa49a7934e42244e692a0934f269c235846d212d269e968846f2125190e554864291532b8c2a44397872e5c0a27cccb1097e32ba129c59b09f10936129824d23f907be0f796648e9339c478886e505a11a0e3418db1253d1a0e21285cf88524b12228c9a923910f6e55d8bd5098a2f4a119c35d1ab10056034801519fe2214119967b2cda5e84b63862d009a582c1ed844b089227046fe43dbad8e18b4026960b01ca00f41ed8bb305161eb41cd83c9150a391c3f6980702dd11062ac855d0a561facaa643db899e0f6c4c64233846601a4acc8a51002a00f40fb8ec6846701a400a803d19fe1decc4897a11dba609c5ba82331cb5088622084510442425a228c469089e4232220d08f256a1174963432da10a11a494542dd87365c42110c45125790496092933b08364d1a092c42308524cca00ac015193a59b40348221110a35e4142828b073604943d697030c6a506c247957f067609346af8b6e824b0a2c1428069002a35e44428c9d03fe5e84b369891044231fc09284df115258bc3fc941b099e0cec5d3833100760bcc16e832c824b088464e81ff050a09ccc028bb300d200546bc88850d3e59b4c488edd0076049419d94fb302e506c34184492d1620942208a9f0652093c2e78c1316f504964888215050a31fc145869f0e920d34c13968b0e26261c30781250ac6) (ReplayFast.packedGroup 6 0x96c57180f1018259741f1823f00ce14042ee89ab0d323bf4602949d0cf2157c2f88a4b17ea12d477b8a1d083629548ac40c181821a7e3f8954a8183005434f80e103ee081c060827f04ba2a7a34fc0670d3e29740608021135607dca6587ac8183017c060894700fe300211ac9d709925a0c07280e900ce1a7c3bd805d00be248c11a988718d227445d983b30bea37ac6188dd893a3019c34f823f01a6140470289d123464a743a9908898eb3ca417e8c749c0b4a944d991ae98d3019c2648a5d02d631a42d787e90d0d31a6bb781f700ce297449185dd0bc237ac73181d90ac63764702896093af132407487938ef623c4321423580ce1a7c52e8923135608d407484c911e108d63c9805d00be3a9c12e83e303ee096c60080810692527457182351aae09547a68c692b7108d64eb81f704ba096c5718c0107c6019c11a8a4b096a4a7c9638f5f08d6349408392c3060617746f54efd80ce03a44d5954b0bf21fb42ee949d05a23be6b4184469def019c34f805f04ba08fc4d5825b2b72158c5f8877b03ee03a42fc94410bba1fb4a4e84df17e207dca2087eb07c6027c4cd8ef727264ccc9c6938b089e355a77bcef11dee10949e24ef788c211549dd4ef197e20f8c2b185010abe26cc6ab91a09db71fb476d45e78cf2179a2a7c7070e0a153a773c5dd09d226bc30b87f32ef903ee05c8faf01f63e426b3cd6700c53b7606480510935034602580d09d672ee473dc5871b2d306660c8ad3056e30da72dcccf1461306e028963c882310441054111839e044239bc737183533468d592d125721d4c8494b7796ee161c6684e5789d216da4e6cf451b2d157e2af89cd1a0215cc5c149cd99f2157e03389cd0572157a6eccdd90b0e2f32556caad146d38be0338e2e9c5343849d5845727b527c64f894308ac33d442b04e138de60b22706d78b05913176b818b7d074631726ddc067094d0fb62a4819112c20fb26cecd9d1b7529b63db8a6d25b1368696887b525a50dd63988375100122a64548b7c9a07340c7144a738a0614649f641b194e602fc0d84d2b8c5a307a690c6592ad65c6a5dacbb531491f2e3cd881b0f9513e6c3791de8883110427c4d039a063682686c1070605337666e94b699af081402d8028990b1fc4b084c7d88d626ca63bd19f232e0a3c8d44a21944217b237dc6fb08ba4e6a157cd4f055e2e9cc104bc3978642f4873846b21c52f0e5e193b508da50025e1c47108de4eba52fc6fb21cd1d06327874085630ac452f85cb19091936329864f0c9a483a0f6d4732d8d07ae0f681ea961307b45e181e3161104460e981110191300e0ed8c0284ef09dc1414bc383da07ac5e14c6d88be4a925ddc46b08aa45aa58fcb1f253d13b601084ed1ea12e6e113962e9657348483f41eb83d62caa5aad03b16a92c7e28f911c96172e6c5dd44518fe62c2a128cd0d1cb6322a126c251049a1142128d2c52352094494144bb89762c7a5a0d641168237e2173c02105ce09f23ddcbb917aa0b0c55d40d783c6035a2dcc8050f7516c63ad96dd0b6116de2dc85b7189a31dc2de8c6c96c309f479880831d652d06b208c7d0b96395a54cd67716c1292654c8a48849309245a04c3b8e86384a2dcc5b91875305e40d8cd68dcb276c60b440d8dca10320f7c0a503dd024e4ed809295570d5c00a4a758046019c55549f58046019c4fa4a698046019c53a4a398046019c51c48098046019c53446479012191a544c64f1cf51c9e1028a88873f1984393437b81020e7a14ac37b05292fd67078e0c80b31fec02c4a99869634aa27fca9919e505760d4815d02c613fa0f3c1e717e93b361138d5e9d37594c11887f913352bf615d8afc9a1b1fac6864cf799ee1e043c293f693331db44cc4dfd8fd653d26e7c2e9018e08f26c8cafb012e0e022a7c52f0a9d334e58d82c31be930eec018dfc897b30ec25e84a51c3130ee6fb84b11b9d285e50b8d949837364461b473799a630ec62144a38946306a087c737021e3a6a763c2c32fa53ae69bf877d27053a8e9f9877d27dd3a6e0648993287536d626d89c299a716fc2ea8db49447334c2958a2299a7155c2ac87eb2e9530ee2de8c3a96972d2c016803320f12d2e87c802f20c90d561aa8b4b19a539f61618c369b8308a46e049918452264273bc9910479398e10b841b1ea9065e12e80148317065c0c589fa8d631ac424d4d67ae12158a328cd670ca2479c32791e29cc33bf40bc8ea29c5f38bc2c385a117d20ae45c34e5b8e66155a72ac0c9093139464d991ac9c974a7c4d991a89c9309c42664e4580a26272716d79f1c4716042c18bd69c2b027c4b08cd88b9f173c94f449581920d2424a4e13804651941a44da383fe5474b178218904b014457b43d987b220926c9cda31b25381e370834e99eb43bcb74911698eb14fc63a84fe95eb33d457a46e1aa7e1b84c75862b2e713816bf5986a9c03072430b4dfd9be616fc7254c7598ea15226f7c09f13192a062f78a36942712645098a8097f72fecb814aeb968a2d242bb8aea899b13341534dc1854a26421f6ce4107d9153e397854e9b6728ec2b142a3842a02e410382a3045209c40854db181422e860538028800f085405c800694e329c45d04da79a9e51441a74da399fa0ae46f74d9db0723952370d53f31d61b84c5c82a69b1b3634aa992c29b1b6224844845f211d)) (q (ReplayFast.packedGroup 6 0x7f47c98f8f07d61aa415092f7082e21b4438886f10d224ec41598690d821a4c22c878b100a1d7c98f892d2b623c3c3928501226a03e42c396d0882f46fc992865900de4884120820c854319644f68156813701bc910828f24b20a348df93250cb254d497b815710e224ec074827f184a4c2cb8384550dda0aec26c96f704fe5342037c7fd264649ec03786f3264901be992809b007a01bc0698f94813746fc93d87fd2646093c32992f7110e21c449d9707083a4c2c98087fd2646109c111931480df1ff4991927b264a013c10a91bf1f263e3c00a825725ca105c03790a301d22bda037c6f3049e194c0178ef500a65c2c311896910ea21c43c187770d4a1a9c41e88970fce026c709888f00de0a8220bc7fd26464c5420b84212601105e12b87fd264649ec99286f3009e46fc12786530d0a105ca30975d069d1ff612d80148f9f166c5be47a78ef64bda311d71b12d221bc31197168f2f1e441c48d7c8cef1c6c38e931880cb22b44dd806484eb17bc1318561135a029c1db88ad014257a400a89952ab60bfc54194990eaa1d3c4b38dfb01b20a0c12f804f069e09d46994561aab636a2268c49d094e632ca0f437b89a22474332875706f513461db828b076e62b4ad84263876e098c3e89805033e1344a4d98ad115a556c18297e70142029c2b04263b00a098c33086990cee028405386792ab62632350ca13295113463f586a086f7029c202426380ce556c1bd84d1076e098a1bdc7a706f617be2f7981e86f71b7440c87fd076e22b43e887cf135a19843cb837b0cf22a0c24d47a79032019c1db87a7190a2a6c14580a7032a062450047a7833e24723bad8e71776457422c91568dd717fc2fe8ddc8cdf233c1fd460584be0052071c0ff01c515d601796e12ba513de11f801489eb18143c296be825b04b44ca8c3289bb00547ca825e899f1ba444f8b7d055511e630a8617103e134a038c45100e2134a228cbe3099d107e18f82152c5d0dce02e801486e30f0c1e3833a866b00ac5334255945a56da05dc2b92f5a02ea11acd9f0cde3a120fac65d041a21cc4a887472d861c6c98641b1aa020a12060c2171366226a046d27d1366468202cc1b1002a096c033808d00b2133cb1780ed01ca03a43bd8a5d1246017402f825d310e0a1411a81f50906022c5be970500523fd43ba80c083eb11dc06983e5043207d211ac01504b6019c0468059099e58bc07481b108ee1dec12e80d3058a506c6bc825503eb4a2c93e91a1210a4a0401b944a8363005412d8067011a0164267962f01d21dec4d5825d0d120a140d881f51dd235e45d9823483eb58bc1f287ed04325a4432183708363022c3d640c1872e317202cc77b002a097406080592d06107a02cc0c10ef6019c52e89ab011a005412d805d00be0974b1780c503ea56e4638821905a23a9c02c8255078638540d84059b13213d4073809f1e4601647a8425580ce364c2c089cc83eb126410c82548183023400a825b00be097434480c12c5e0314c6581f5306a12643fc86cb0fda0864b48837313360cd404097d086e7019c2aa8d57149613741c041f58182632c062801504b658bc0338a5d1356023402e825d0d1256e47748235078606c40fa94a712fe1fb40a082d11fea527211ac0670aaa355c52583810b0211e42e584ff219e1b4c15c8eb081831dec0338a5d1356023400a825b00ba017c12e9683018208d433086990cee35e41b9845101c2039c4bf827f2e5a2a7a228d7d1151e2f046ab4373802a017c6f78284846b005402e823f046a0a1407080e7295235e4142897f15c6027c05282831aae0ecc4eb85f713c215d43fb8d0c846b08d40d88a8f06e3609c6ab4235802a017407080e712fe09fcb96810706010306033892330b2137cb2e826f0ff21fb4c12899b2d22355c63f827f186502360338a5d124626ac06084c92d061dec00a825d04b608d41b98661310e039426480e903ee005402e805f08a202341e498591c8200a2046c01507c603a414284c901ca621c228808d03ee192c389823f06e228747208a7b14620c242af8501130e123c51085ed0a5e0834178886d10e621e44a887472d861c6c90e822525f5023631584c90e260394074849d00ce357c69c894704e2023437584f70fd61a1c77385b30f4e355c5258a210d920ae427f47a780ce506c38444f7994607dc4c296790f4e2742228c2850e26005402e805f0ac6357c228954d0fd61fa4551940c88a3328c00a805d00be2ecc1d985f509ee11442ab44f783ee017c08684fd0bc204cc6ac4373818213240748285310e019c52e8923135607dc34c97c309ee1fa41b986870c622efa27bc0670d3219dc49180c101ca005412d86e52f861324389823514ba26acb41877b01d209741f1805d00be08fc27b89d10fe2322a4e8c0e900ce200430789870e1327342c39819177113de0338a5d124607dc50e88011036183c551898718ea13dc50c89d10e1128761e382171de2367c20d8e8090730ec42fa4099805e20e404c45f190161f02060c5f101820a122f8c09f002a019c2f88a5d128d17c60fb85f10c29275e0338ba523c2292c25a89d7141b4e949cb84592741275e443886d10f21a7c9e2926d1c3e296c670469f88d6390a2f8c69f2c0a03840fb801504ba019c4fc8107060617c44e8c661141917c633080e103ee27e43bd801504ba) (q (ReplayFast.packedGroup 6 0x2436439895110ea00cc38d85990c4518a62278b3f08ca4f74b6093e30a564f6438d853922da14048f980330c510fc61f884691c4d0fc61f890d88e7301e4692469f8cb21ce232bc6572e0d1916230869e89db004c27642af8c8a0aba3ccc07912190de640d8798866b0fdc19a416582ca0de20f5cb090c1607aa0f0c1e1180524b60ca80791421191e2fd86468c6f00646e74495807212521bec07906f9043e104810e855f18dc15747a5840e2a5a0b6c16d0f4a2e223e4c3571c111e663cc87c8923b029448e49018b9a2624a42892104c221647278284900b1b7422847e7877e20143b187e6919f1144386488f83b607740ef8ab890ff0164302487b8186259a417c55b0ab21a0420a47f7884e454a339c673102a202c6fb46739b2a201c6cc4237851608dc142461986062cb4a9d44fd9e46166c31e818d09fa51f4086445f88be18622e2c0e9060111ce240962888bf11cc8c4845f20d6171433987cd81d21e9e01e95d88ed7598cc8796010809117e22f85c5a2f610ac8c4445fa1fe00bc8c4865323161714b8d886d10ea21c446b883d1276117c8b4842323111ce622e80732e3628d4354845d0aea170469040039272250446b8877000624a22e2d1890b8a43fa30cc61922c519ce21191688c3311cc21491888b8b093c89344738ef6458c239842522f511ce239877b22c511ce02c8c83047e096c12e90ff224e441c8a3815710da21e47df963908e645a4024867319c20894745828d06120c2c8888001165a2a92239cc8321fe449c12d910702ae21b446b805900a20b14b418af722e211dc83584312315117e0c387b122e10fc622e93d287bb075c3ff849a86b3207c1f8430195ee5be4025804d03210ac649b89510e810abe3b5873880ab353c5d38055055d050e61c8a6d1b4104ce0a1832e82130d641ee8108820730fc7638ad081835bdcb7e8b5880f3040c15880c10f4e085c0ea83c50fe2072c1e387fb0786185c0cf98110ab610a41ae8563130a274c03c41038f4e04cc158808f02060c02158c19d0172085417b84730c0903060ea87fb01826044c2340c1811e1e9c08182170266226c01b80c11ee23d2c7b3871d105e3db2060c0c1011e1e9c44d845f033a18641e483c30562067405c821505ee170e12f847380b25be222fc27f01721e9c10b815710da220c01b84f7011e040c09990491f0e3d0c147904505ee1aac7d282690616002c43d40c18266030430c8fb720921fc43fb87cd07920f0c22f8af50f6a411222fc0a51f6e1fc43fb87cd078a0f0c5b340c18fe204cc3fb87cd011e1e9c44d84f7042e18641e483c310fe030422f8d9d014a1754639445f8f4e085c060846b08be0f0c1e4861909ee023c44d87f102661fdc3e683c70b8a172c2e18d09025e2a646168c23188611cc63d40c18f4e085c27b808f0a2e030243fcb4515ea17162e285c913651e9e3f881cb193a00fc20081d50ff614ccc2346198ffe1fc43858015047e019c099808f2a6a085c44d8cdd110e21b4438888312761e9c43f85b30c3121fe03386ed017221fcb8390451eda143c03f89711e8d21fe05c9011200e3d64287806d00fe3cf414795548f4f203cb82819d05051866047889b042e221c438893b10e625440998cdd0206019c376861920ae3e34b8089e501821edc2298fbd202206744074619ae0e11ac3629469202a5c147a444d185f63d32099c015026614d429d81cb0fe2185c0ea87fb308d04ce17d84d1033e00fc09987a71f7d134601f84d101d2018c6a98275017208543fd825f0cc21862268c7ff0fe21c3c2684619adba359a268d43510fe072c3f88619042e223c80e941f09a21e9e02c87a6911f117c235902690ff072c3f8861930bd1e9e07380e10e8a360c302478995ee1e0e02786048eff01ccaf34765912a596a2cec59d03aa2ef2085c2092e0a022c085475f90fe4d6c64690a88e4b175456a46a78292283a352d5f31301188e38d8f74870b1a94311838509ce2ee2311cbab09cf139c2c18cfe89cf0e0c273862316e51a966ae94f08c4715f46628cb08a7f0c143aa896689cf139c6178c3689cf0e2c4d04497ac52603220bd62904050fae480853e82eb1dfc2ab409b84ae0052037cbb124c60164215926480a7146c0bd811e80130c241a8400180124c8c000842b262900263d38001084a4c52000d27b00de48848df8241264a0004985800910da055cb8d92f7214654d40c38788801300049858053237e4c9432c806f24420904441887911f2338498081872db2120497b9259006e1aacaba82692146002400594b5092e162c0ba86250a96139c98d859b263e145c63e400180a646fc992806f2442090404d90a30002115497b953500824c8c1f5886d10e221e444b90511c260114b9543eba64a000422a92f708b24c7c8df865900de488412095d11e1e44d2000c09b2146014c8df93250cb201bc910824107d6055c10792f7000254d4991986928ce41421f5c09b2146014c0379221237e0904436887919c22264980409ba64a46fc32c806f24420904017971b10da21d443888d7107a24ec3d84053a37e4c9432c806f2442090404d90a300a65c6c43a8871107a24ec1f5930b149a277a1f5c06f24420a3c92c96d926021d9420d92f6813701bc910828f24b2026c985827f1849026e992809b26461bcc03792210cda0a5c8df86590482) (ReplayFast.packedGroup 6 0x18cc4f884ed069102d63f895f880eb007c1e183c90ffe1fc43878dbc808f582c00e401f81723b8400f82450169007e0238f4d03423dc417c81a11ee2007477081a500ea3dac32980fb1d5a011c7a682ef1e9603dc7a7801f0afe3e14614817b0369007e7a781a11ee2007477080fb1d5a011c7a682ef1e9600cc03a8f6b125221d4426865301ee046c029801f036b3d9cb608e72834b03ec0238f4d03423dc400e83c5039607441e1821705f23d3c0da81a50eae54b210bcee103423dc400e86651ed6108c2158f551ebe061ca2483ff1eb23db4739869f1ecd06860238f4d078e0f0c0d096f11ed5068677080fb1d5a197401980b9048a24a4439890d12a23d8c78b95c51e9503ee0d080fb1ee1068602384d081f73b8403c80fb1ed639cc0238f4d05da3d2c00e871d0efa279c28c8f0f1ecd03ee523801c808f011c05acf6b00eb1dec00e404781721a2419c821504be0dc200ecd05003a0a2c0478718803f1534756401d843e007403a80b500b20f241e180c1079201641e184370dda0f241e28047011e0a14b8180590046085c01881d1047e1a5c1d9801f0342140407d85b1107106864d988371e0903ee05c852507da0a8476085292029007e023821701720f241e1856d183239840ab865f136621c4280893b003e5b7407d83ed0ba651b480340fb8172055ca3d83ec816b0074023808f042e0f141e49711046901d600e8075008e085c047882c80eb007475682171dc216d4b74401d843e01d47b68217043e01d4770865f09ee01e47398031041e21c449d887511a620f443688d702260e0c1e283c9078611bc1f3801d1e665c0c7ac85750d3e02d403989df0cae1aa421c8431100e077423f84ad11421cfc6b1401d8cbe00c4107887511a60f9c2378871127620f443688832e1613f400e4075842e01e403a85b313720bf417880fb11363c2477189e31e0901d603c805905e2085c1e383c907860bdc14b81a100ea2b920d0c29705ee0bc403c8217034201d603a846f04cd01d605c80751ce9068605c821705e201e414b82d302ae21cc4a8886d10f20bf427b81d503961fec11283cf1cea3a7c74782411d0206844f286792d063c443d495f719350f3e10b87ff0fe211bc3878d9f058a3fda169c217113611bc782429785ee0bf417880b9078e03ec7848ee31dca0c2c3c08d4481f70bdc17e84f705e2085c05c8157136621cc457857d0a3a15ec07d424180f2085c28e8e9e843f087c05c821505ee097c1b88fa8843f02e410b8f6b1e02055c436889d1da21de4018808f07620ecc10f90531b6e5cea10fc0b91ed63c041208e65042a0f1c1e1873b05e60be47c5825f1f5203dc18582d3043e0b546068c8919220a5c38f8179079e5f123bcc7191d29099e05c82671f191c6603c804689fb077423794692aea538c00e883b0ba6201c013885b2cd50fb682b973b1da90f5e40a83d68337459c0bc90ca82bf02940af8bf2823b587c08e418d833602042cd8f2309fa063431e83ec855f0abc3244711876a0af457f94928ddf077c43e4607a7ae4fe422e90dc8b6b147c10b454d82ee3d3a27dc7b723050fa61f486068817172c62f4343928a52b44528342853f1b4c14f426984d210a488b426989ee102c89290ef04d244842119119030e446c34f87cd20b909a6b058269081710ac88e42698cca117c295911f0e361df4280864b0e8e43bc8928ead12ba21dcb8d85c520b9001683d8101000a436423290e304d2437c1f8c9d90a56101400880130b6909a600290d908ca438c4c282691302419a134c00521b2119478790e2816f1964a2c8902800b040405b9067030e4324134943521d23c3432c85010a7214cc87190df0f661c6c388895312ba23e443b84e3000a51aa134c54b0a9a437c29984fb0c5e648a05bd60b0202061c864849d0cb23a4c74b85010daa43a44ac886d10e621c4441882912a224ec1f890df0a56438c3d994530c42189c31287190e2e1e043bc86c1215e4254377892f11ea02dc3e9840a816f10b423b95772bbe1c4c05b826921051f4e024801504ae4202205c56f08150fc632c890c8203040422a845d071a42f43e983f10cb225c4787906692e325c44c2c3ff21d125c64ac890d0a6e437a1c6c10108aa0e3422793a30fa603a410b8300871b040422787d32d8225c49fb83f10cb256c429c852b22ee0e349f449718fa625c4b6090530b8925c63e983f112e2582c295898101d240cc18049818cb20e324b8c7d31e1e3b442e247d38202115422c93af2c16040422c845d21c611549d7844f27de03a43d396f915ee01a4038804b0fa6126c10c92ce8df721d4426970f023d00263c0800887e3040422c92070202113c8fe810108ba41ec78085c4820347cc1f8810121a211c49ee86fb07fe43449a893e30f02582c280852b13ce1c6c9ec43f1820232fc1f847118a0e619a1f8c10121a21bec23893dd22da47cc32c83f127b214de295960a87e3582c29b93e3071b24344ac410182020e349cd846b27ba402c180410187e203a49e940e38202038ca32438d87e24f4c1c6916d0c5356c4074812f2df10e368f995b1071a18a49ee81710e225abc9f147118a021ecc4ac887510e621344a8811f0b0e1882314c1712d8214ac0d193e327b24dec3da8eb723e50e361f8838d27a50fc659f849d07e218a4ad8439387261c4249bc52b2b61)))) (q (q (ReplayFast.packedGroup 6 0x207c36f89db1412192412d809282771a5c1ac406b8e160964700806a822f054400a82451c5a131c08b8227012604ea0c2c3571d9904ee12280150b26074c4ed82d30d2e266208bc11702a238b426380c704fa0e1400f8d57030a2d5c55d8bb9138e272c5cc8bab17960eec40897cd02a6180405989f3118e23040e188ab10ba250c09d8fbb011e024404a8827109260145d58bd906c204820c2c587022f054471684c7048a09f4063801f1b2e35b46288b1b02b237341dd81530c0202cc08b85711bc606146a2813710c6070c42c88c71f765d1c04798051bf1061600a82450ee6061208bc0c7002a09144ed8339143e585cada896b04e6045a0c2c3572b69054612286df0e1e207c716414f87460352096c2270126276c36f8269048e045e34b876c81af077c5dc40c7848a0604122801506b6031a06ac0c313b60612055cd43062a37d2009c01d01ae035412280ab018600540c0811704c209bc1c2812d0026006c4fc810705fe0c0c13f83b301de19cc02c825f045639ec0f283d3117e22c42c182e10a8e053c2008124829f1d443ac887a825b09c44ed8946822f007400a80ab048a030c4ed955d054e08a40a7812d13f2045a0a7c2450156557437080d713b61b8cc1296c5050a03a4615412d86063cac08bc97f0509035e12280ab002a035c1f181f71aae045606189db2c2e089c08a40d7848a02ac061801513b6035cb0b822712be04565718271128d035e06b80ab048a06042c183aa81af02ac122824917a62f5425f80d50156091406b84df2cba0984137867514ed035e1e58015048a089c6ab40d5975202ae0558015048a031e40e96192faa572c1d294232cfa565ca3298b68157091400a80ab018e1e245d940c7876260c45d985a315ee0ec44ed8a850ff26094491812d2e6102ae05587bb015f161c58d40ab8f76031c6ca80d5015e0cf405540d5802a091476689a8818f1eec1618e7a815f34a41618d42815702ac056c7bb0b0e37d2055c2c31a520b0c3dd8137077e290417381e3002a08fc12280ab029e045c08a80c71ab6054c06b826104e2583405680af116a22dc4538151038502beae198051b3102b606a80ad015e26c48384151848a18043f1841f1b15035e0a981e3048a54fc50b8d8b0c0202cc41988412a72035a055c7bb026e0efc17381e3048a214442988a51162054405580c7873609bc06382ec815704dc1df824509ce356c0a982a1106a02acad982ad0fb6567a150c2450c021f7c1508d8a82a31fd43748d8b0c0202cc41a815102a662046ad42edac1a0a12173cc4f1cfa2b4a094c1f30bd6542c0948ba103590b866b58c4d2b8637ca169c359119d0ad60108e488567130c2548b0e801b264400642a1a90254fa14bc39b0d4909f6c188244849306045dc4245848a092413e8e3d0492019c1228cef162e32bc1598cfc84fb09f414b8b790b0a09240338b8305662aea14bc24900ce2c6c65982b31a0109f6122824910425f941d28244849309141248cef2a450926124824519de0dda124c245074a092415d824529a22fda124c29704fa09241509523056a5e4467e42a1852e09f41249793195d0a5e677824484fb5a64122424997aa2e0c15a8b7083af0074456873901c2039c0eb42458e12019c1248245177109de1cd828b0b4609dc324875105c25a04acb83048493019c122824884d3557c123426780ce0ecc54598050b46098cb06424997060adc55d42459cf6161c1224247803a2064793870a848b607458d42418ae233e211ac269224508ce3868b24842f5c0c35841ed8a3a147c22f41d58c8a4f5422993f0818307548a980c1042e45220eac1d50846452a0eac0c1229207b43d340c183aa1ff48809155222a03048a986f3083a452c8798157054221b48a6888310f2092421391092db2453a112c88310f20922060d115018209740ff822481830304112c41b229503068809115226e091c879815710da21e4112974d0cf229bc88a90f303da4554141828b0b462d3411986b7229a115415086ed018108ce456864904fa1e7c1734225a2020a34b178ce12d06452a10fceed10d907b60f69149310e01643fb914e842f198ca24828a83db0074456828b013e038400a80e72d5e075e119894683ab10a48a9418584de0aac15382290fea38444cb837e82ab17043c7815503be231c460885d117a250c33581852ae2165c2f880f90ce107461d187ca83972cc459786bd162106d611484cc834b168cb06828a834306846098b9d067e16820d0ccdb17d505ee32c865325a9046ea579562817304049da40b5900a136203cc7b30c4101d643989510c45011e5248b0b17c1007e44794bf16a9007600f8075003a1ffc0eb87a7008e01e4a24837d2df218b426984d90762122ca4e849a808f007400f87a700ea1ffc3f8804707ba1dec38584d2808f0f141e49710803f019c03a849d003e011c0ea83c50fe21fec02c80e901725d8c5f88ba9300a0a14b2885b71936098481f90450de602d205cc075003a03a402c83c30792007c02381d50fe2072c3fd80b90aba046c30b96c70bba18b42af844502f6108c080904c82f73f8c7fb845d1d01046e2288074817307b400e40b5aeca5dec46f4075802a011c0eb81cb0ff602d403a805d01de016405c8dbb2042108c7f397d91ce203ee276897e8173007401e87ff03ae1fec24c943b2892) (q (ReplayFast.packedGroup 6 0xf1e2148e96878b141c7e743c38e2a64121ddc65d12190ebe43a83ab9232176a1d1c877123506360c69058873f11443ca860f03a506360c68f0a87331154c81418d831a3a841cc8fe108de0eaa1ccc58d0ef641541cf8399202d0e7e0c68ea108ba0eaa0c6c18d1fc20e7c80b83a3209611641d543a3803a16320c6c0390b1a03a401183f70746405c0408c3b075611ac825850f031a117c81e82650a2621b447c84e08757004c7b943a38c0217f43548455086623a443b8264873f1634a9a90550733061c2118ffc86ff1ecc28c89e486fb04049fa41a982c20e640d4412d825a0c0a1bac1e931790da640f870a86cf0a5c141435d961a18fc14680ae862b171c38742e1874a0c1a06ac7a506b902be00a837106ce0f2c057838301aa030c5d48b030516027c0eb82a38eaa1d3c4b34227930e004a057c37101860d9c0338369175202bc4cf84a1076619d410a828b01460c540fb881b05c20a8c113853e862b0f2c0d08d852412617cc2888c7124e0dd41be8d4b062a38aa1bec58508161d321bacbe716b6172c3a640af86ce0dc45d480af06d2019c6ec837506ef5de45f44375879606841ba8bed16b62eb435e8ca686eb0794c2888c11286161c6b98c5f0e4a38ca1b8cd070b0e2e1a1b5c80716d90d9e5a8836686d301640ad43679b4a060468343619022252c377419b83364f2a1a4c77b009e097a18bc31722fa117a19fc7832c790cc65428062803b00742e2418d803a0632071c01d01c50c7e00e874a863700742cf4319803a1a9a180c01d0601062e00e818a85db00745074175803a05d2173c01d0a9d0b8600e874485a7007472d42b5803a2d82156c01d1869064600e8190854300747204107803a041a14bc01d160909f600e8c6084df00743064269803a3ca2124c01d1c8d091e00e8bbc848b007453d4227803a29fa0ecc01d199d074e00e867c830b00741cf417f803a30120b3c01d075d056600e8cd882a30074397414f803a28220a2c01d140d04f600e8608827700747fa4135803a27fa096c01d0e61043600e810c824700744c54119803a27ea08bc01d13f1045600e880081b300740ec40c7aca213a4c4540ad803a062476281950c0502ae0f180dc80230044c0040938e720052009c0c71d66091404986df00262a140338af71765024e06380131752334c2c387ba80d7004415a40618ca635ba009c0ad002602ac0358067018e024c339824501b2045c1de811903b6054c08a8d291a8e3514b378d3d0f2201842ff8761118e22fc0e196bd116258c208ac0ad018e01ac03380930156004c06c81170232076c3398015048a2e6c11384df0d96048c45888b3117e04b46cb83d30672257c08a412d877a04b46cc8d8b1b1e1e443008761126104b61a597cc824701ac1228015044e137c3fc965d04c2045c0638067012602ac00980ad01b204640a98367059a0d5c19841198ce600541228c4f186e314c6138c51189207945cd834b2f9a17fc3b08c452d0a22fa08bc0d9015a01ac00a8245022e089cb2e826f1ada15cc6b44117802601ac00a8245015e348a06cc01300d6005412280d9015e005412281851a45036609680c7015a036400980ab00d6019c0498673002a091408b8c3703ca0f4c61388bf044e048c45883692cb9045e09680c7015a036400980ab00d6045c08c412d8026024c00a8245030a351a08cc013018e005412281851a51045e0a98015048a5d1c46388bf10ba22c41b595c304c254fcaae965d0ff21fb437382271a8a34ec2c28d41135e34fc6da814481b3005412283391d9a287a056c01300d6019c06380930ce600541228b5717aa2ee45cc8bd907762e6c1138bcb2cba056430086d104c209bc5d587912b8622c445988bf12625d1c3b083391d9a2f3a009c0c700d6004c5ab80d701262f645dc8067015619cc00a8245015e2eac0ac806717aa0c243b18bdd015a22fcc2840af87360352056c8b1048a570c130953f2aba2f2c36597de8027031c73d8013015701ac0638015048a0e0c06a838480270cf40f2806b00ce031c0498673048a0f4c45f88b100265974130826f0b0e31446fc95c31ad9004e19e806b026e019c06380930ce607941e988c3114e23044a188c710ba22fc10a831506320c7c6288df9059a1f8453582450186019c00a828d052e35b43238df103ee095c009409380d6031c00a824513b6053c1c280930766267c250828b04c20854114808f12fe02ac5ab8c37062a3142055c3091aae019c12280ab17aa2ee40ac8bab01ae61443b181531186231c45f80ad114e21744588135027a0c6c0bf9585179e0b340898bd109e6059a055c3091aae019c0ed81371cf60c540558d6d02a602b2055d851015502b646188bf114e22c4a88831e8127031c122801500d6053c1c283b309420a2c113808f1aae348c6138d29173235140a981df2f9a231c42e8fbb02fe16cc08c80d91a7501ae063806b0f76024c05682c3015d02b606380ac8127031c0358e7b0f7501ae00a824513b61b7c13e8151022e16cc0358227025a164c049948f17f6073c0e9815b003a1a5434b870713d61db41ba8d4880d70054716881f048a045c2d986df00d600547168359003a0054716813b103e091413e86df13b61a541238249050a09cc324873106062a14b1e4249803a0914a7994652b2e36e2123c01d1c5a091400a86950276) (ReplayFast.packedGroup 6 0x20465583ce848706441e18f070852413c3fe819708363cbc7d68ff904860b144d9845320250f0e0c6819107a60f0c2148913006e235c1cc841b1e063bcc1628eee878b063405b81051d22148c1e283fb806e39b21d1c3a307f603a40c843fb820a01641e343ef9e2a06321e1c65b07850f4e2359036878b063432d81051d3a3a441e1c46b0cde40da1d1c191020a03a473f4077810201fc03b43a192b23baa1c9c067015e0a3468140b7832200740c88105031a3a7473f80b71cd200d429482131d0e064e21481931d2d094e1c98e6c84270e644719756816f04147368105031a14742148e97016e3a3474e8655032e39e43c08213119a234446b895107321d1c1e18e86842704140c680370a3a10a474b8e9d03225d5c743819388360b1474140b7806e041474e818d0a2202da0c8c18d0322064c28e8816832704143b381910a0256c20c8c193020a1d9c0c68191102e084c2c78f9d120621dcad8853910be25643b44213832604143b38191126e205a0c8c193031a1a4432a81050ece1da401b819107f6235443b821283230e8c2c7830108aa19fc79186410c6a166ca5a83a1018a627c0c88252874700dc05b425388aa19fc0408c3b01c2039c00a810d128d064e0c686910f7a11fc0c9881708d640dc48b88d1142a1da20c9c7bd08fe1a440c681050ece01040c9885f080217f4a24862b0c5a198c3ea876904a611641c9867f0b1e527427484231e221352129c7b3206e24644ad872c83271ef423f8691031a1ecc32a960b0a66163c1f78f9c820b04140c6869103261ef43b485190745064e082818d0d221da40c988170a3a00c432a846f21a60fea0c9c1930b1e0fc433f82530ed1064e2838f9d120621dca378768820b06342228193006211bca7b810509a1086e30085fd1b8e106c2408fec820b04140c9818d088a195423783d304360f141fe8ec30062195423783fb11aa21dc1e98429201a106c7f2803b00b262cc779823f110d0ff62fe859b083e374c240852f08363afa1e2c0310caa11bc1fd88d1122e10dc46a887728de3bfa10dc18d088a04140c980310caa11bc1fd88d1122e10dc46a887712b23bfc0c68445020a064c10d87b50caa11bc1e983c500263d6a1e2c7e50bfa06dc0e087d90bf6166c20f8dd31bce183c2f584c70992312c6f48b15073a32b4214801303761f9475597d51d65086e018865508de0fec46a887712b2234448b84370bfa17ec10d8eff0b36374c6f685e91bcd086e018865508de0fec46a887712b20f4c7794193832613f40828445031a14dc108821b1d4a3b3c1d1c4371406246a10dc18d088a04141e284fd032614dc108821b0746061c7f784230ef641021d1c105088a06342ff85fb0f6611c421b891b122e21dc49e8959280e3b7c5be850f06f213ca10dcef320123b0c21b83a312b108462998f0c832713f41e28105088a06340c990051f3a240c47e8877122a10dc8048f0f1d862564779419389fa0f140828445031a17fc2fd818708660844b05821b08a210fc0c98ddf08e20ff47f78543148e14921fec5ff0bf617942f18512832711440b4960b032605d41fe8a3a8437061c10d96790fd63b9a10dc379020a1114047818d043623c2292c4232081086e2ff84c70992086c2928b1316761af459b45258fca06dc0e087d90bfe14946f28dd11bc21ecc2ee839d20623bfc361971a8a4b025c63586bd18cd086e2f081f31a5a518a108c6010bfa17fc2fd82110dd638d470184c7099238dc59986bd012e38e41bd8c6284232df40c386010bfa2d0c1088bdb0bfa061c5a1821b011e131c26485251e1e15640e68be517a22b0c3e2809716bd14963f285fd036e07043ec90311dfe3e745fc8ac312060e74c8c421b88e22f42108c2111e82086ca038a3d086d084638d8f9d120621dc2ac8557038e1fac3b786171e1e14947528ebf005e0844b8d84a11d6a08fcb718ea88a4b3e74481887712b23bbc211877b1e05086e10d90311fda3c3c2508ecb0aae3c940a6876f1e3e3e8a219c8e111ba21dc49a89171f3a10dc219903112b23c3c76545139c7e319435e80971c76019c59a450f9bb613a46f244f389e6375227ec18d1dd6111408283c51f8e102c27e8fcf08e23f4c04787cf050913f601780b7816e3e721e2c105031a111422e83c5081513ce2fe85ff0bf6377c2748de6878b180421888e7126a3e744748877078a51bc29b8efa878b1174300843111ce245c81b8eff04a7180427e4105831a140423f81050a3a64ec7868fd2820b1404222818d078a14742798f0f020a143c7e3859b320a094c357873302ce183c51b450f8c023bac27ec431140623a2279c5010a3a1484273d60b1d750f16273851d0789139e280960a89a3004c7b244cd8bfe17ec6ef44a18c0217fc57c449988ba11bc7e3447f8a3206321eec0730c0217f422d98fb07b911162228fdd094212647fc8423209e198c23f44a1831a148428c8ed71e1e411a24cc4451fba061c809818d08fe198c8278f070bae21b446b88f9086a3e7422d90392c1614ac823447f888a5b1c7ee4445831a196c28e842907a6413c809843988360b147fc443788e240da219cef31dfe0fc477d441f8c0217f42ff8dc51b8e13a46e140779e7601dc7e3440b80263d4a1f6c01310610f762fe85fb08b663f21e9c457086a238c71843cf88363fba1e4c41b1d05))) (q (ReplayFast.packedGroup 6 0x375a0dbc21b0502177c2ee81ab032a0e642d9813501be02dc39d81bb0fbe18040db81c10fb23b0c167901308de004c6238dc31bb605dc26384c90f7e072c80c89788503037c09a828105cf086c1cc813503761f9430085fd036e07043ec80131b8e131c2648de9162a10a442342cf835604d428f8ec28437086c2fd979e84370e6410d845084a7037c0dd87e502f205dc7f783331d55086e1cc813501be115c237901309020f0a0d5c1ab0436037c14081348437086c2fd8f6104a6086c0d580b70bfe17ec29d8535055a16a42d587f3039a59446ef4253843606ac05b85fd0bf6094c29d82ad1bcd094e2fe85fb0436389409a83f91bcd086e0d58399026a02dc2fe821b0a7614d47ff82ad059e131c759801304a62f443758de928a20e8c19e8d3e84a717fcab485a9018e1fa41298de0859f06ac05b821b0a760ab430085ff059e031c6e242cf835602dc10d853b055a18042fe8dc6855b04d406f845708da402210dc1ab026a037c10d828188ae11bc809421b8732180410d84c9179615f46e1421b84360a042f082ce850306ac16782812a29086e2fe82e6835717f40d5839d04360b9c15680b7073e0bf4a38439f84360ab41cc83af09920b3e6a9963c855b06ac1ce985f043706ac1ce8399016e17f42fd853504360ab4167839f0902155c2ac87f3039a16b46f3439f873206ac1ce80b70a6a086c15682cf073d0e8e0dd87e5036e10a431c42cf8c0217f416784811b8e031e77387eb018d0b3e2ab8dfd0ab10ab609a81bb0fca17fc2668fff002637843758d8f29ae094c3f494631bc63c6c1c282ce84a73ffc2ff8d8f002606ec3f295491e360e142148eaa843706ac1ce85ff0bf6094c6ef881f0435094e0d5839d073218042fe8253098e207c7738dc684a7019c01180b70a6a06ac1ce83990c0217f42fd8dc91bce120421e875902e9086e033839901be18042ff84c72a92094a0d5c399016e14ec0d583af090612041d183c501be04d423783990c1e02dc6ec850504363fb42ef8333055a40d21e2c399075e120409a83c388363fe21d1c0b70a7604d41d18399075e120405b81ab0a7604d406f83270fd61fcc17e88ad078611bcc2f43c38732120c09a80b70bfa17ec81c83ab0cc214142ce843d1c490ebe05b871305fa0a221d5c1350852413a1d1c5ff0bf6377c1fc8e1c873f18042fd8dc8873b04d406f846f08da411a1ccc0df026a1a4423783ec8667107409a432988521f520e9ceff07ba3bca09ac0b70daa04d20c8c45b0025031e3f480c6826b037c09a81911fa504d67ee80df03a60e741cf881700ce0ccc19480b7026a0e647eb41358cc21c1c09a869c873f037c775839d047e5c6c4368829102e09bc7e184a11e32096c1d04399902e09bc2118fc284df1204028839e83a7037c137839d102e1e5422884d30c1e005402e839903a63f0a137c0df04de0e7440b84811f860e6621180591fad09be40b80df016e180426c826f0732140429d852d1d763f3c27088fb11fa236447284311f8e12047e18105884612840828fd68733037c1cc83a3073b3f1c24c8eeb0c0210c446b893911d221dc41f87e5036e07043ec86592e36277c1ce946c8747177c40b860f016e12042418fc3055a0e862118fd6873302dc2fa87c701be17f41738567093109be40b84d90c1e18442fe85ff29d617842f5826f1c3615f45f742e79ba615f45e8426f902e02dc0c28fd708463f0c2408487081e1224b1e849904de3aec6ec85091f9d094e62a8dc5012e2c820cac5e102c607cc0d3419388e2004a0c8cfdd08e2102a0c6d4351f8504163fe8f1881bf02dc06f8e69020a50d473f410588363a0c082818d1d21041673680df1cd202dc29d819108363a0c1fb80370209064628b8e910a0a3a3420d8e8301be39a405b819111d221dc3b382fb1cf239b479088871d2e08fc330867905ce1a6a0c6c51708523a5c1fd818c8323037c73480b70e56641474383991d39062639180fd1389037e06f8e87024e39fc0c9876681bf049c73f803501be14040c441278daa02da06fc1271cfe0f1c0938e7f006a037c748851b079206363b382c51d0e06261098e9c824f5b1405b40df816e037c1ff8e7e81bf147c06f8e7f006a0f24082ce7f0ece391430085fb1d3a084c743847309021a046ff87950c1e045206fc3ff016f02dcb058105024e3a7405b8191031a140406f8e8d0a563a440c48e87030e3a0c211877b1d2d037e082812701be39a40c685fd04a5037e08281271d3a02dc0c680df1d1a1c6c0ca85010a723e7474888f90f66254c3a08a471d2d065678680b6824f02dc02098ff016e0104200818d016e0654295812708461df41d080b70f9a06421d0c191031a17f42fd8fef1ff203a43d981891fca30ec31081710756256a093c127032202dca9a818d0bfa17ec8278ed320821ecc0c4900d01d230ec7818171075e25620cac1270a8600740c84127832218a405b40df842202de1d18023016e04140c685fd0bf6049c73f8fdd1fa61ecc1e181891f8e30ec0b880df0bb63aec48d88770741062622c98f881bf17f42fd8171031206542ed81191226235c47c80771f3a037c7e743c3824e02dc1f74127831a14740934243809a012c4964127878a0e8c01180b70486411c1e18ecf1dfe00dc10990090102203c0c48195024e048a1e1c0b7208e064401a82132012) (q (ReplayFast.packedGroup 6 0x53e0a781310d2e1a54033802317e2059c3fc897b0dba5eda0b3c14f0ef604d400486970d2a118c321870703b206c20a7c131146d04d60988a370d2e51240e0813100121a540338301020a5be457b81350a92013402580510e0e11440a7849b2a0212141b3413182ce019c180813082cf0024143879282a326049564131903e002403395492df21dec4d3412d825a15bc5a3412d94662cd415b8d0a822b416c87e845d21ed0346b67857111fd002612e8008815b161c47f4009815a00240338300801303441458285015a171c34b8695047e019c011980517660e6c2fb85f30b161dec08a831508a211dc004825b026204ac5fd8edd00c5002628081d90c925404351848f28362944591814d11fe29544368873001603e446b88af087604b42968619001217b2096c54505e64c1208ac0670d2a1a5c05685f70e0e433412d812c81a31dec05681510bba1404145839b1766207c18a8611050e0a1438985c70d2e1a5411f8067091e506c06882f305fa14b4528814d11fe295407c95ad1c5211bc85040d1891e140401185ed19ba1e04106887312a21d1c38a86490d6a09cc13c811501a20a840b78123033203620a8c28b07362eccc0280ad103e0c543088287050a171c34b869500ce008c0c285f504b61e742b1824702ce357c139827901a20c7c181803b063502b63bd80ac825b008c0e940ad84ba1a5c34a80670046054408280ad025a19241008067020a61ea056c1510072019c2e38695004606ac2b181b710321fbc06a86b9015906de34b8067030a5b7452781b68357019c0a881050d2e1a542a0872b035630eca808bc88357019c0a881050a0208fc3ba91e1174a053437d96b282a32a5438381ab130e1a5c34a82c502a2152410941518b8e019cb1e821b02a2354a10dc0672c7a062c1454105820a5be20a8c3eb02a206c2109ca950e0e171c34b80670046158c109863d04a1084e4c386970d2a06c2100c067103e5524b7c86bf130d04b62e3987b103e04b20eac28307625be20d5c1ab050907063f687050dba07020e9c27717f5072e02582968387498492f85152215070618a870f2fea286a0ddc1d5141906deb848af683571a5433089a7152a261c2e38707029e54020ceccb5002602320ccc55305a5065676397f0806300c43f3418f806253620c6c03103850626018883282af00c44994127806221aa07ec49d0465035613a85ef04c60edc76d8c3d024e03f448e94c92ab61d3c3aa875705f62a0c06a86e515d503561db80fd05f62a0c14182631db630f4093891d2992556c6de87550e9e0a8c06a4135826a4b1c63692d0826b04d494f8465254104d6230823a824f098c1db8a8b123a556c26c837b04c61a0a07ec37b2ab62a042b0955b30f5038e026963c816f1dfca2140ad8cc2053c3244077891a381a018c0ad016e0ca4018889900ed02b6018803900b2576403bc0ad016e147c03b803109aa03a42148ff30ffa3c740718f571dde1bec0ab40e380ee02dc2148ff3015a05340cb8f9a816f01dc01880b701c65abc7e140e3824e205c44c8030815b00c405b8135015a5abc75d40ad826a00c405680a1006201fc040803f016e5fac07e853d05ea0bf47e78fc71e763dec16b8fb2815b02dc0569435016e00c401f80fd1f9e0bd417d8f7b01c63e6207ec5353081038e40b818d006200fc07e87230312240c45182d50616038c66b8f18815b0634018819d115a02b20c6c077031a02da09ac077006204d475f8825026a217c0748030826b10a409a803100b203a43ea413580ee58f402884d50062516cb068105848658f206fc059183501de20d8077024e0e8203bc077024e3f743fe8f2f0942238443b82651e0d01de09380df00ee106c7e74077824e01dc20d881680ef016401880772df2016405b81051f7e50e2082c0592c7201640118031007202dc33084070f42098c17140778ffa016420d80b70a5a140401180310072049c2fe85fb1e323f4c25088dd11b6245c47280772c1a05c403885d90bb611643dc8fc71f66121414b8199031e04344dd89630489037e20d80b7026a140428484e7020a062406f4135883600c409a88fb11b2128409388171e3200e40748f94820b23ec46c841b016e50d40824135883613840c484230356065409a41ab80623aeca9a8ed2832b02dc29e82f51ef504d605b84e701bf0bd4a1a8f7a806300c420d8134806300c41cc8195043606ac09a80df04de3afc28f81bb0bba06dc6ec41bb826a00c41cc819504de037c17381b788de3fe20cac03103560e6409a81950852106c76982c51d7d065606f8135039611bc10d8399036e131c2648194836f06dc0d5813507ee18046e1841f0a81065606f8135039611bc10d81b700620e642698481032a06ec6ec419581be04d40e5846f04363ffc7598013035617fc3758de1032a094c62441bb9ffe3acc00981bb0bfa07043ec9545018e2f4469f8b15067a52320e5c3ab00620e6421c8134836f06ac0e58134806306ac09a8031036e072e28f85171d9d06de06f8031055a06dc21a88d7119a06ac09a8a1503a63a920dbc031055a06ac09a80df0bfa17ec8048ec3059e05e42ec891711a22854779403184360a042ef85dd0b6606ac09a80df036e115c00984290062147c757403181be04d422b801304360e6401880b70e761f943ef86010426370c6ed8201098e) (ReplayFast.packedGroup 6 0xc2446188c70c32229c0c6924f06420a6413640dfa3521974039911d002a08fc51f887312a200cc290877b258a1df4131862125221ed4963407381be13dc03991a9258a194c17d92c90efa0d9493b96c312ba21dc53e436581be4b1417d92c90efa4b1c27b807323520bc494887b51aea26fa17dd43501be1a0a039c0df0d061404021807325861464adf92c880e70d9496080df05f609348d483f1328618bcc84858b30224ad4963908f04425c6c0398a3486cb141ca1a92c885f70bec96085030a0e4b0c1ff92c885f7010c28082fb30824b2428c92c330222eca06fc3672582037c282850306de4a7a06fc367258246a40cb928301be4b2438d865d0f021d1c4ae803b00b21dec43b929f110e111c11f98b281bf0d9494f841b01be4aaa1b2c365258614ec330992286df5bac961436580b2291c94f8367258246a42d983650a150d9e1b38533176d0d9e02c8c1b088d0d960828d8c868b1e6439c4263925221cc4a896c305d649da0e3c7eb038e613a0c9d78d084a10ac99d4191928e038408340ff840a00f4027809d002a3c3ca1a823f04b65b1c315864b080218a4108850103265c9406980ed01ca045c4a382632a9a1fa43f68a531cee0a145be830905da064419583452d1e03fc9b74345841a21b444e8e6f150e1d4c9704263850a098c6e08da6867b09fc18343338cf6076207fc0ff0cba083443989510e8e5b0c38a871b25c60cac178863686530894436431597722f644e18bd0818f1774063430b8c6a18b40ec42f58ef6295c84a42e793d25c6a171c4690009069e76281a682a3054425b849f164e161c55e42d7896a127c16ace170b0e2f7a169d2c506fa004a167c10128010b16b63862b1e21076634e80090d31074e0ec81d2855b01046bf42a3802606ac50b8d51053612f458e429794e64f9c28393f2850331042518bdf094a2b1a13dcafb0986292a13bc0c10f6a13ea128d3810f664df208ed3f921ba5dfc009860714ca11c49f983f127da437401793f7125221d4426803d08023c3c280845f023a052c9ae411d8d121c3496493f90de64374b8d886d005e108c9e38051002a095c92382250cda49bc118856f0b02161c08e845f2c7a14e42fc8bfe823b43749fc971b10da23e443a8659005e23fc000811d27e614ac9f680f909c630a4313938312d20dbc5fd8606823b20f4426817908e20472121c039051508ce8d896e9254d08c61278410816f090c2f6409d813a1b54118409d83e208cc04e8187016d08ce39d8250813b1cec11981f12c1614acb63864b013a09dc019946b10da21d4438890d11ae20f449d90ab26c61ec49a64277a39e471c22e9070816f5b1cb05852b0c961dec05b91c50846473205bc03328d624349a1842326c1027611881f1013a5b1c12880132342276405b928a813b0274009928a813b08c40f8809d2c1614ac00991a1016f2604942409d8462195411981f1013a42149439281005a05e405b409d813a42b49a7802d0d52472c65086f30ef64d9204ec277214e027441f89410d8a1bcc3bd9350813b05e40168527013a002c65d91c684ef1ecc2938655288624fc49e883d12a209dc0bc802d1cbd09de3d9877b153a188205bc7b3016d064e94290ab26c6064c9af42538de60402128d6c70c6618ac119960b0ef600f42a1825101da039400a805d0c0a04344a3825304c655343f682851cee2dac1764263b04e616411e4253b13e0bb414242518ef6091601e84dc8323472c83891c703224682119d5350465090e3be81012d1d08c69b78231251a1dec0098ed9046703a43c4423183e21dec9b784f7046200748594231a3a24db432980332e3621b443a887111ae20f449d82330f6208c2119c42326d908c69aa8187269107c61228233227207c41ff845e83e345141228231227e08cc89c877b2c1607c4295824320bd08ce8a2823320be08c489f801d048908ce2378232848b444c122905f2282064c8a24245a282091489c914508d608ca122d141048a44f48a2845904650916118913f030e44eca9a8423228508c6212913904620914a9a905e846308c48a14245a226451423480128463127411842438e76582c00e8542847701ac15441f18476450a0d4c1f1035108ee119845d08de11a489e9139227e061c211913a8467004c8894231885644fa10dce0b0025084e866801284035a441f184d6836f06dc19c81c100ce610c5d941d9972a0d2c1a241d39a4e358a0dbc1b70672074c0e0955f19862eca0e9c1b7038262acbe581d309ee0ec42d1828330520da45ba41d3867206dc118806700460ec414182711d8a0bfc16d8db11765072e9f887b527e507060048014836f0ce43d5833a836313fc6d68d64835f002438641ab96ae161c6284199922208620c2c743009a072a0a7c039316504d6025849a8013002471681350012004c098825d029e059e0b385871aed059e5eb856f179d053e0d7828700121a5c34a806700461bb411f83650c921a8c0a787c91aad054652184ab04f5053e842928b12d2468209ac00902620024716881f00ce38b4a4496f88263338c6ec412da34a4acc95881512231004609685690b0228cc59c82b71a1d002634b8695001204d40a7825b0806118c321801102ce1c1cb1781310f460a12098c13117e1059e09a8131001211444788220802304d400487050dba118c11080112865))))) (q (q (q (ReplayFast.packedGroup 6 0x18412b82a901d2016411f81730066002c215817b03fa4b54928921724f24b2c89196b30d561c8c43683e911f24abc07d85012c1662c2019c049010230ec00a806104ae0aa40b9805901a608fc00980f7096a00cc21593212266487c92b86592ba20a3c7064033809230ec00a806104ae03dc02c80d3047e03442158013096a00cc9fe81c3249100ce0098033110e106423083f910da4f3447c80fa8067004c25a8033230e44140e1c659051e5d6a019c033041621c444b82c9051e492c91986592d5e243492640d18026012461d80150102018412b82a901ee05cc1418059047e10ac887927324e226fc230886d038623e406841c38a02582c17c81c281ef01240408c3b01d200540308257055205cc02c823f04aa03dc936926b2422443493486590de619b401995d10e4608c42cc887481ef012461d805901d20054040806104ae0aa40b98255047e07f407b93e924864fd48bb87230cb21aacae8886d11f20fa49e1850901f503de0248c3b00b203a400a808100c2095c154817304aa0a0c11f8653041a012461d80e9002a018412b886d01ee45e4112910281ef21c444b8653009230ec00a806104ae03a4069823f01ee296c9f582c90d1a01cc17c93f881ef03dc438893b112e21b447c889d0de61aac1128e1305961b04920829310161c843918a8706c65b3c4b985012c1648c212ad12f2622486c989925500660ca4487417384fe159207dd6cf02e6152c2c58ec91e21018607380e900b202046bd81910e722a840c94049adf2005401c805d01d201843a4872900921004a24863301f50126074805900921a0c074805900260934169406180920182126c38d27c211349da406181d260d402c80670072018420082d3094e288c16b816680c303a402c820280931a2402496f901d20184101406f884e10849c5844f2725018600a96f901d2018416897d900ba038407487290e92039c01c809f12fe04347a84061802a5be4344804900ba03a4073806104ae038427880e904321a0a030c05d1856097c3a498eb05a2227c03e94f8809300e4789803908025abc0308049002a03a403784230856002c9a093c700261bcc12b877d08b248e411893c1006614e48b2406f81d25124319862b007210041629629049a54fc16882190856002a030c25500c203a4211842b278901863a197248093005411f806f04c609b4b06807f277e4d4c9338257055a4af491f82f700920a3c8b7803300c109b6074842b27a9098e01c82c50802512431586332c52093495e86e10f4e03a410c82d080df01bc12ac7a7289218cc01c8401058a0144074872901f5093602880391efe01fc5a680a90e5213b2037c015007201bc103807f015209fc073873903225abc182406f802a5be4074806f2696108499f406f80de08fc12b8a6114fa21b4112923b084248da0f8c51f03e1092e63c834b16c5067e0cf828484670c2c3d6421f95b6324c1618c98833f1c4c11341778d6e084a0a7c8b911ed052633382ae826b2d948b08521277104861198cf5024246bcb7492a482430484b748959253a087c8444121a0de469c8d18a0507cd045e0048068806f045c01b802f2171045e68b91de821f033c267402b805641cc01690f481fb0acc6e584ab163103ce08b894681bf00241ac4007ad5e035462d830709ee067c003814304be3352060d663080901ee1ad801480e31b54038807b020a0a2a03dd60b00e214e4299807b002a0174060882f01be5f4407985330fd6155ca39840281e7019c34340df80e2043c00a40c180e203cc00a88ad05160d1439c8357029101c63bd960b0a0201c406f98870181037e033807b0ef6127406f82d7002501c6b0580fd00e2598c0d24071ac1601ec03881a481fb01ec3bd960b0a0203f422880c181822ed48ea938326fe3ae4005803304621894b6640f3ac1603cc29c853d0fa201ec3bd8a910a6600f445681210032014402783491476092c65c8cd5198e10249bc93770f664dd2090c0f3002a58f4145810f915a168c39c40f3807a50c4332830680f75b1c31680f300f6582c145862901d22bdcb7c87a72c72013401a844b1382122c5f840f580264a52079d6c70dd201ec24380150cc608644be407b851601ec37494490cc6005410c80df801610ac94a407b851601ec01e88ad2d8e18b406f8051058a00a44b087a7018a0b44073813b2939037e45699251f7e3952042c013001501d601e87a72c722632039c075147d00d602881348017002c96486d50069014e0a696d0806b01cc88e8683006a053400a825d250500d694f91a90cbe1a0c02c8073163e002c964911d006a097417782f924ee4a4407b8c29088e053c8474035a352002c96486830cc201cc88e929f006a2c7c94180df109604840a5811f01e203dc960927705e64a4402981772586423c0428039021e3be206fc873110e08fca898a2e801713dc06f800b00e644742908e4b0b9e111c02c825d029e118a06fc00b253e46a432e8073223a00cc29092830b9e1e040a680df1c9628fc1a9887510e6111c426890512a256e4c8686210a960e2c485858881bf002c2e787fd145d002e06f800b0ef60932005c073223a46a401980df2506053432e878112da4b0439d8303059a14847ae8a3f06a65b44436887510e6002c07a80f3110621344a888af023e18843a3835104aa077cadb86270e2e) (ReplayFast.packedGroup 6 0x25410a80c117aa046c462894913de2f5a08dc3b1177207a40608bd50026558c4658339028e1f5c6ab409581822f543698bb90986004c4c18891108a34c4add408d802a02440d581f30182035c0098bd51576130c00584d319de2ee40468bd91392584cb17953f054a2eac114826104e21e441c3821d117e22c4ac287032b662f44aca85e1011e069a048c0c101ae004c5ea8abb0986002c2698cef177202545e68013011a2f641c585d301822f5426195b7118e529404888c11286046c4fb8bd68237004c0468bd92b6e22fca56838b01822f5426189c713961f743c8878d0f1656347558bab0d761a2cb0988671706222c13594ce81af025400980d709925a2cad880590d05035e6778bb9011a2f640608bd500262f2c36884a9175206ac1c581ac812b046c55d8cef177207a406b808d17b203045ea8013023e02545eb83471aae1a340aa8b83017602c44468383070e04fa0aacb9b09a6002a08fc339012b046c55d80c117aa33bc5dc88cb118a2524463885d1186259406b808d17b2201c4e389cb00262f5c3468d550dfa059c3f086cf0d9a1aec063878717a21cf43da87b310d22194424811f062a0a6c33580950b31047e28081ab023e17ac1d8812f04ed046e060817d0992046c5dc882300f6080208dc0c117aa05f42648bcb0da2035c00983cb02aa2f5c2b78d55179e253c4a488c907a20ce41a38d571d9a046a0d6ceab0d1a2f5a0bec0d7010905560468bd9070e0e2c5d581ab025e07ba06bc49d19de2ee406b96630355035e24e80c117aa130c55d81f70a0202345ec80132b6e0e2c0aa8bd10bba1852046c08d0eae04c2046cbd7038a3a642d983b302fa02341a380c117aa2ee440a80132ab60de40e881ab17a22eac1c283d713e622fc08988b129160c12046cbd703862aec0be81ad04ea06ac06b8bb901822f5434684c3038e0e1425680bb011a2f2c5c18b9b1aad071e0608bd517ae1a340a883b3035a09d40d5817d1772004c3cd81c71732355c3b1836102621cec60b41c787665d84bfb88890ee20a520e2c58117a5023611f80c117aa004c261857b022202320e1c15102fa06b413a881b309a2f5c0d580d7177203045ea8013001613245e586d10ade1a345e78eab0c720e14bc28d56835b05f45dc80c117aa004c19c8e2d2ab606ac1eb88c5129206b45eb81c32c0a13245e586d11aa9070e5eb81ad02fa2ee40608bd50672004c716955b03560f5c463884515760ecc0fd8cc517a22f342dd9805011e56ec7448b8330aa2eaa0d6c49d01822f54716960509862aea0bec3a90182004ca6394d107b605ee26c800a818303047118cef17a503060608e2c828f2ee40098bab070a087406a8bd88183051c0338abb177207a40098bd701822dc41a3887d118e2114427817a8183051c060817bb19a2f2a060cbb917ae204440f8067157607a40098477016605ec044833910fa22fca5684ab06ea023c0a38bb900ce54bc1428261018105ee0a3817b080e004cc06417b80ce2aec25580b308ee2ee45eb8811028e07a400994a3291a21046ab88ef02b6332a0a3c14702a32f4c2c08bd6828f2ee4004834700ce2aec0f4801317ae21f4463884516e2213c1438bca827f08543eb8baa8237031c5e88013028e2f643c795b7006206ac5cc96632a8a26946af822f045a151a060cabb17061b5c5e5408981120304088c01300161dec09f40c1893a0304376880900ce001c716881f2882072424e86632a5a0db45118c1f02a1030604486c7000d0226004800782f61e9c00a803d004604fc3868013001618140278089000e030462d8df5163612c46e6849528ca1dacca0957a8183186c047803d0cca5b04adf85310182184c0e284eb00921fb424982a2800f013c011800b164a1254a3283b1000d02260bd87a7007a008c09f870d0026002c0be811b164a595462d8665286a3e04adf85310ea2307c04482f3022105f6944842124fd046e09f817b0c0a186c10a80150e1a004c6ab896b02fa316c6fa8bd71b2e340436997e31636078c08d898282fb00f4a1a8f810112185430982f3038d05ee09f870d0026002cb63960b002a199462d8df5097e12a46f88dcd0bf2552c5d4968b0a561fb402482d0827f04fc108817b10fe03fc0be83e31c5905f66ab945102cd05ee19f813f80265b1c04e866518b608d40a68bd681f733a42e840f788124f02044c01302fa06b40d5406f8cba19649fc40618d7a0daa02bc01500660ce402c8d7b00c2015c04f873880c30ce402c8d7b01ce0174070810712fd015e019833914f20054019833900b2097c024807700ae08bc030833915410186074983500b2105a02bc0e9002a00cc19c804900b2097c03b80570072017403380d3047e08f4315866928623054106887110de225c41580611b12004c037824c80c308fc00582d31c421bcc1658ba30d25015e00a8033067201640748049113e0ce412f822b06065abc20b40498072020461d805901c2017407480e701a235ec12f80290e7201245be871302e604ec0a08764809301dc02488550555012602486350c7a1c9c6958088809300a42248ea7324a04fc02b4033802a00e4024808118760164070805d01d2039c0308257055203440b9828301ee0bdc01940f7810204344bf863b0c8218cc22594310b4e0364c4f820281a3039c10481908067012461d8081002a)) (q (ReplayFast.packedGroup 6 0x91a043c0b70b0e1a3451382f7020203045284083840e00a415085f70bea132409d89b5033d001600a805301d20a2c1cd820700ba017c07280ed000a00a40798107021a0c0c2a18317013610046ec8bfb130d001602c801500a603a414583832cfa2ea40ec849d00ce034c045808704e2026412f800518b633445a084c92a9a63ac40187e90b5e1cdcc22980d07aa044407f88c702d223d41258c5918de3ed4610400580b2005404c825f04e203b4176808b004201b402980e905160e6cb3e8ba903b2081c02e805f047e12740698013044e0864a1880ff0c5e05ac6d38ebd0106050439b816902ea07140024141859e06043c2842303461bcc9e5409984e203b41768087011601b402c801500a603a4145967d1752076402f823f01a62aac51382f706320504264954d0fd216bc0d58013044e50c4b05864b28e614040f082cf084647ac8638099277a066c22e90c683c3004c03380d30e6e07842ea85bf1a2507860e2800503c20834439895103c64e5422f837f20d1078e211909e83c3108c83a41c588e2116c04c91f4835733443ae81ab28e61544a188545130e37620d5d80d05ea50c411a8179035602640cc414181da2aac18c801501d20a2c17b809b04e20bb4045805900a62ea40ec806701a6114420681c519a216dc07d84e90281071611382192c1610bcc4f8542825b08d4096842325964b5c96a89812359067e014810d054236ca0ccd1af08ba469a0b5c60502d614ccc20416b86060cac6ac4141946e07141454131a54a468c173908880a703a45128ba900b2005412f8bb103b2014c3ad86d51af6017402f80e90262066451b84c9033e17d42b1816b0f9209240a08e76826328dc07484c90e26190c09841d981d260120d1c06703c6385c72689091cb106764848c068303019c0ba86c90d1a30fa0bac06704961a3415c8c2082d317542df8add17f9014e074828b1752016417c860501d21b5417e8c15002a35ec3a887590a02017402f823f030214b40b484c931d605d432482850e2609e40148a3b01e204940b3848f00a629420bac05905f2181400a8d7b0eb218d4115817503b105a60c0852d00b20be430280151af61d443ac81690c6a1a140ba8bf082d3016430280151af60174324816910f608f20b4c0590c0a00540ad8da70be605a4228418180b20be430280151af60bf417987510eb21b5402e805f01ca03b40c09461045e19242a081a304d1060617c85010daa005411f80e903020f8c264819d1aae067c4d3418180b20be430280151af60bf43a887590a021b5411f80e9033a11444c981e107ca261c1a781811aad0786228801500ba017c0f0843f2c9e00a20f0c0e916fa0a120ecc635002a03a4076805905160e6c17c82850c0a08bc15a41d58412337c57e82091ac1073e67b8b48834b0ab414541a3954e13bc221417782ee0a120c7d80501aa019c0048336812f025c0da417d8ad6160c5154035806a114209fc22b2c5d035e06b8067088104d60f081e715ad020e041808b093504860e795da810310a4728407f80fe02040cb8059020a5be4b9898250ffa00e402c8af72df204d4026804b027e07cc4fe828306163fc2040c0590ef6020402c96390ffa58bc11940a9b0d60482040c28509a602040fd80128103134c108800a80ff08a4116817d00fe005401c877b00b209745548081031e02a40d194e6815301641d281a480ff08a401c822d02fa016403f86610016005412d825d03aa2f2405496a51b790756082833c80ff08a402c81d5045205f411680590ef601fc13f960d061604140ec97c30cf20c04350818e845308a40be877b1906096c8668285151e022c35b8231ac5e1eb2116c059283d08a602c941f002605f4005421d86721eaa0e1c1c32b6d065615d80b103ba4094adb4103832a040a108ca8f01f9082e53e82652d66457a0cac195195108265738ce5056e2c02100cafb070212ec2aa405781c2039c4bf810d00ad07f6b2d8219324907ee547828483770294019418f801606ec009418782a61e440c7414b8026094c165411da4020474005413589be0cc2017d2d9241e07ec875802f029601640fe8187040233749dc820f083621d49e788d300a2179c9f28e312c7a04d2100c77b029507f60a5823f1905061e9fc814b084a1dec9dc414ba80a07f4100801500ba483c0fd90eb280a3bd443a884d005e061c9b7860508464f3c111868500264f942a385ed08b628dca0185390a56117c0a593fe830f50141048201002a017c02e80d3241e07ec87594051dea21d441e886d11f210a49dc818727ca277c22d89f12c16500c2a585010a560a2c9ff96cf05d60002100d4050852108c9dc87a7279d07ee0fd940504022bdc028820988464f3a100c1fb280a03a40fec42b27f107ee02c8af700a24f3c3bd841b277107be32c987683c7019c5c78cf10696346a0e8c067191d001600290e681f715e423d80fa8393077404b8060838f04bc1d8848a838b0bdc2a141c3ae8655ca0dac5d52e8e0e2cafe41a7820a03a40d341ad84a24e0a0d3c12f197a28da0c5c18b1aa506161c983b482fb016426c400f801e3a6a0aac35b05c10546406868e828f003c0da40d181a20052015c335005504fe1b98184823f01043b5411b85b20cba06bccb70981030647f9320812b1724c1b409182a2023667780d7157602440d5808d1706) (q (ReplayFast.packedGroup 6 0xbe0e0807e80530214000802909ee010c01b803316961decb0596c70a02192c332806f0a56021c107887310de2544415802f00f24fbc751917527e6020452c407988e2436486e877d00f100be00084f7008600dc5a596c70c96582c037852b010e083c43989510bf2199431985010ef6436c01793f522f24fc43be801502f218840af80cd0f52020a043d07923fe11c48fd406f800200dcb63862b0ef601bc8fe91ff084647a4b14800b0de655840e8406f800200dcb6386650c96582c280877b00862d2c27b820f00de45dc22f91730efa1c6c043406f90de20ac4398951000201bc9f593e927da1df43a380818c421af4505406f80020eec08e40338052000401b94490c66192c31595b10a0254d4b57809f014a13dc02180e7002a03841b980d1128e002c02b80f1021a47f4b6990f924020c948fc877d0846022c54491e90b1619b41629629099e01bc8cb402987ee021405b803901ce00540708373014a027c0198081040a095c014810d009102061fb84f7016e00cc04f80d10002002c00a805901a60aa40b9825f067206ec8fe919718ee467c8ff80811c2500ce00080a5002a016405c84f90066097a05cc0a506e60004102805709f102de02c800107ee10a4531408580020212057c0590002084c056c0010d05027637483ac8133019c729834b17fd025e35e80908117188c35684e48107395c07d406f9b4e155ca2885590ede07340a2406382025d22021c063006e13dc02194351e1a140429c853300e2291c039806f248e491492192410efa195438d874112aa255c415893b00161bcc430406fa86a3c3429c85010a6601c452388ad001601bc9fb811d0b46024c2118c1b278d01be039808b23fa020c03789b6811719b4326877d311a47e4b69871b05621a4a041d3f727de14349f44073948a072a021c043080204ac0279725115a25fc1454063806e13dc041807305ee50d40318cf680e750d478685390a66013cb9285f905e201cc09783b3168101ce9f9807323f5021e32796cb14f9020e01b877b05ee1812039c29703e9018e3318332806f01b401b800b03fe002403f40378e1a002c37b803700c6020c005821300e6095c11d408380c601b49d1803721722254039828d00164cdc76691df058e0f2c52540638106018a01bc06d006e2092041c00b01060b741094083a3be4e94039823f274609fc92e808300da002c53e886d14e20894918408384fe020c005807300da00dc12f807705e6073a041c07300da020c1a78087074a0a0a043c06d0016021c121828b0b462d3416d8108810701cc1e5800b0dee4e9411f93a32462020c92e8063010f0e5c13f821280c701b402880370486018a041d72f01030894449407380da07fc005406d802a01b4004820280db01fc101403780da039c01b800b23be005411f8059274624a4438889701a60a149d2821302ee022c3d78e1280db00548ef8073014a01b4019c339006501ce02c801500ba01cc03395992fa20a2ca6580ef027a02fc101841531d6547431a86810c0a08dc14283d904f901ce00a800b00e60164077968b00ba02fc10184150c6a086a039d1df00e60ce40dd4073802a477c036c0a500b201746bd805680a701ec6bc402da48a117491d4025804a11a42339366804b42c423290ac804307b487a852123cd0016009800505160a1417c834109961f3c0124005804200140098339051659f45d998050736289cc05828505f25c0c5be871317f61adc454828d015e00b409f82590292158a016cc11193e330464a8adf03be054c04b4021800a004c19c823f051659f45d9980507360a1417c97030e2622a4146835d015e0a1c2fb85d1030a23cc3888c80800b13dc009848f14a22c8c4398951000a10a41458a2705f20b9478b85ec800b00140cb810114bd00160cb80b8800303a4142820700a6005402e805f01d20394076828b07360004085808b17f603cc04d8302800301640748015047e014c02f80212862001429b8f0f00da01ccb0585010c9616cc145839b17520764130800108be04541068871112e00b48bf918720d21c6c3be89e6805b019c06981010de6052c3be98451b0e31e44508e58800301640748015047e014c02f80212862001429b8f0f00da01ccb0585010b660a2c1c1839b04c203940768067005a040437981d10992177404087850efa020c04e8a27015a0002041cb2b08ba47da040cd871c9a587470b402d8c5e192c0178081281e41f4901877d005a1c6c07c896d0c46254c47c8f3e8103083443983bb12a24ff452c867708460c7c9e49451058901ce325823501024b6496a92cd00e646ba040c10101024264848906f00e71df403940818332117410692bf07764ada036c02100b2005402f943100a6001478780130c5614dc02e8e2d0a8e04b2010c00500b200540298ba903b2017402f823f01d2039407680d3010601b4010801302620204280831b30d5008600a8ba900a6017c07480e501da17b401085010a420c6c5284021802a08fc02980590ca203a4247820d10e2225c07680e500be01740ec8ba9000a020c1388643043259f413c80210cce16cc145839b040e127403380d31c5e021c0e882c90992177404c858717f22d8c0ce8bde8133361c726979d1c2d021e328820d10e625442f6839b010e18843a386bd0e2a1c6c3248e290a5e2ab43078a310c62) (ReplayFast.packedGroup 6 0x448c080851f1365018e004955f000e0da4c6686db2a3a037c24b803d01ea6004083810102cd001e00492d50026557c38680df01ea01d49da841b279a32ac44c8062800700bc003927d0326470c99d933d024a07fc12f822331d64cd423b80031132506a001c6a9049e000cb6f400781fe02e40c8808900fe001c0968069004b582cb3180f2800f00f43bd81111f020094003407f81de1dec03f8465089e4d3cb608c968223063c234800681df1d7c03f408981fe06643bd808908564d42044c0ff0ef603bc088842b05c60222088c77b022103be05c80ee82231bc437a928881df01a408880ee811302246fa4199889e01fa0c8c77b26b2108c09c9340822b1dec0ba40ff8ef64dac05c842b26b502e63bd80ff0c09015e40f80568067045405c40198b7e00ca007c019001d051e00d8146823f0e0c619409589720252088c11f022103f616b80fc831f33ac54e418980e2474a0c2d6d904fe190a0c0c5810b062e420bfc18f187903960728b768173169405c40e581ca0b0c607417b806e0a0a0bcc0d500cd00de1d88066805300a401b4175805209120b9c029034905ae0148d7e82d300a40ea415f805218720acc02919d904d60148134829b00a4b92414b8052087a03ac02900e9052601482ac828b00a413d410580520412008c0290021008e0118db081c700a4071414180520a02094c0230251007e014801e816b00a405a40fd805203f2081c029020504fe0148354827b00a43c4413b805211e209cc0290f4d04de01481ea826300a47df412d805230ea095c02915e9048e0148d908193008c064411d80522d7208bc02903cd04560148b52822300a4a9b410d8046268a085c02915f504260149718820f008cb4f40fb80522bda07cc029169103d6014963881e700a4a0f40f180525192077c0292ca903b6011812281d300a455f40e780522b1a072c029159903860148ab681a700a457740d180522b3a066c02915d103160148af0818700a455e40c180522b2a05fc029163502e60148ae0816f00a455840af80522bb2056c029156502960148af2814700a4562409f80522b0204ec0291569026e0148ac8813300a4568409380522b62047c029155d022e0148ab8810f00a4269408580522b0a041c6dd0921008e014802280ff022403f800680fb00a4180406780525be202fd80d009356e4024405980a2014e014963c806f507c0bd400180021362019c1df0536070c1c5845d1cb900a603e8033000200a40298220805300a400a805900fa0a1412b8037015d016671696c70c5a582c03e980b002a0a14000805f2fa207dc2fc94cb05da3c3c29583231451014e00a807d00520a1412b803785160e6c5fd402980fa00a40198059010600dc1968006806f01f41428053000200a40198067010a0884389968b006e5592042c08300b2001a041c059006602b203ec015013e0344041805900fa35ec049830280fb00a40198059067206ec03e40838066016400086d50d0501f621591ac803b4e1c00e807100f90076038801d216901f603e9370803b4dc400e807116de4dfa040c14d0b1101f623780f4803b4a54009938708d600749c24079a34a108c8d64077ac5e01ba034c06700d20024386807704be1e24122807904460204716407980ce01a40048245301a004c033806900fa01e2040c98700fb019c034800900ee0fcc1808819010206dc2fb97e300f90206033806900120c043868245283609bc092407d80ee019c034800907e6208440c8803036e17cc10080772c2a2fc203cc0771c5a019c004824500ee01bc36e8c3d035e097c3c4804f196a261c5e1963d036e1204211842917e228dc2a08083271d01be228806e80ef019c08b870d00ee1dec033824480ef207c44280090e1639142e3980c80e701cc0d6406f83821c3202ec05d00de10a40e090d880df01fc86c842900bb42e43bd805d21b2108c862405d80521e9a02dc1e9016240941ea4057801254ba024cd4f04bd010e32e81ee806700cc01480010086030c6008dbb2c5e085400a809d05160e0ca7f8067002612d42598bff095e394a021c0330002276c04f80a3008658bca9f889f2cb61d9402d827312c23a9c0ac4043802600a403382d68067010c0198015043200a414280131816127c000806705a20b52021c029096a004a019c053006500de25a84b3013100ce019806709ee00a400984b516ee0294047800101ce010c5e28c3f19e2076c1e0803707360ecc6b08dbf02a617541f088571162570c1488189026e04e469a807d1b55010e04f8029002612d401980a5009227d402140498066016403384f70052004c25a8b77013e023c01b839b07660124021c093008501260ef8d7b14ea28e419c81530369010e03384f70052004c25a8b77006e09fc073809f01a2016406280a50002251c086804304be012403b98348087039c062806709ee00a400984b516ee027c4a3810d014a017402b8037014600040e881fd008605fc4f8404385f248142a28376806f027c0688059018a000445681d701265abc17f82030136368c1418c25287500ce03384f70052004c25a8b77093e028c04f80a5011e00042538c571b3629a40fb805d00b2038404989470322043401982ff060a026cb578283184a080c3948413136a156a019c1df07060e6c1d98d711c32054c3c8880b0baa06d40df8339139d)))) (q (q (ReplayFast.packedGroup 6 0x1a66108d1103e60ec40b185e1091651c464380a101d9006605280190afe0dc200cc0a50696015403a8b7b1182250c034807701a20064066407780aa07cc2f581c7025e034c06680bd0b7a1af4483808480eb02941a583cb03ca015400986bd00ea037c0f985eb038e04bc06980bd0b7a1e3c30f808480eb015400986bd014a0d2c2ea83f50f1e01a62b9806880df161c6804069815e031c06940658afa0dc202ac0750b0e01ba013c027030201dc5c64027804e060403280771a31009e02a8077026a009c0c08c1c804f021403b8069004e03140e48cfc804f0e243c88095004e13140664069830201a2042cce70b0e2dfa03bc4f72ea25e0a032c4f72ea65e0a02ac4f7103a5e0a018cb9301d62d3a012c0b10362024c06d802503a604bc403811f0f22007c05d80ab0061008e1c081d301b6042c02395c30166053c23e401780ca01dc0488085014612e400b808f013a01543d486bd011617cc3cb904301c2572c0118096810b02c4060808b03f2208ca2080b10182022cc6a849d0162030404d809100ee1af4403809d00aa021400b808f2b16263c061897712921a3437c86d3019602b2045c09100ee1af404e8055010a005c047808b07160064ac580890196030a04ec055010a005c04785c100c9025e02a80850f1e005c03b8813011e0ee41e6891f09b6049c04d87630ec20274a28809e80ab025c24e80550c36025c03b80ff0145015605880c1002e023c02a8089011656dc4608943117e52b4463885d1186229c1c5801f00ee201c05686d3016e03840b6839b137a2cf4130809d059a0a740dc81bd01221af42ea87c303061f0439d81130fb60c1c19c831c816f02c40608017011e0154044808b2b6e23044a1838b00ee1c94048409780ee02c40608055015a005c04780cf014602dc045838b012d02de03b83a5071e026ca7e80b702a20d0c04e4097812e564a067c5810135009e4c489211286216448f88b10b9a1e441c48d81004e538416681130e760e94182405580aa019605880c080ab039c00b808f0122175403b86bd019e019405188071652098407480c70bba027c02a953f0186010407b40e9802e023c1c485d500ee2b544bc88ed100e1af4594826101d254e423a40e799920382067c017011e01dc04880e70d7a1754065c6e9019e01dc4038017011e54fcac7826116520382032c07701fe005c08b808f1992240407040238da602b200bc01701aa030200bc0230146026c00b857701d1005e00b821d002e04bc080809b0122008c05180650e76032c1d3809c82031e3c3c8808501c217940d440cb8ec60efc2e480770d7a12e44098ccd0b7206cc4ba896f114e049cb4986d10da60854061962f01590196097801702aa13dc05b402381620304beb801780ee024435e809b100e0ec42bd80e9025e008c0518101002e12e449287dd0f1e1e444a486ff010a0384733808880470ec42bd80e9025e019408e4017876201dc35e809b0116028c09b81010972172404a892b002e0e1c464873b01c2329416c82df013a042c2ca9491015a008c065406580ca07cc2f581292d42598c20780408197572404440238196008c4ce410180ee028c09b86b281ff12e404840eb9cd6024206ec79102a60ef406e8313061e0634be740dd8f220ef40ab80dd11720c346c040dd83ba061a058c179300902ae04986d3021602c415d83c10156210442294ad129a0a7c380812706221ddc69b40ab821602c404982bb015500c61c0801f01261b4c08580b1057606545e38b970062210c06e40db951a277468e4025812606c408580eb004a556c0f98d5701b61b4c05882bb112252b442289450156355411c8c0881b705841cd809303621b4c08580b105760a741308165051204640114025803e03ac1cd809303621b4c08580b10576355c09180db108252b414e82610512042c0d880b101260aec075801f1aae048c06d8841295a0a7c10a833b0672170a003c007004903f6003816881f3001c0ac40f3800e2dda077c007029503ae003814481cf001c0a040e5800e03f206fc00702050366003813e8173001c33940b5800e248a053c00730290266003812a8127001c5254089800e0422043c0072ffd020e00380f880ff001c0794077800e039a03ac007171d01be0038d1a80d3001c68a4041800e021a000c007000100a61c8835f2a7500260ba8007008200a42009431001200dc316862f029217ac5418dfb03e652242a1813b01b205743f6810d081e0482031c0070051015e0f9962c807f00fc0038057187e0af4049405785820afc04c403f800e039201ac0050c8500ae0f88002802332acc064007800e0052004c1a7007e0bdc0b540078022001c0d7807d113203d413380092abe00acc0696af02be00dc0a183df02f9004600880070012557c0d7802b807203d444c81068023037c5f84007800e015c034825700ed001e03a806300de0a2c0d7806901ea0bdc008802b050a0a2c00386ed08524a948d1839b0f5a5c0c351864319410046142814d00221adc01a407580ea00f4075801080eb0a2c03482f7000901be36e806f00c700241b486d9002303d43d64007800e01a4004870d2abe018c03780b5010605fc12b962f00fe004c080848100ea004c08080f5002226340538bb28023004c033828b1786004417b8327160d01fe11f91ad00ea603495180590902) (q (ReplayFast.packedGroup 5 0xe60358016806f00045cf403580022e12019c0011c1d00c65428016805b056c00b402b8002123a014d62f002d009ec188016804b0a34041401faa7e005a00cc2a7002d004600091ac801f00048e2400d80024732005c0012345002600091a4800f00040c440038852000a000c001005e014c082804f197e1812002c00319de007c6a980b1000a00941c080930216036c0239831001a1b4440389d5016623ac08f81d30ff2102406e81071a5d0016099800f02360bc4b8640018012005412b8005000e000402096c701ea58bc316823100fa019c01b817b00ae3fc2003c005007a002427b801504ae2aac01780f5029a1cd4b63960b008a010c316820d10da21cc43c88bb0016019c01b807d0a8605c40038ca500e201cc014400b850a08c43d6871301ca0a34169800b00ba41440168012800b002400a802f04ae04c407a80110002010423b962f000a006401c80fb00fa05ec0338037019201340f98057042d006623b8285144a08c435b80350031001644c8cab05160a145128019000a061200cc0130151004607a868304ae004c101805101f607ec0bb823080130454017813d05160ec400480b1005e04f4b5183e30022006401380030852605a013c01f0246036c1c081d300c2024a00ccd57003100461c1800909ee0054017802b041621d448283e312d6005c0138011000603e4549401192d60f8c07c813d01ea017c2a5834d30d6004430592bb1b5e1e1404040278026009a015c00907c600bc09e860501ea00540158203006263ac024834f021e031cc4c81a107021644085403192d61a0c0bb87ac805700bc0098682804f127405880b91d66024400c834b00b602fa00cc4f7000600ac4d94009805e00c401e96c70e6a18bc18383032e620e6c1d2801901e20054004815b05d1006627b8031007a1cd418383b3074a0e6cb98807f005e018c14280270032097c0988dc0806300bc000807f002a03d4031813d02ee004cb3e8bb300ba1eb4c4c815b024500260538008804f361407980d7006600fc077890101b1006618380872e620e6c1d9982b01be03f44808098802f13dcbc18019002e009c1ca838e802f005c5c080170b0e33ca00cc1813025005e00b80192f1d005e00c8055079602c40348065002e02245c981e900622d3c0f985eb025e071c05e808d171602145d786bd0b7a0e1cade40318032005c02a80b102e200c2034c019172101962bd83708033006405885871a3d00660c0979500aa00640328e6b00dd0196034806500aa006416181e50b0e30842f5812f0762340402b86bd1a9a0212034c0750b0e01a203ac055003239ac67d8065018e006402a8e6b0481) (ReplayFast.packedGroup 3 0xa0c5a696af0069000e00080030daa00dc0214003827a05d412f8011006a088c023400180220554001801f04ae053409c804b009a008401f8019005200c43fc87ed2e4e55ec0b9871304fe039400080128043007c12b81550082004200fc1750007004401a80510006095c07d828b00560a12001c021002200d40aa825f000600f4c758025003e00b430c85450341010601f8029008100ae1cd802a8023004421480450272002a006c6110bba05bc08c40038006003201bc425006d00ae0098bfb0055011e0158012800300044404045800201e2010c0010041010e0008b68807f0a3407c403d800213d200bc147002d))) (q (ReplayFast.packedGroup 2 0x4c3bd82fd0012038c0cb803300da0c2c05a868900760bc41d8839b074a0cbc01f802900721144029801b0316003400b803104c21b2c002800304fe008c21682268013003c00580088027000417b825e8017000417b825f0ef6106c005400f80b2000601780008007106c00740018002000c17c8a250262) (q (ReplayFast.packedGroup 1 0xbc00480030002001c02c800500f60a2c0d3803f004e274a003c01d0852001a004c02f0021000e001800f00021ff417b800582ea00d2001c001001e) (ReplayFast.packedGroup 0 0x2a000c06a8001007660141d9816a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36336 : (runProg 6 (evenMask 217) (s36336,get4 s36336 0) p36336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h108 h118 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36336 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3263 127),Z6603,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4326,(R Z7277 u82 82),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5052 u76 76) u124 124),(R Z7849 u118 118),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5820,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3514,Z6929,(R u65 Z227 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4668 u124 124),(R Z7504 u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2004,(R Z5213 u102 102),Z2004,Z2004⟩,⟨(R u113 Z2634 113),Z6066,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3704,Z7057,(R u65 Z437 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z4846,Z7604,(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2136,(R (R Z5479 u102 102) u124 124),Z2136,Z2136⟩,⟨Z2884,(R Z6222 u82 82),Z2884,Z2884⟩⟩,⟨⟨Z693,Z3882,Z7162,Z693⟩,⟨Z1499,(R Z4955 u76 76),(R Z7716 u118 118),Z1499⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5702,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u44 Z3087 44),Z6418,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3299 127),Z6642,(R u65 Z28 65)⟩,⟨Z939,Z4428,Z7331,Z939⟩,⟨(R u36 Z1824 36),(R Z5100 u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2511 49),(R Z5841 u124 124),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3557,Z6965,(R u86 Z281 86)⟩,⟨Z1155,(R Z4714 u124 124),(R Z7527 u88 88),Z1155⟩,⟨Z2032,Z5262,Z2032,Z2032⟩,⟨(R (R Z2699 u100 100) u124 124),Z6099,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R Z483 u26 26),Z3759,(R Z7091 u88 88),(R Z483 u26 26)⟩,⟨Z1367,Z4877,(R Z7630 u118 118),Z1367⟩,⟨(R u44 Z2152 44),Z5587,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u49 Z2930 49),Z6266,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z716,(R Z4014 u102 102),(R (R Z7203 u82 82) u88 88),Z716⟩,⟨(R u86 Z1534 86),(R Z4987 u76 76),Z7750,(R u86 Z1534 86)⟩,⟨Z2329,Z5734,Z2329,Z2329⟩,⟨(R u127 Z3164 127),Z6470,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3392,Z6691,(R u65 Z68 65)⟩,⟨Z971,(R Z4519 u102 102),Z7377,Z971⟩,⟨Z1913,(R Z5146 u124 124),Z1913,Z1913⟩,⟨(R u113 Z2536 113),(R Z5860 u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3615,Z7000,(R u79 Z331 79)⟩,⟨Z1201,(R Z4745 u76 76),(R Z7546 u88 88),Z1201⟩,⟨(R u36 Z2048 36),Z5297,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2775 u22 22),Z6138,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z551 79),Z3817,Z7114,(R u79 Z551 79)⟩,⟨Z1402,(R Z4896 u124 124),Z7653,Z1402⟩,⟨(R Z2184 u108 108),(R Z5621 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2986,Z6327,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z739 15),(R Z4076 u76 76),(R Z7227 u82 82),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5007 u76 76),Z7778,(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2358,(R Z5752 u124 124),Z2358,Z2358⟩,⟨Z3201,Z6534,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3460,Z6891,(R (R u68 Z188 68) u76 76)⟩,⟨Z1023,(R Z4600 u102 102),Z7452,Z1023⟩,⟨Z1936,Z5177,Z1936,Z1936⟩,⟨(R u113 Z2569 113),Z5895,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u68 Z380 68),Z3651,(R Z7025 u118 118),(R u68 Z380 68)⟩,⟨(R u90 Z1268 90),Z4780,Z7570,(R u90 Z1268 90)⟩,⟨Z2105,(R Z5445 u102 102),Z2105,Z2105⟩,⟨(R u127 Z2846 127),(R (R Z6178 u82 82) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z647 79),Z3858,(R Z7135 u118 118),(R u79 Z647 79)⟩,⟨Z1452,(R Z4917 u76 76),Z7675,Z1452⟩,⟨(R u44 Z2243 44),Z5660,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3024 63),(R Z6375 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4115 u76 76) u124 124),(R Z7253 u82 82),(R u15 Z762 15)⟩,⟨(R Z1656 u88 88),(R (R Z5034 u76 76) u124 124),(R Z7815 u118 118),(R Z1656 u88 88)⟩,⟨Z2378,(R Z5804 u102 102),Z2378,Z2378⟩,⟨(R u63 Z3241 63),Z6567,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3267 63),Z6615,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4338,(R (R Z7288 u82 82) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1770 36),(R (R Z5056 u76 76) u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5827,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3524,(R Z6949 u88 88),(R u65 Z238 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z4680,(R Z7509 u88 88),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2010,Z5236,Z2010,Z2010⟩,⟨Z2647,Z6075,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z447 65),Z3735,Z7071,(R u65 Z447 65)⟩,⟨Z1341,Z4855,Z7609,Z1341⟩,⟨(R u44 Z2140 44),Z5493,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2906 u118 118),(R Z6230 u82 82),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z702,Z3886,Z7171,Z702⟩,⟨Z1510,(R Z4960 u76 76),Z7731,Z1510⟩,⟨(R u44 Z2265 44),(R Z5707 u124 124),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3124,Z6435,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3318,(R Z6647 u118 118),(R u65 Z34 65)⟩,⟨Z949,Z4458,Z7336,Z949⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5120,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u49 Z2524 49),Z5847,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3578,Z6975,(R Z295 u102 102)⟩,⟨(R Z1177 u88 88),(R Z4724 u124 124),(R Z7531 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2036 36),Z5267,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2706 49),Z6107,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z492,Z3763,Z7097,Z492⟩,⟨Z1376,Z4883,Z7635,Z1376⟩,⟨Z2156,(R Z5599 u102 102),Z2156,Z2156⟩,⟨(R u113 Z2943 113),Z6279,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z720,Z4028,(R (R Z7208 u82 82) u88 88),Z720⟩,⟨(R u90 Z1539 90),(R Z4991 u76 76),Z7755,(R u90 Z1539 90)⟩,⟨Z2342,Z5739,Z2342,Z2342⟩,⟨Z3177,Z6482,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3412,Z6698,(R u1 Z104 1)⟩,⟨Z977,Z4528,Z7385,Z977⟩,⟨(R Z1920 u102 102),(R Z5159 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2540 113),(R Z5864 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3619,Z7006,(R u79 Z341 79)⟩,⟨(R Z1205 u22 22),(R (R Z4749 u76 76) u124 124),(R Z7551 u88 88),(R Z1205 u22 22)⟩,⟨Z2065,Z5303,Z2065,Z2065⟩,⟨(R Z2779 u22 22),Z6146,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z562 u76 76),Z3829,Z7118,(R Z562 u76 76)⟩,⟨Z1412,(R Z4901 u124 124),Z7659,Z1412⟩,⟨(R Z2188 u108 108),(R Z5630 u124 124),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2990 u26 26),Z6346,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4086 u76 76) u102 102),(R Z7231 u82 82),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5011 u76 76),(R Z7785 u118 118),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2362,(R Z5792 u102 102),Z2362,Z2362⟩,⟨(R Z3224 u118 118),Z6542,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z3465,(R Z6899 u118 118),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R Z1046 u22 22),(R Z4610 u102 102),Z7468,(R Z1046 u22 22)⟩,⟨Z1940,(R Z5181 u124 124),Z1940,Z1940⟩,⟨Z2594,Z6031,Z2594,Z2594⟩⟩,⟨⟨(R u68 Z392 68),Z3670,Z7035,(R u68 Z392 68)⟩,⟨Z1287,(R Z4804 u102 102),Z7588,Z1287⟩,⟨Z2110,(R Z5455 u102 102),Z2110,Z2110⟩,⟨(R u127 Z2852 127),(R Z6194 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z658 79),Z3864,Z7144,(R u79 Z658 79)⟩,⟨Z1469,(R Z4922 u76 76),Z7684,Z1469⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5674 u102 102),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u63 Z3037 63),(R Z6387 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4148,(R Z7258 u82 82),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5039 u76 76),Z7820,(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2386,(R Z5808 u102 102),Z2386,Z2386⟩,⟨(R u127 Z3248 127),Z6575,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3271 63),(R Z6622 u118 118),(R u65 Z20 65)⟩,⟨(R Z888 u26 26),Z4350,Z7300,(R Z888 u26 26)⟩,⟨(R Z1812 u100 100),Z5066,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2495,Z5831,Z2495,Z2495⟩⟩,⟨⟨Z249,Z3542,(R Z6953 u88 88),Z249⟩,⟨Z1132,(R Z4688 u124 124),(R Z7515 u88 88),Z1132⟩,⟨Z2022,Z5246,Z2022,Z2022⟩,⟨(R u36 Z2666 36),Z6087,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z455,Z3741,Z7081,Z455⟩,⟨Z1350,(R Z4869 u102 102),Z7615,Z1350⟩,⟨Z2144,(R Z5501 u124 124),Z2144,Z2144⟩,⟨(R Z2910 u88 88),Z6242,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z706,Z3982,(R Z7177 u82 82),Z706⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z4964 u76 76) u124 124),Z7738,(R (R Z1525 u22 22) u26 26)⟩,⟨Z2304,(R Z5720 u102 102),Z2304,Z2304⟩,⟨(R u63 Z3128 63),Z6446,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,Z6659,(R u1 Z42 1)⟩,⟨Z960,Z4488,Z7355,Z960⟩,⟨Z1881,Z5131,Z1881,Z1881⟩,⟨(R u113 Z2528 113),Z5851,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3589,(R Z6980 u118 118),(R u15 Z308 15)⟩,⟨Z1187,(R Z4734 u76 76),(R (R Z7537 u88 88) u118 118),Z1187⟩,⟨Z2040,(R Z5282 u102 102),Z2040,Z2040⟩,⟨(R u113 Z2739 113),Z6118,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3773,Z7101,(R u90 Z505 90)⟩,⟨Z1389,Z4888,Z7642,Z1389⟩,⟨Z2170,Z5603,Z2170,Z2170⟩,⟨(R u113 Z2953 113),Z6290,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z726 15),Z4038,(R (R Z7214 u82 82) u88 88),(R u15 Z726 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z4998 u76 76),(R Z7764 u118 118),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2347,Z5743,Z2347,Z2347⟩,⟨Z3192,Z6494,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3432,(R Z6704 u118 118),(R u68 (R u65 Z118 65) 68)⟩,⟨Z985,Z4540,(R Z7408 u88 88),Z985⟩,⟨Z1928,(R (R Z5163 u102 102) u124 124),Z1928,Z1928⟩,⟨(R u49 Z2544 49),(R Z5868 u124 124),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z349,Z3637,Z7013,Z349⟩,⟨Z1248,Z4757,(R (R Z7562 u88 88) u118 118),Z1248⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5310 u124 124),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u63 Z2814 63),Z6158,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z618,Z3837,Z7124,Z618⟩,⟨(R Z1418 u26 26),(R Z4908 u76 76),Z7664,(R Z1418 u26 26)⟩,⟨Z2230,Z5643,Z2230,Z2230⟩,⟨(R u90 Z3001 90),(R Z6362 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4096 u76 76),(R Z7237 u82 82),(R u79 Z749 79)⟩,⟨Z1628,(R (R Z5024 u76 76) u102 102),Z7799,Z1628⟩,⟨Z2366,(R Z5796 u102 102),Z2366,Z2366⟩,⟨(R Z3228 u118 118),Z6554,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3491,(R Z6905 u82 82),(R u1 Z200 1)⟩,⟨(R u86 Z1052 86),Z4634,Z7476,(R u86 Z1052 86)⟩,⟨Z1944,Z5186,Z1944,Z1944⟩,⟨(R u49 Z2609 49),Z6042,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z406,Z3682,(R Z7040 u82 82),Z406⟩,⟨(R u90 Z1320 90),Z4809,Z7593,(R u90 Z1320 90)⟩,⟨Z2121,Z5461,Z2121,Z2121⟩,⟨Z2871,(R Z6202 u82 82),Z2871,Z2871⟩⟩,⟨⟨Z671,Z3874,Z7151,Z671⟩,⟨Z1481,(R (R Z4928 u76 76) u102 102),Z7694,Z1481⟩,⟨(R u44 (R u36 Z2251 36) 44),Z5684,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3062 127),(R Z6398 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4174,(R Z7268 u82 82),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5043 u76 76),(R Z7828 u118 118),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2396 u102 102),(R (R Z5812 u102 102) u124 124),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3252 127),Z6590,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3292 127),Z6630,(R u65 Z24 65)⟩,⟨Z934,Z4360,Z7322,Z934⟩,⟨(R u36 Z1819 36),(R Z5093 u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2504,Z5836,Z2504,Z2504⟩⟩,⟨⟨(R Z268 u22 22),Z3548,(R Z6958 u88 88),(R Z268 u22 22)⟩,⟨Z1141,Z4698,(R Z7521 u88 88),Z1141⟩,⟨Z2028,Z5255,Z2028,Z2028⟩,⟨(R (R Z2694 u100 100) u124 124),Z6092,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z472,Z3747,(R Z7086 u88 88),Z472⟩,⟨Z1362,(R Z4873 u102 102),(R Z7621 u118 118),Z1362⟩,⟨(R u44 Z2148 44),Z5505,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u49 Z2917 49),Z6255,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z711,Z4000,(R Z7185 u82 82),Z711⟩,⟨Z1529,(R (R Z4982 u76 76) u102 102),Z7744,Z1529⟩,⟨Z2319,(R Z5724 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z6455,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3375,(R Z6667 u118 118),(R u68 (R u65 Z62 65) 68)⟩,⟨Z966,Z4502,Z7363,Z966⟩,⟨Z1896,Z5141,Z1896,Z1896⟩,⟨(R u113 Z2532 113),Z5856,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3596,Z6994,(R u15 Z317 15)⟩,⟨Z1191,(R Z4740 u76 76),(R Z7542 u88 88),Z1191⟩,⟨Z2044,(R Z5290 u124 124),Z2044,Z2044⟩,⟨(R Z2750 u118 118),Z6130,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z519 15),Z3810,Z7108,(R u15 Z519 15)⟩,⟨Z1394,(R Z4892 u124 124),Z7648,Z1394⟩,⟨Z2180,Z5607,Z2180,Z2180⟩,⟨Z2961,Z6310,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z732 15),(R Z4052 u76 76),(R Z7220 u82 82),(R u15 Z732 15)⟩,⟨Z1553,(R (R Z5003 u76 76) u102 102),(R Z7768 u118 118),Z1553⟩,⟨Z2352,(R Z5748 u124 124),Z2352,Z2352⟩,⟨Z3197,Z6519,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,(R Z6711 u118 118),(R u65 Z129 65)⟩,⟨Z1005,Z4551,Z7422,Z1005⟩,⟨Z1932,(R Z5170 u124 124),Z1932,Z1932⟩,⟨(R u49 Z2548 49),(R Z5872 u124 124),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z376 u4 4),Z3644,Z7019,(R Z376 u4 4)⟩,⟨(R u90 Z1262 90),Z4765,(R (R Z7566 u88 88) u118 118),(R u90 Z1262 90)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5436,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z2834 127),Z6166,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z634 15),Z3847,Z7130,(R u15 Z634 15)⟩,⟨Z1425,(R Z4913 u76 76),Z7670,Z1425⟩,⟨(R Z2237 u108 108),(R Z5652 u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u90 Z3011 90),(R Z6370 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4106 u76 76),(R Z7245 u82 82),(R u79 Z757 79)⟩,⟨Z1645,(R (R Z5028 u76 76) u102 102),Z7805,Z1645⟩,⟨Z2370,(R (R Z5800 u102 102) u124 124),Z2370,Z2370⟩,⟨(R u63 Z3235 63),Z6560,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z218,Z3498,(R Z6910 u82 82),Z218⟩,⟨(R u86 Z1059 86),Z4646,(R Z7498 u88 88),(R u86 Z1059 86)⟩,⟨Z1978,(R Z5190 u124 124),Z1978,Z1978⟩,⟨(R u113 Z2623 113),Z6055,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3697,(R Z7046 u82 82),(R u1 Z415 1)⟩,⟨(R u90 Z1327 90),Z4835,Z7597,(R u90 Z1327 90)⟩,⟨Z2131,(R Z5475 u102 102),Z2131,Z2131⟩,⟨Z2880,(R Z6210 u82 82),Z2880,Z2880⟩⟩,⟨⟨Z689,Z3878,(R Z7156 u118 118),Z689⟩,⟨Z1494,(R (R Z4935 u76 76) u124 124),Z7704,Z1494⟩,⟨(R u44 Z2255 44),(R Z5696 u124 124),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u44 Z3083 44),Z6410,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z794 79),Z4210,(R Z7272 u82 82),(R u79 Z794 79)⟩,⟨(R u36 Z1723 36),(R Z5048 u76 76),(R Z7832 u118 118),(R u36 Z1723 36)⟩,⟨Z2401,(R (R Z5816 u102 102) u124 124),Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R Z6595 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3264,Z6606,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4327,(R (R Z7281 u82 82) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5053 u76 76),(R Z7851 u118 118),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5823,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3517,Z6943,(R u65 Z232 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z4672,(R Z7505 u88 88),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2006,Z5215,Z2006,Z2006⟩,⟨(R u113 Z2635 113),Z6067,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3706,Z7061,(R u65 Z440 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z4850 u102 102),Z7605,(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 Z2137 44),Z5490,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2885,(R Z6223 u82 82),Z2885,Z2885⟩⟩,⟨⟨Z694,Z3883,(R Z7168 u118 118),Z694⟩,⟨Z1500,(R (R Z4957 u76 76) u102 102),Z7717,Z1500⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z5703 u124 124),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3089,Z6422,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3300 127),Z6643,(R u65 Z29 65)⟩,⟨Z940,Z4438,Z7332,Z940⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5101,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2514 49),Z5842,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3561,Z6970,(R u86 Z285 86)⟩,⟨Z1167,(R Z4716 u124 124),(R Z7528 u88 88),Z1167⟩,⟨Z2033,Z5264,Z2033,Z2033⟩,⟨Z2700,(R Z6102 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R Z484 u26 26),Z3760,(R Z7092 u88 88),(R Z484 u26 26)⟩,⟨Z1369,Z4878,Z7631,Z1369⟩,⟨Z2153,(R Z5589 u102 102),Z2153,Z2153⟩,⟨(R u49 Z2932 49),Z6270,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z717,Z4018,(R (R Z7205 u82 82) u88 88),Z717⟩,⟨(R u86 Z1535 86),(R Z4988 u76 76),Z7751,(R u86 Z1535 86)⟩,⟨Z2330,Z5735,Z2330,Z2330⟩,⟨(R u127 Z3165 127),Z6471,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,(R Z6693 u118 118),(R u65 Z70 65)⟩,⟨Z972,(R Z4520 u102 102),Z7380,Z972⟩,⟨Z1917,Z5147,Z1917,Z1917⟩,⟨(R u113 Z2537 113),Z5861,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3616,Z7001,(R u79 Z334 79)⟩,⟨Z1202,(R Z4746 u76 76),(R Z7548 u88 88),Z1202⟩,⟨(R u36 Z2049 36),Z5298,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2776 u22 22),Z6139,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z555 79),Z3823,Z7115,(R u79 Z555 79)⟩,⟨Z1403,Z4897,Z7654,Z1403⟩,⟨(R Z2185 u108 108),(R Z5622 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2987 u26 26),Z6334,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4078 u76 76),(R Z7228 u82 82),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5008 u76 76),Z7779,(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2359,(R Z5789 u102 102),Z2359,Z2359⟩,⟨Z3202,Z6535,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z3462,Z6893,(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1037,(R Z4602 u102 102),Z7461,Z1037⟩,⟨Z1937,Z5178,Z1937,Z1937⟩,⟨(R u113 Z2570 113),Z5915,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z383,Z3661,Z7031,Z383⟩,⟨(R u90 Z1271 90),Z4783,Z7572,(R u90 Z1271 90)⟩,⟨Z2107,Z5447,Z2107,Z2107⟩,⟨(R u127 Z2847 127),(R Z6182 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z648 79),Z3859,Z7136,(R u79 Z648 79)⟩,⟨Z1464,(R Z4918 u76 76),(R Z7676 u118 118),Z1464⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z5661 u124 124),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u63 Z3025 63),(R Z6378 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4116 u76 76) u124 124),(R Z7254 u82 82),(R u15 Z763 15)⟩,⟨(R Z1657 u88 88),(R Z5036 u76 76),Z7816,(R Z1657 u88 88)⟩,⟨Z2380,(R (R Z5805 u102 102) u124 124),Z2380,Z2380⟩,⟨(R u63 Z3242 63),Z6570,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3268 63),Z6618,(R u1 Z12 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4342,(R (R Z7290 u82 82) u118 118),(R (R Z885 u22 22) u26 26)⟩,⟨Z1791,Z5058,Z1791,Z1791⟩,⟨Z2454,Z5828,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z239 65),Z3525,(R Z6950 u88 88),(R u65 Z239 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z4682,(R (R Z7510 u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2015,Z5239,Z2015,Z2015⟩,⟨(R u36 Z2653 36),Z6078,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u65 Z449 65),Z3737,Z7072,(R u65 Z449 65)⟩,⟨Z1343,(R Z4857 u124 124),Z7611,Z1343⟩,⟨Z2141,Z5495,Z2141,Z2141⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6231 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z703,Z3915,(R Z7172 u118 118),Z703⟩,⟨Z1516,(R Z4961 u76 76),Z7733,Z1516⟩,⟨Z2295,(R Z5717 u102 102),Z2295,Z2295⟩,⟨(R u63 Z3125 63),Z6438,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨Z35,Z3320,Z6650,Z35⟩,⟨Z950,(R Z4464 u124 124),Z7340,Z950⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5125 u124 124),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2525 113),(R Z5848 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z300,Z3579,Z6976,Z300⟩,⟨(R Z1179 u88 88),Z4726,(R Z7532 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2037 36),(R Z5279 u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2707 49),Z6110,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u90 Z495 90),Z3764,Z7098,(R u90 Z495 90)⟩,⟨Z1381,Z4884,Z7637,Z1381⟩,⟨Z2167,Z5600,Z2167,Z2167⟩,⟨(R u113 Z2946 113),Z6282,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z721,Z4030,(R (R Z7211 u82 82) u88 88),Z721⟩,⟨(R u86 Z1540 86),(R (R Z4993 u76 76) u102 102),(R Z7757 u118 118),(R u86 Z1540 86)⟩,⟨Z2343,Z5740,Z2343,Z2343⟩,⟨Z3182,(R Z6486 u118 118),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3417,Z6699,(R u68 (R u65 Z115 65) 68)⟩,⟨Z979,Z4532,(R Z7395 u118 118),Z979⟩,⟨(R Z1922 u102 102),(R Z5160 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2541,Z5865,Z2541,Z2541⟩⟩,⟨⟨(R u79 Z343 79),Z3620,(R Z7007 u118 118),(R u79 Z343 79)⟩,⟨(R Z1208 u22 22),(R Z4750 u76 76),(R Z7554 u88 88),(R Z1208 u22 22)⟩,⟨Z2066,Z5307,Z2066,Z2066⟩,⟨Z2806,Z6147,Z2806,Z2806⟩⟩,⟨⟨Z577,Z3830,Z7119,Z577⟩,⟨Z1413,Z4902,Z7660,Z1413⟩,⟨Z2189,Z5634,Z2189,Z2189⟩,⟨(R Z2991 u26 26),(R Z6350 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4087 u76 76) u102 102),(R Z7234 u82 82),(R u79 Z745 79)⟩,⟨Z1606,(R (R Z5021 u76 76) u102 102),(R Z7792 u118 118),Z1606⟩,⟨Z2363,(R Z5793 u102 102),Z2363,Z2363⟩,⟨(R Z3225 u118 118),Z6543,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z3467,Z6900,(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨(R Z1048 u22 22),(R (R Z4615 u102 102) u124 124),Z7471,(R Z1048 u22 22)⟩,⟨Z1941,Z5182,Z1941,Z1941⟩,⟨(R u49 Z2597 49),(R Z6034 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z394,Z3671,(R Z7036 u118 118),Z394⟩,⟨(R u90 Z1315 90),Z4806,Z7589,(R u90 Z1315 90)⟩,⟨Z2112,Z5457,Z2112,Z2112⟩,⟨Z2855,(R Z6195 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z659 79),Z3866,Z7148,(R u79 Z659 79)⟩,⟨Z1470,(R Z4924 u76 76),(R Z7685 u118 118),Z1470⟩,⟨(R u44 Z2248 44),(R Z5676 u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3056 127),(R Z6390 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4158,(R Z7261 u82 82),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5040 u76 76) u124 124),(R Z7821 u118 118),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2387,(R (R Z5809 u102 102) u124 124),Z2387,Z2387⟩,⟨(R u127 Z3249 127),Z6576,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3272 63),(R Z6623 u118 118),(R u65 Z21 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4354,(R Z7308 u88 88),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1813 u100 100),Z5069,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2501 u108 108),Z5832,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z256,Z3545,(R Z6955 u88 88),Z256⟩,⟨Z1133,Z4692,(R Z7518 u88 88),Z1133⟩,⟨Z2024,Z5247,Z2024,Z2024⟩,⟨Z2669,Z6089,Z2669,Z2669⟩⟩,⟨⟨Z459,Z3742,(R Z7083 u88 88),Z459⟩,⟨Z1351,(R Z4870 u102 102),(R Z7616 u118 118),Z1351⟩,⟨Z2145,Z5502,Z2145,Z2145⟩,⟨(R (R Z2911 u88 88) u118 118),Z6246,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z707,Z3990,(R Z7178 u82 82),Z707⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z4965 u76 76),(R Z7739 u118 118),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2316,(R Z5721 u102 102),Z2316,Z2316⟩,⟨(R u63 Z3140 63),Z6447,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,Z6662,(R u1 Z43 1)⟩,⟨Z961,Z4492,Z7359,Z961⟩,⟨Z1892,Z5134,Z1892,Z1892⟩,⟨(R u113 Z2529 113),(R Z5852 u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3591,Z6981,(R u15 Z309 15)⟩,⟨Z1188,(R Z4736 u76 76),(R Z7538 u88 88),Z1188⟩,⟨(R u36 Z2041 36),(R (R Z5283 u102 102) u124 124),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u113 Z2743 113),Z6122,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3774,Z7104,(R Z507 u76 76)⟩,⟨Z1390,Z4889,Z7643,Z1390⟩,⟨Z2171,Z5604,Z2171,Z2171⟩,⟨(R u113 Z2955 113),(R Z6294 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z727 15),Z4040,(R Z7217 u82 82),(R u15 Z727 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z4999 u76 76),Z7765,(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2348,(R Z5745 u124 124),Z2348,Z2348⟩,⟨Z3194,Z6495,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,Z6706,(R u65 Z126 65)⟩,⟨Z988,Z4544,Z7413,Z988⟩,⟨Z1929,(R Z5164 u102 102),Z1929,Z1929⟩,⟨(R u49 Z2545 49),(R Z5869 u124 124),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z353,Z3639,(R Z7014 u118 118),Z353⟩,⟨(R Z1256 u26 26),(R Z4759 u102 102),(R Z7563 u88 88),(R Z1256 u26 26)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5311,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z2815 63),Z6159,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z621 15),Z3842,Z7125,(R u15 Z621 15)⟩,⟨(R Z1420 u26 26),(R Z4909 u76 76),(R Z7665 u118 118),(R Z1420 u26 26)⟩,⟨Z2231,Z5647,Z2231,Z2231⟩,⟨Z3008,(R Z6363 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z751 79),(R Z4098 u76 76),(R Z7238 u82 82),(R u79 Z751 79)⟩,⟨Z1629,(R (R Z5025 u76 76) u102 102),Z7800,Z1629⟩,⟨Z2367,(R Z5797 u102 102),Z2367,Z2367⟩,⟨(R Z3229 u118 118),Z6555,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3493,(R Z6907 u82 82),(R u1 Z201 1)⟩,⟨(R u86 Z1053 86),Z4636,(R Z7486 u118 118),(R u86 Z1053 86)⟩,⟨Z1946,Z5187,Z1946,Z1946⟩,⟨(R u49 Z2610 49),(R Z6046 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3684,(R Z7042 u82 82),(R u1 Z408 1)⟩,⟨(R u90 Z1321 90),(R Z4811 u124 124),Z7594,(R u90 Z1321 90)⟩,⟨Z2122,(R Z5462 u124 124),Z2122,Z2122⟩,⟨Z2872,(R Z6203 u82 82),Z2872,Z2872⟩⟩,⟨⟨Z677,Z3875,Z7152,Z677⟩,⟨Z1482,(R Z4929 u76 76),Z7697,Z1482⟩,⟨(R u44 Z2252 44),(R Z5691 u124 124),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3063 127),(R Z6399 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4176,(R Z7269 u82 82),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5045 u76 76) u124 124),Z7829,(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2398 u102 102),(R Z5813 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3253 127),Z6591,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3293 127),Z6631,(R u65 Z25 65)⟩,⟨Z935,(R Z4362 u124 124),Z7325,Z935⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5095,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R Z2505 u108 108),Z5838,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R Z270 u22 22),Z3550,Z6959,(R Z270 u22 22)⟩,⟨Z1142,(R Z4704 u124 124),(R Z7522 u88 88),Z1142⟩,⟨Z2029,(R Z5259 u102 102),Z2029,Z2029⟩,⟨(R Z2696 u100 100),(R Z6094 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z480 u26 26),Z3749,(R Z7087 u88 88),(R Z480 u26 26)⟩,⟨Z1363,(R (R Z4874 u102 102) u124 124),Z7622,Z1363⟩,⟨(R u44 Z2149 44),(R Z5506 u124 124),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u49 Z2920 49),Z6258,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z712,Z4002,(R Z7187 u82 82),Z712⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z4983 u76 76),Z7745,(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2326,Z5729,Z2326,Z2326⟩,⟨(R u127 Z3154 127),Z6459,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3376,Z6670,(R u68 (R u65 Z63 65) 68)⟩,⟨Z967,(R Z4508 u124 124),Z7370,Z967⟩,⟨Z1897,Z5143,Z1897,Z1897⟩,⟨(R u113 Z2533 113),Z5857,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3602,Z6997,(R u15 Z318 15)⟩,⟨Z1192,(R (R Z4742 u76 76) u102 102),(R Z7543 u88 88),Z1192⟩,⟨Z2045,Z5292,Z2045,Z2045⟩,⟨Z2764,Z6131,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z529 15),Z3813,Z7109,(R u15 Z529 15)⟩,⟨Z1399,Z4893,Z7649,Z1399⟩,⟨Z2181,(R Z5618 u102 102),Z2181,Z2181⟩,⟨Z2965,Z6311,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z734 15),(R Z4062 u76 76),(R Z7221 u82 82),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5004 u76 76),Z7769,(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2355,Z5749,Z2355,Z2355⟩,⟨Z3198,Z6522,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3455,(R Z6884 u82 82),(R u65 Z130 65)⟩,⟨(R u68 Z1006 68),Z4552,Z7437,(R u68 Z1006 68)⟩,⟨Z1933,Z5172,Z1933,Z1933⟩,⟨(R u49 Z2549 49),Z5879,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z377,Z3645,(R Z7020 u118 118),Z377⟩,⟨(R u90 Z1264 90),Z4772,Z7567,(R u90 Z1264 90)⟩,⟨Z2083,Z5440,Z2083,Z2083⟩,⟨(R u127 Z2837 127),(R Z6170 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z643,Z3848,Z7131,Z643⟩,⟨(R u90 Z1431 90),(R Z4914 u76 76),(R Z7671 u118 118),(R u90 Z1431 90)⟩,⟨(R Z2238 u108 108),(R Z5654 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3012 u124 124),(R Z6371 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4108 u76 76),(R Z7248 u82 82),(R u15 Z759 15)⟩,⟨(R Z1653 u88 88),(R Z5031 u76 76),(R Z7806 u118 118),(R Z1653 u88 88)⟩,⟨Z2371,(R Z5801 u102 102),Z2371,Z2371⟩,⟨(R u63 Z3237 63),(R Z6562 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3500,(R Z6914 u82 82),(R u65 Z221 65)⟩,⟨Z1063,Z4652,(R Z7500 u88 88),Z1063⟩,⟨Z1999,Z5191,Z1999,Z1999⟩,⟨(R u113 Z2624 113),Z6058,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3699,(R Z7050 u82 82),(R u1 Z423 1)⟩,⟨(R u90 Z1330 90),(R Z4836 u124 124),Z7599,(R u90 Z1330 90)⟩,⟨Z2133,(R Z5476 u102 102),Z2133,Z2133⟩,⟨Z2881,(R Z6211 u82 82),Z2881,Z2881⟩⟩,⟨⟨Z690,Z3879,Z7157,Z690⟩,⟨Z1495,(R Z4936 u76 76),Z7709,Z1495⟩,⟨(R u44 (R u36 Z2256 36) 44),Z5697,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3084,Z6411,Z3084,Z3084⟩⟩,⟨⟨Z811,Z4238,(R Z7274 u82 82),Z811⟩,⟨Z1737,(R (R Z5049 u76 76) u124 124),Z7839,Z1737⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5817,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),Z6598,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3265 63),Z6607,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4328,(R Z7282 u82 82),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1763 u102 102),(R (R Z5054 u76 76) u124 124),(R Z7852 u118 118),(R Z1763 u102 102)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5824,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3519,(R Z6947 u88 88),(R u65 Z233 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z4676,(R Z7506 u88 88),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2007,Z5218,Z2007,Z2007⟩,⟨(R u113 Z2636 113),Z6070,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3730,Z7065,(R u65 Z441 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4852,Z7606,(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u44 Z2138 44),Z5491,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2891,(R (R Z6226 u82 82) u118 118),Z2891,Z2891⟩⟩,⟨⟨Z695,Z3884,Z7169,Z695⟩,⟨Z1503,(R Z4958 u76 76),Z7727,Z1503⟩,⟨(R u44 Z2261 44),Z5704,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u44 Z3091 44),Z6426,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3316 u124 124),Z6644,(R u65 Z30 65)⟩,⟨Z941,Z4454,Z7333,Z941⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5116,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2515 49),Z5843,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3572,Z6972,(R u86 Z287 86)⟩,⟨Z1168,Z4718,(R (R Z7529 u88 88) u118 118),Z1168⟩,⟨Z2034,Z5265,Z2034,Z2034⟩,⟨(R u49 Z2701 49),(R Z6103 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z485 u26 26),Z3761,(R (R Z7093 u88 88) u118 118),(R Z485 u26 26)⟩,⟨Z1370,Z4879,(R Z7632 u118 118),Z1370⟩,⟨Z2154,Z5591,Z2154,Z2154⟩,⟨Z2935,Z6271,Z2935,Z2935⟩⟩,⟨⟨Z718,Z4022,(R (R Z7206 u82 82) u88 88),Z718⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z4989 u76 76) u124 124),(R Z7752 u118 118),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2338,(R Z5736 u124 124),Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z6478,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z88,Z3397,(R Z6694 u118 118),Z88⟩,⟨Z974,Z4524,(R Z7381 u118 118),Z974⟩,⟨(R Z1918 u102 102),(R Z5157 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2538 113),(R Z5862 u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3617,Z7002,(R u79 Z335 79)⟩,⟨(R Z1203 u22 22),(R Z4747 u76 76),(R Z7549 u88 88),(R Z1203 u22 22)⟩,⟨Z2050,Z5300,Z2050,Z2050⟩,⟨(R Z2777 u22 22),Z6142,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z556 79),Z3826,(R Z7116 u118 118),(R u79 Z556 79)⟩,⟨Z1404,Z4898,Z7656,Z1404⟩,⟨(R Z2186 u108 108),(R (R Z5623 u102 102) u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2988 u26 26),Z6335,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4080 u76 76),(R Z7229 u82 82),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5009 u76 76),(R Z7780 u118 118),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2360,(R Z5790 u102 102),Z2360,Z2360⟩,⟨Z3203,Z6538,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3463,Z6894,(R (R u68 Z190 68) u100 100)⟩,⟨(R Z1044 u22 22),(R Z4606 u102 102),Z7465,(R Z1044 u22 22)⟩,⟨Z1938,Z5179,Z1938,Z1938⟩,⟨(R u113 Z2575 113),Z5943,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u68 Z386 68),Z3665,(R Z7032 u118 118),(R u68 Z386 68)⟩,⟨Z1277,Z4800,Z7577,Z1277⟩,⟨Z2108,Z5451,Z2108,Z2108⟩,⟨(R u127 Z2849 127),(R Z6186 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z656 79),Z3860,Z7138,(R u79 Z656 79)⟩,⟨Z1465,(R (R Z4919 u76 76) u124 124),Z7682,Z1465⟩,⟨(R u44 Z2245 44),Z5662,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3031 63),(R Z6379 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4120 u76 76),(R (R Z7255 u82 82) u118 118),(R u15 Z764 15)⟩,⟨Z1659,(R Z5037 u76 76),(R Z7817 u118 118),Z1659⟩,⟨Z2381,(R Z5806 u102 102),Z2381,Z2381⟩,⟨(R u63 Z3244 63),Z6571,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3269 63),Z6619,(R u1 Z18 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4346,(R Z7291 u82 82),(R (R Z886 u22 22) u26 26)⟩,⟨Z1808,Z5060,Z1808,Z1808⟩,⟨Z2478,Z5829,Z2478,Z2478⟩⟩,⟨⟨Z244,Z3536,(R Z6951 u88 88),Z244⟩,⟨Z1129,Z4684,(R Z7511 u88 88),Z1129⟩,⟨Z2016,Z5244,Z2016,Z2016⟩,⟨(R u36 Z2664 36),Z6079,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z450 65),Z3738,Z7075,(R u65 Z450 65)⟩,⟨Z1344,Z4858,Z7612,Z1344⟩,⟨Z2142,Z5496,Z2142,Z2142⟩,⟨(R (R Z2908 u88 88) u118 118),Z6234,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z704,(R Z3976 u76 76),(R (R Z7174 u82 82) u88 88),Z704⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z4962 u76 76),Z7734,(R (R Z1521 u22 22) u26 26)⟩,⟨Z2300,(R Z5718 u102 102),Z2300,Z2300⟩,⟨(R u63 Z3126 63),(R Z6442 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3323,Z6651,(R u1 Z40 1)⟩,⟨Z951,Z4472,Z7346,Z951⟩,⟨Z1871,Z5126,Z1871,Z1871⟩,⟨(R u113 Z2526 113),Z5849,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3582,Z6978,(R u15 Z302 15)⟩,⟨(R Z1180 u88 88),(R Z4732 u124 124),(R Z7533 u88 88),(R Z1180 u88 88)⟩,⟨Z2038,(R Z5280 u102 102),Z2038,Z2038⟩,⟨(R u49 Z2719 49),(R Z6114 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3765,Z7099,(R u90 Z502 90)⟩,⟨Z1387,Z4885,Z7639,Z1387⟩,⟨Z2168,Z5601,Z2168,Z2168⟩,⟨(R u113 Z2947 113),(R Z6286 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z722,Z4034,(R (R Z7212 u82 82) u88 88),Z722⟩,⟨(R u86 Z1541 86),(R Z4995 u76 76),Z7758,(R u86 Z1541 86)⟩,⟨Z2344,(R Z5741 u124 124),Z2344,Z2344⟩,⟨Z3186,(R Z6487 u118 118),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3418,(R Z6702 u118 118),(R u68 (R u65 Z116 65) 68)⟩,⟨Z981,Z4536,Z7396,Z981⟩,⟨Z1925,(R Z5161 u102 102),Z1925,Z1925⟩,⟨(R u49 Z2542 49),(R Z5866 u124 124),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3632,Z7009,(R u79 Z344 79)⟩,⟨Z1235,Z4751,(R (R Z7555 u88 88) u118 118),Z1235⟩,⟨Z2076,(R Z5308 u124 124),Z2076,Z2076⟩,⟨(R u63 Z2808 63),Z6154,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u44 Z581 44),Z3831,Z7120,(R u44 Z581 44)⟩,⟨Z1414,(R Z4904 u76 76),Z7661,Z1414⟩,⟨(R u44 Z2191 44),(R Z5636 u124 124),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2997,(R Z6354 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4088 u76 76) u102 102),(R Z7235 u82 82),(R u79 Z747 79)⟩,⟨Z1617,(R (R Z5022 u76 76) u102 102),(R Z7794 u118 118),Z1617⟩,⟨Z2364,(R (R Z5794 u102 102) u124 124),Z2364,Z2364⟩,⟨Z3226,Z6546,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z194,Z3488,(R Z6901 u82 82),Z194⟩,⟨Z1049,(R (R Z4616 u102 102) u124 124),(R Z7472 u118 118),Z1049⟩,⟨Z1942,Z5183,Z1942,Z1942⟩,⟨(R u49 Z2598 49),(R Z6035 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u68 Z397 68),Z3677,(R Z7037 u82 82),(R u68 Z397 68)⟩,⟨(R u90 Z1317 90),Z4807,Z7590,(R u90 Z1317 90)⟩,⟨Z2113,Z5458,Z2113,Z2113⟩,⟨Z2859,(R Z6198 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z660 79),Z3868,Z7149,(R u79 Z660 79)⟩,⟨Z1471,(R Z4925 u76 76),Z7686,Z1471⟩,⟨(R u44 Z2249 44),(R (R Z5678 u102 102) u124 124),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3057 127),(R (R Z6394 u88 88) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4164,(R Z7262 u82 82),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5041 u76 76),Z7822,(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2390,(R Z5810 u102 102),Z2390,Z2390⟩,⟨(R u127 Z3250 127),Z6579,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3273 63),Z6626,(R u65 Z22 65)⟩,⟨Z917,Z4356,(R Z7313 u88 88),Z917⟩,⟨(R Z1814 u100 100),Z5070,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2502 u108 108),(R Z5833 u124 124),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z258,Z3546,(R Z6956 u88 88),Z258⟩,⟨Z1135,Z4694,(R Z7519 u88 88),Z1135⟩,⟨Z2025,Z5251,Z2025,Z2025⟩,⟨Z2680,Z6090,Z2680,Z2680⟩⟩,⟨⟨Z460,Z3745,(R Z7084 u88 88),Z460⟩,⟨Z1355,(R Z4871 u102 102),Z7617,Z1355⟩,⟨Z2146,Z5503,Z2146,Z2146⟩,⟨Z2912,Z6250,Z2912,Z2912⟩⟩,⟨⟨Z708,Z3992,(R Z7180 u82 82),Z708⟩,⟨(R u90 Z1527 90),(R Z4979 u76 76),Z7740,(R u90 Z1527 90)⟩,⟨Z2317,(R Z5722 u102 102),Z2317,Z2317⟩,⟨(R u127 Z3151 127),Z6450,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3366,Z6663,(R u1 Z44 1)⟩,⟨Z964,Z4498,(R Z7360 u118 118),Z964⟩,⟨Z1893,(R Z5136 u124 124),Z1893,Z1893⟩,⟨(R u113 Z2530 113),Z5853,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3593,Z6989,(R u15 Z314 15)⟩,⟨Z1189,(R Z4738 u76 76),(R Z7539 u88 88),Z1189⟩,⟨(R u36 Z2042 36),Z5286,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u113 Z2744 113),Z6123,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z512,Z3794,Z7106,Z512⟩,⟨Z1392,Z4890,Z7644,Z1392⟩,⟨Z2172,Z5605,Z2172,Z2172⟩,⟨(R u113 Z2956 113),Z6298,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4044 u124 124),(R Z7218 u82 82),(R u15 Z728 15)⟩,⟨(R u90 Z1545 90),(R (R Z5000 u76 76) u124 124),(R Z7766 u118 118),(R u90 Z1545 90)⟩,⟨Z2350,Z5746,Z2350,Z2350⟩,⟨Z3195,Z6506,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3446,Z6707,(R u65 Z127 65)⟩,⟨(R Z995 u4 4),(R Z4546 u124 124),Z7416,(R Z995 u4 4)⟩,⟨Z1930,Z5166,Z1930,Z1930⟩,⟨(R u49 Z2546 49),Z5870,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z356,Z3641,Z7015,Z356⟩,⟨(R Z1259 u26 26),Z4762,(R (R Z7564 u88 88) u118 118),(R Z1259 u26 26)⟩,⟨(R Z2080 u102 102),(R Z5312 u124 124),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u63 Z2824 63),(R Z6162 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z622 15),Z3843,(R Z7126 u118 118),(R u15 Z622 15)⟩,⟨(R u90 Z1421 90),(R Z4910 u76 76),Z7666,(R u90 Z1421 90)⟩,⟨Z2235,(R Z5648 u124 124),Z2235,Z2235⟩,⟨(R u90 Z3009 90),(R Z6366 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4100 u76 76),(R Z7241 u82 82),(R u79 Z752 79)⟩,⟨Z1630,(R (R Z5026 u76 76) u102 102),(R Z7801 u118 118),Z1630⟩,⟨Z2368,(R Z5798 u102 102),Z2368,Z2368⟩,⟨(R u63 Z3232 63),Z6558,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3495,(R Z6908 u82 82),(R u1 Z211 1)⟩,⟨(R u86 Z1057 86),Z4638,(R Z7491 u88 88),(R u86 Z1057 86)⟩,⟨Z1950,(R Z5188 u124 124),Z1950,Z1950⟩,⟨(R u113 Z2621 113),Z6050,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3686,(R Z7043 u82 82),(R u1 Z411 1)⟩,⟨(R u90 Z1324 90),Z4812,(R Z7595 u118 118),(R u90 Z1324 90)⟩,⟨Z2125,Z5463,Z2125,Z2125⟩,⟨Z2875,(R Z6206 u82 82),Z2875,Z2875⟩⟩,⟨⟨Z683,Z3876,Z7154,Z683⟩,⟨Z1491,(R Z4933 u76 76),Z7701,Z1491⟩,⟨(R u44 (R u36 Z2253 36) 44),Z5692,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R Z3068 u124 124),Z6402,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z792 79),Z4178,(R (R Z7270 u82 82) u118 118),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5046 u76 76),(R Z7830 u118 118),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2399 u102 102),(R (R Z5814 u102 102) u124 124),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3254 127),Z6592,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3294 127),Z6638,(R u65 Z26 65)⟩,⟨Z937,(R Z4364 u124 124),Z7326,Z937⟩,⟨(R u36 Z1821 36),Z5098,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2509 49),Z5839,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3553,Z6961,(R Z272 u22 22)⟩,⟨Z1153,Z4710,(R Z7523 u88 88),Z1153⟩,⟨Z2030,Z5260,Z2030,Z2030⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6095 u118 118),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z481,Z3756,(R Z7088 u88 88),Z481⟩,⟨Z1364,(R Z4875 u102 102),Z7627,Z1364⟩,⟨(R u44 Z2150 44),Z5507,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u49 Z2921 49),Z6259,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z714,Z4006,(R Z7189 u82 82),Z714⟩,⟨(R u90 Z1532 90),(R Z4984 u76 76),(R Z7746 u118 118),(R u90 Z1532 90)⟩,⟨Z2327,(R Z5730 u124 124),Z2327,Z2327⟩,⟨(R u127 Z3162 127),Z6462,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3378,Z6671,(R u68 (R u65 Z65 65) 68)⟩,⟨Z969,Z4512,Z7374,Z969⟩,⟨Z1911,Z5144,Z1911,Z1911⟩,⟨(R u113 Z2534 113),(R Z5858 u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3613,Z6998,(R u15 Z320 15)⟩,⟨Z1199,(R Z4743 u76 76),(R (R Z7544 u88 88) u118 118),Z1199⟩,⟨Z2046,Z5294,Z2046,Z2046⟩,⟨Z2767,Z6134,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z531 15),Z3814,Z7110,(R u15 Z531 15)⟩,⟨Z1400,Z4894,(R Z7650 u118 118),Z1400⟩,⟨Z2182,(R Z5619 u102 102),Z2182,Z2182⟩,⟨Z2966,Z6318,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z735 15),(R Z4064 u76 76),(R Z7224 u82 82),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5005 u76 76),Z7772,(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2356,(R Z5750 u124 124),Z2356,Z2356⟩,⟨Z3199,(R Z6526 u118 118),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3456,(R Z6887 u88 88),(R u68 Z173 68)⟩,⟨(R u68 Z1016 68),(R Z4594 u102 102),Z7446,(R u68 Z1016 68)⟩,⟨Z1934,Z5174,Z1934,Z1934⟩,⟨(R u49 Z2550 49),Z5883,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z378 u4 4),Z3647,Z7021,(R Z378 u4 4)⟩,⟨(R u90 Z1265 90),(R Z4775 u102 102),Z7568,(R u90 Z1265 90)⟩,⟨Z2084,(R Z5441 u124 124),Z2084,Z2084⟩,⟨(R u127 Z2840 127),(R Z6174 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z645 79),Z3849,Z7133,(R u79 Z645 79)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z4915 u76 76),Z7672,(R (R Z1445 u76 76) u124 124)⟩,⟨(R Z2240 u108 108),Z5656,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,(R Z6373 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z760 15),(R Z4112 u76 76),(R Z7249 u82 82),(R u15 Z760 15)⟩,⟨(R Z1654 u88 88),(R Z5032 u76 76),Z7812,(R Z1654 u88 88)⟩,⟨Z2375,(R Z5802 u102 102),Z2375,Z2375⟩,⟨(R u63 Z3238 63),(R Z6563 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3505,(R (R Z6915 u82 82) u118 118),(R u65 Z225 65)⟩,⟨Z1075,Z4658,(R Z7502 u88 88),Z1075⟩,⟨Z2001,(R Z5192 u124 124),Z2001,Z2001⟩,⟨(R u113 Z2632 113),Z6062,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3701,(R (R Z7051 u82 82) u118 118),(R u1 Z426 1)⟩,⟨(R u90 Z1333 90),Z4838,Z7601,(R u90 Z1333 90)⟩,⟨Z2134,(R Z5477 u102 102),Z2134,Z2134⟩,⟨Z2882,(R Z6218 u82 82),Z2882,Z2882⟩⟩,⟨⟨Z691,Z3880,Z7159,Z691⟩,⟨Z1496,(R Z4953 u76 76),Z7714,Z1496⟩,⟨(R u44 (R u36 Z2257 36) 44),Z5698,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u44 Z3085 44),Z6412,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4318,(R Z7275 u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1758,(R Z5050 u76 76),(R Z7840 u118 118),Z1758⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5818,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),Z6599,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3266 63),Z6614,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4334 u102 102),(R Z7287 u82 82),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,(R Z5055 u76 76),Z1765,Z1765⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5826 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3521,(R Z6948 u88 88),(R u65 Z237 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z4678,(R Z7508 u88 88),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2009,(R Z5220 u124 124),Z2009,Z2009⟩,⟨Z2645,Z6071,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z446 65),Z3733,Z7067,(R u65 Z446 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z4853,Z7608,(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u44 Z2139 44),(R Z5492 u124 124),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2902,(R (R Z6227 u82 82) u118 118),Z2902,Z2902⟩⟩,⟨⟨Z696,Z3885,(R Z7170 u118 118),Z696⟩,⟨Z1504,(R Z4959 u76 76),(R Z7730 u118 118),Z1504⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z5705 u124 124),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3093,Z6434,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R Z6646 u118 118),(R u65 Z32 65)⟩,⟨Z948,Z4456,Z7334,Z948⟩,⟨(R u36 Z1830 36),(R Z5118 u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2518 49),Z5844,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3575,Z6974,(R u86 Z290 86)⟩,⟨(R Z1176 u88 88),(R Z4722 u124 124),(R Z7530 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2035 36),(R Z5266 u124 124),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2705 49),Z6106,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3762,(R Z7094 u88 88),(R u90 Z491 90)⟩,⟨Z1375,(R Z4881 u124 124),Z7633,Z1375⟩,⟨Z2155,(R Z5596 u124 124),Z2155,Z2155⟩,⟨(R u113 Z2940 113),Z6278,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z719,Z4024,(R (R Z7207 u82 82) u88 88),Z719⟩,⟨(R u90 Z1538 90),(R Z4990 u76 76),Z7753,(R u90 Z1538 90)⟩,⟨Z2339,Z5737,Z2339,Z2339⟩,⟨Z3175,Z6479,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3399,(R Z6695 u118 118),(R u1 Z102 1)⟩,⟨Z975,Z4527,Z7382,Z975⟩,⟨(R Z1919 u102 102),(R Z5158 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2539 113),Z5863,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3618,Z7005,(R u79 Z340 79)⟩,⟨(R Z1204 u22 22),(R Z4748 u76 76),(R (R Z7550 u88 88) u118 118),(R Z1204 u22 22)⟩,⟨Z2064,(R Z5301 u124 124),Z2064,Z2064⟩,⟨(R Z2778 u22 22),Z6143,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z557 79),Z3827,Z7117,(R u79 Z557 79)⟩,⟨Z1411,(R Z4899 u124 124),Z7657,Z1411⟩,⟨Z2187,(R Z5624 u102 102),Z2187,Z2187⟩,⟨(R Z2989 u26 26),(R Z6342 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4085 u76 76) u102 102),(R Z7230 u82 82),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5010 u76 76) u124 124),Z7781,(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2361,(R Z5791 u102 102),Z2361,Z2361⟩,⟨Z3222,Z6539,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3464,Z6898,(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨(R Z1045 u22 22),(R Z4608 u102 102),(R Z7466 u118 118),(R Z1045 u22 22)⟩,⟨Z1939,Z5180,Z1939,Z1939⟩,⟨(R (R Z2593 u82 82) u118 118),Z6030,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u68 Z390 68),Z3666,(R Z7034 u118 118),(R u68 Z390 68)⟩,⟨Z1280,Z4801,Z7581,Z1280⟩,⟨Z2109,(R Z5452 u124 124),Z2109,Z2109⟩,⟨(R u127 Z2850 127),(R Z6190 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z657 79),Z3861,(R Z7143 u118 118),(R u79 Z657 79)⟩,⟨Z1468,(R Z4920 u76 76),(R Z7683 u118 118),Z1468⟩,⟨(R u44 Z2246 44),(R Z5673 u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3036 63),(R Z6386 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4130,(R Z7256 u82 82),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5038 u76 76),Z7819,(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2384,(R Z5807 u102 102),Z2384,Z2384⟩,⟨(R u63 Z3247 63),Z6574,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3270 63),Z6620,(R u65 Z19 65)⟩,⟨(R Z887 u22 22),Z4348,(R (R Z7292 u82 82) u118 118),(R Z887 u22 22)⟩,⟨Z1809,Z5062,Z1809,Z1809⟩,⟨Z2494,(R Z5830 u124 124),Z2494,Z2494⟩⟩,⟨⟨Z247,Z3540,(R Z6952 u88 88),Z247⟩,⟨Z1130,(R Z4686 u124 124),(R Z7513 u88 88),Z1130⟩,⟨Z2019,(R Z5245 u124 124),Z2019,Z2019⟩,⟨Z2665,Z6086,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z452 65),Z3739,Z7079,(R u65 Z452 65)⟩,⟨Z1345,(R Z4868 u102 102),Z7614,Z1345⟩,⟨Z2143,(R Z5497 u124 124),Z2143,Z2143⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6238 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z705,Z3978,(R Z7176 u82 82),Z705⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z4963 u76 76),Z7737,(R (R Z1522 u22 22) u26 26)⟩,⟨Z2303,(R Z5719 u102 102),Z2303,Z2303⟩,⟨(R u63 Z3127 63),Z6445,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3324,Z6658,(R u1 Z41 1)⟩,⟨Z952,Z4482,Z7350,Z952⟩,⟨Z1873,(R Z5129 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2527 113),(R Z5850 u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3585,Z6979,(R u15 Z305 15)⟩,⟨Z1181,(R Z4733 u76 76),(R Z7536 u88 88),Z1181⟩,⟨Z2039,(R Z5281 u102 102),Z2039,Z2039⟩,⟨(R u113 Z2738 113),(R Z6115 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3771,Z7100,(R u90 Z504 90)⟩,⟨Z1388,Z4886,Z7640,Z1388⟩,⟨Z2169,Z5602,Z2169,Z2169⟩,⟨(R u113 Z2952 113),(R Z6287 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z723,Z4036,(R (R (R Z7213 u82 82) u88 88) u118 118),Z723⟩,⟨Z1542,(R Z4997 u76 76),Z7763,Z1542⟩,⟨Z2345,Z5742,Z2345,Z2345⟩,⟨Z3188,Z6490,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3420,(R Z6703 u118 118),(R u68 (R u65 Z117 65) 68)⟩,⟨Z983,Z4538,(R Z7404 u88 88),Z983⟩,⟨Z1927,(R Z5162 u102 102),Z1927,Z1927⟩,⟨(R u49 Z2543 49),Z5867,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3635,Z7012,(R u79 Z346 79)⟩,⟨Z1247,Z4753,(R Z7561 u88 88),Z1247⟩,⟨(R (R Z2077 u100 100) u102 102),Z5309,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z2811 63),Z6155,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z586 u4 4),Z3832,Z7121,(R Z586 u4 4)⟩,⟨(R Z1416 u26 26),(R Z4906 u76 76),Z7663,(R Z1416 u26 26)⟩,⟨Z2229,Z5637,Z2229,Z2229⟩,⟨(R u90 Z2998 90),(R Z6358 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4092 u76 76),(R (R Z7236 u82 82) u118 118),(R u79 Z748 79)⟩,⟨Z1624,(R (R Z5023 u76 76) u102 102),(R Z7796 u118 118),Z1624⟩,⟨Z2365,(R Z5795 u102 102),Z2365,Z2365⟩,⟨(R Z3227 u118 118),Z6547,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3489,(R (R Z6903 u82 82) u88 88),(R u1 Z195 1)⟩,⟨(R u86 Z1051 86),Z4630,Z7473,(R u86 Z1051 86)⟩,⟨Z1943,(R Z5185 u124 124),Z1943,Z1943⟩,⟨(R u49 Z2607 49),Z6038,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3680,(R (R Z7039 u82 82) u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1318 90),Z4808,Z7591,(R u90 Z1318 90)⟩,⟨Z2116,Z5460,Z2116,Z2116⟩,⟨Z2863,(R Z6199 u82 82),Z2863,Z2863⟩⟩,⟨⟨Z669,Z3873,(R Z7150 u118 118),Z669⟩,⟨Z1478,(R Z4926 u76 76),(R Z7687 u118 118),Z1478⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z5679 u102 102),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3061 127),(R (R Z6395 u88 88) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4168,(R Z7265 u82 82),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5042 u76 76),Z7827,(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2393,(R Z5811 u102 102),Z2393,Z2393⟩,⟨(R u127 Z3251 127),Z6587,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3274 63),Z6627,(R u65 Z23 65)⟩,⟨Z922,Z4358,(R Z7317 u88 88),Z922⟩,⟨(R Z1815 u100 100),Z5091,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2503 u108 108),(R Z5835 u124 124),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z262,Z3547,(R (R Z6957 u88 88) u118 118),Z262⟩,⟨Z1136,Z4696,(R (R Z7520 u88 88) u118 118),Z1136⟩,⟨Z2027,Z5254,Z2027,Z2027⟩,⟨Z2686,Z6091,Z2686,Z2686⟩⟩,⟨⟨Z470,Z3746,(R Z7085 u88 88),Z470⟩,⟨Z1356,(R Z4872 u102 102),Z7620,Z1356⟩,⟨(R u44 Z2147 44),(R Z5504 u124 124),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u49 Z2914 49),Z6254,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z709,Z3998,(R Z7181 u82 82),Z709⟩,⟨(R u86 Z1528 86),(R Z4980 u76 76),Z7741,(R u86 Z1528 86)⟩,⟨Z2318,(R (R Z5723 u102 102) u124 124),Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z6454,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,(R Z6666 u118 118),(R u1 Z45 1)⟩,⟨Z965,Z4500,Z7362,Z965⟩,⟨Z1894,(R Z5139 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2531 113),Z5854,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3595,Z6993,(R u15 Z315 15)⟩,⟨Z1190,(R Z4739 u76 76),(R Z7540 u88 88),Z1190⟩,⟨(R u36 Z2043 36),Z5289,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u113 Z2745 113),Z6126,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3797,Z7107,(R u15 Z518 15)⟩,⟨Z1393,Z4891,Z7645,Z1393⟩,⟨Z2179,(R Z5606 u124 124),Z2179,Z2179⟩,⟨(R u113 Z2958 113),Z6302,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z730 15),Z4046,(R Z7219 u82 82),(R u15 Z730 15)⟩,⟨(R u86 Z1546 86),(R Z5001 u76 76),Z7767,(R u86 Z1546 86)⟩,⟨Z2351,Z5747,Z2351,Z2351⟩,⟨Z3196,Z6518,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,(R Z6710 u118 118),(R u65 Z128 65)⟩,⟨(R u68 Z1004 68),(R Z4548 u124 124),Z7420,(R u68 Z1004 68)⟩,⟨Z1931,Z5169,Z1931,Z1931⟩,⟨(R u49 Z2547 49),(R Z5871 u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z375 u4 4),Z3642,Z7018,(R Z375 u4 4)⟩,⟨(R Z1260 u26 26),Z4764,(R Z7565 u88 88),(R Z1260 u26 26)⟩,⟨(R Z2081 u100 100),Z5432,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2826 63),(R Z6163 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z632 15),Z3845,Z7129,(R u15 Z632 15)⟩,⟨(R u90 Z1422 90),(R (R Z4912 u76 76) u102 102),Z7669,(R u90 Z1422 90)⟩,⟨(R Z2236 u108 108),(R Z5650 u124 124),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u90 Z3010 90),(R Z6367 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4104 u76 76),(R Z7244 u82 82),(R u79 Z754 79)⟩,⟨Z1631,(R (R (R Z5027 u76 76) u102 102) u124 124),Z7802,Z1631⟩,⟨Z2369,(R Z5799 u102 102),Z2369,Z2369⟩,⟨(R u63 Z3234 63),Z6559,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3496,(R Z6909 u82 82),(R u1 Z213 1)⟩,⟨(R u86 Z1058 86),(R Z4644 u124 124),(R Z7494 u88 88),(R u86 Z1058 86)⟩,⟨Z1977,Z5189,Z1977,Z1977⟩,⟨(R u113 Z2622 113),Z6054,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3688,(R Z7045 u82 82),(R u1 Z414 1)⟩,⟨(R u90 Z1326 90),Z4827,Z7596,(R u90 Z1326 90)⟩,⟨Z2130,(R Z5473 u102 102),Z2130,Z2130⟩,⟨Z2878,(R Z6207 u82 82),Z2878,Z2878⟩⟩,⟨⟨Z688,Z3877,Z7155,Z688⟩,⟨Z1493,(R Z4934 u76 76),(R Z7703 u118 118),Z1493⟩,⟨(R u44 Z2254 44),Z5694,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3080,Z6406,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z793 79),(R Z4184 u124 124),(R Z7271 u82 82),(R u79 Z793 79)⟩,⟨Z1712,(R Z5047 u76 76),Z7831,Z1712⟩,⟨(R Z2400 u102 102),(R Z5815 u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3256 127),(R Z6594 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3298 127),Z6639,(R u65 Z27 65)⟩,⟨Z938,Z4366,Z7329,Z938⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5099,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2510 49),Z5840,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3555,Z6962,(R u86 Z276 86)⟩,⟨Z1154,Z4712,(R Z7524 u88 88),Z1154⟩,⟨(R u36 Z2031 36),Z5261,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6098,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R Z482 u26 26),Z3758,(R Z7089 u88 88),(R Z482 u26 26)⟩,⟨Z1366,Z4876,Z7629,Z1366⟩,⟨(R u44 Z2151 44),(R Z5508 u124 124),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u49 Z2927 49),Z6262,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z715,Z4008,(R Z7195 u82 82),Z715⟩,⟨(R u90 Z1533 90),(R Z4986 u76 76),Z7747,(R u90 Z1533 90)⟩,⟨Z2328,Z5732,Z2328,Z2328⟩,⟨(R u127 Z3163 127),Z6466,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,Z6690,(R u65 Z66 65)⟩,⟨Z970,(R Z4518 u102 102),(R Z7375 u118 118),Z970⟩,⟨Z1912,Z5145,Z1912,Z1912⟩,⟨(R u113 Z2535 113),Z5859,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3614,(R Z6999 u118 118),(R u79 Z328 79)⟩,⟨Z1200,(R Z4744 u76 76),(R Z7545 u88 88),Z1200⟩,⟨(R u36 Z2047 36),Z5295,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2770,Z6135,Z2770,Z2770⟩⟩,⟨⟨(R u79 Z550 79),Z3816,Z7111,(R u79 Z550 79)⟩,⟨Z1401,Z4895,Z7652,Z1401⟩,⟨(R Z2183 u108 108),(R Z5620 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2977,Z6326,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z737 15),(R Z4072 u76 76),(R Z7226 u82 82),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5006 u76 76),(R Z7774 u118 118),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2357,Z5751,Z2357,Z2357⟩,⟨Z3200,Z6530,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3458,Z6889,(R u68 Z179 68)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4596 u102 102),Z7447,(R (R Z1018 u82 82) u88 88)⟩,⟨Z1935,(R Z5176 u124 124),Z1935,Z1935⟩,⟨(R u49 Z2551 49),Z5891,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z379 u4 4),Z3649,Z7024,(R Z379 u4 4)⟩,⟨(R u90 Z1267 90),Z4777,Z7569,(R u90 Z1267 90)⟩,⟨Z2104,Z5443,Z2104,Z2104⟩,⟨(R u127 Z2841 127),(R Z6175 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z646 79),Z3854,Z7134,(R u79 Z646 79)⟩,⟨Z1447,(R Z4916 u76 76),Z7674,Z1447⟩,⟨Z2241,Z5659,Z2241,Z2241⟩,⟨(R u63 Z3019 63),(R Z6374 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4114 u76 76) u124 124),(R Z7250 u82 82),(R u15 Z761 15)⟩,⟨Z1655,(R Z5033 u76 76),(R Z7813 u118 118),Z1655⟩,⟨Z2377,(R Z5803 u102 102),Z2377,Z2377⟩,⟨(R u63 Z3239 63),Z6566,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3512,(R Z6916 u82 82),(R u65 Z226 65)⟩,⟨(R u86 Z1110 86),Z4660,(R Z7503 u88 88),(R u86 Z1110 86)⟩,⟨Z2002,Z5209,Z2002,Z2002⟩,⟨(R u113 Z2633 113),Z6063,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3703,(R Z7052 u82 82),(R u65 Z434 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z4842,Z7602,(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2135,(R Z5478 u102 102),Z2135,Z2135⟩,⟨Z2883,(R Z6219 u82 82),Z2883,Z2883⟩⟩,⟨⟨Z692,Z3881,(R Z7161 u118 118),Z692⟩,⟨Z1497,(R Z4954 u76 76),Z7715,Z1497⟩,⟨(R u44 Z2258 44),(R Z5700 u124 124),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3086,Z6414,Z3086,Z3086⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4322,(R (R Z7276 u82 82) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5051 u76 76),(R Z7842 u118 118),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5819,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z6602,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36336 ok36336)
