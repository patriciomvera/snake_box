import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s24582 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667175669776) (lf 57349) (lf 57349)) (node (lf 26941189349415) (lf 7896134310629814681664) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725718605853) (lf 8117414159328276348964) (lf 68725718605853) (lf 68725718605853)) (lf 8658067569)) (node (node (lf 1140973575) (lf 981880382318559256) (lf 1140973575) (lf 1140973575)) (node (lf 135801968418983) (lf 1004396186398179364) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315726437) (lf 97863514603568) (lf 7315726437) (lf 7315726437)) (lf 3326257)) (node (node (lf 10330573028832560988180) (lf 13825802318) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1135012671898730652) (lf 1004413779926663224) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911055) (lf 6980042832) (lf 16040911055) (lf 16040911055)) (lf 3342697)) (node (node (lf 1318945) (lf 123159127523406) (lf 1318945) (lf 1318945)) (node (lf 12322920488879339945998) (lf 76972793987084) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 17249018041) (lf 113260973285454))) (node (node (node (lf 4630618117) (lf 8855220860888101011472) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622097) (lf 8855419053356566134862) (lf 35737416622097) (lf 35737416622097)) (node (lf 16980386013) (lf 8707854084876131860516) (lf 16980386013) (lf 16980386013)) (lf 17248952545)) (node (node (lf 44533509398541) (lf 1008919572671741976) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524816023577) (lf 122606553071652) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023655) (lf 6979878960) (lf 2023655) (lf 2023655)) (lf 3473729)) (node (node (lf 14698373275) (lf 1080966176425508922) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241712) (lf 6979878975) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 140753663541484) (lf 3187075)) (node (node (lf 15101075617) (lf 138554572243056) (lf 15101075617) (lf 15101075617)) (node (lf 12470512451469747699730) (lf 81369766428692) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2072701) (lf 837769597188259894))) (node (node (node (lf 1138699) (lf 8855401004873196158992) (lf 1138699) (lf 1138699)) (node (lf 133603213598867) (lf 1004384090159480844) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827023) (lf 91265371242534) (lf 1827023) (lf 1827023)) (lf 3457297)) (node (node (lf 14161191059) (lf 105563585773596) (lf 14161191059) (lf 14161191059)) (node (lf 94902964506261946789871642) (lf 105014501376038) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16846266603) (lf 8707854092572713254962) (lf 16846266603) (lf 16846266603)) (lf 3490127)) (node (node (lf 121508719730837) (lf 1135039058768003184) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459221259480481796) (lf 14966128728) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2040051) (lf 89619861536784)) (node (node (lf 125355399856260) (lf 9298023799943902789678) (lf 125355399856260) (lf 125355399856260)) (node (lf 65426915254355) (lf 1062930883168305172) (lf 65426915254355) (lf 65426915254355)) (lf 16980484317) (lf 963883580894396494))) (node (node (node (lf 1155085) (lf 136350717116440) (lf 1155085) (lf 1155085)) (node (lf 1387141674337452068) (lf 860278798225293332) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 876647) (lf 828755794488393770) (lf 876647) (lf 876647)) (lf 3473695)) (node (node (lf 1677910023) (lf 8855301932278463594524) (lf 1677910023) (lf 1677910023)) (node (lf 4362575931) (lf 12818645040) (lf 4362575931) (lf 4362575931)) (node (lf 16980484331) (lf 990895278289190972) (lf 16980484331) (lf 16980484331)) (lf 3318163)) (node (node (lf 86441664369572614215221262) (lf 123157516910646) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206509461643) (lf 8707601870102859120652) (lf 129206509461643) (lf 129206509461643)) (lf 16577880279) (lf 100066497314840)) (node (node (lf 12416524455) (lf 9298167915131978907694) (lf 12416524455) (lf 12416524455)) (node (lf 67626206978075) (lf 846766893926055972) (lf 67626206978075) (lf 67626206978075)) (lf 2105591) (lf 9663873040)))) (node (node (node (node (lf 155659) (lf 113259361976336) (lf 155659) (lf 155659)) (node (lf 25841409253391) (lf 8855401031261475225664) (lf 25841409253391) (lf 25841409253391)) (node (lf 1567320846489067548) (lf 90165322743844) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 8658034785)) (node (node (lf 5301723143) (lf 1135002771930857496) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651826838) (lf 1004400584444756004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315693605) (lf 101160975794224) (lf 7315693605) (lf 7315693605)) (lf 3424567)) (node (node (lf 1946378259) (lf 16107503728) (lf 1946378259) (lf 1946378259)) (node (lf 532543) (lf 122607895248952) (lf 532543) (lf 532543)) (lf 1974385) (lf 3342701)) (node (node (lf 6509830173) (lf 123159664394326) (lf 6509830173) (lf 6509830173)) (node (lf 62128917192783) (lf 6936714443421567451156) (lf 62128917192783) (lf 62128917192783)) (lf 8389615675) (lf 136350717468792))) (node (node (node (lf 1155205) (lf 8855256889685120040976) (lf 1155205) (lf 1155205)) (node (lf 1369129474381430800) (lf 9150593980134220103758) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 139103322218653) (lf 846767993437683750) (lf 139103322218653) (lf 139103322218653)) (lf 3162371)) (node (node (lf 82209907429036952849072140) (lf 1080981565829988376) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 136902151184553) (lf 1062939679261450276) (lf 136902151184553) (lf 136902151184553)) (node (lf 13282196226605860044900) (lf 129749620490288) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3178821)) (node (node (lf 51129237020685) (lf 1080969474960392256) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197728441) (lf 129755190755396) (lf 141300197728441) (lf 141300197728441)) (lf 7986896979) (lf 3416479)) (node (node (lf 352291) (lf 8264961095818015064110) (lf 352291) (lf 352291)) (node (lf 14430134419) (lf 828743700665794580) (lf 14430134419) (lf 14430134419)) (lf 14020102025499227553884) (lf 1080963977066709046))) (node (node (node (lf 5033271307) (lf 9150666003643397701648) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376418857106) (lf 1004393985764278284) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 106390194929471084095537232) (lf 91266445082662) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3326229)) (node (node (lf 14161240211) (lf 123155772080156) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 105014769516586) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040943787) (lf 101160975892536) (lf 16040943787) (lf 16040943787)) (lf 3293521)) (node (node (lf 8117414157133615939724) (lf 113261375242286) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15436792014) (lf 129757338239080) (lf 15436792014) (lf 15436792014)) (lf 2040037) (lf 819744752043212816)) (node (node (lf 56628540137479) (lf 8855364992568851546158) (lf 56628540137479) (lf 56628540137479)) (node (lf 12618104422856315822102) (lf 747687701318516772) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 9445872513899808129212) (lf 1117005968225271886))) (node (node (node (lf 1206980094371930122) (lf 12482723864) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339772698647) (lf 105013293121556) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892581) (lf 93463857627178) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 3691175943) (lf 9150512887853136592924) (lf 3691175943) (lf 3691175943)) (node (lf 8389107771) (lf 1004403883919212594) (lf 8389107771) (lf 8389107771)) (node (lf 16980484325) (lf 990895279094595644) (lf 16980484325) (lf 16980484325)) (lf 3473761)) (node (node (lf 1564833) (lf 105565599039546) (lf 1564833) (lf 1564833)) (node (lf 15906463885) (lf 828739301008605196) (lf 15906463885) (lf 15906463885)) (lf 16577650871) (lf 123156241842200)) (node (node (lf 58827831894059) (lf 7600923349557583544374) (lf 58827831894059) (lf 58827831894059)) (node (lf 104576584825608357357895706) (lf 990882084149395492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056439) (lf 927820693310210064)))) (node (node (node (node (lf 1335429) (lf 131951059927056) (lf 1335429) (lf 1335429)) (node (lf 96218744414351) (lf 9150666030031676768320) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709890977949) (lf 1062939679261229092) (lf 123709890977949) (lf 123709890977949)) (lf 8657838145)) (node (node (lf 13892722831) (lf 1080963973643681816) (lf 13892722831) (lf 13892722831)) (node (lf 3825655833) (lf 1004406082002976804) (lf 3825655833) (lf 3825655833)) (node (lf 1876133) (lf 103358656905264) (lf 1876133) (lf 1876133)) (lf 3391803)) (node (node (lf 10537361555) (lf 1008901985317683246) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 105015977639996) (lf 1581247) (lf 1581247)) (lf 62129722695729) (lf 3506545)) (node (node (lf 4362346513) (lf 123159932829786) (lf 4362346513) (lf 4362346513)) (node (lf 1513271053890756686) (lf 6936723450620822208532) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980599003) (lf 12886237248))) (node (node (node (lf 11074117765) (lf 9150422809263519252496) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 9150566962934502342742) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1062940778772693030) (lf 1826911) (lf 1826911)) (lf 3285391)) (node (node (lf 87970662170764) (lf 1117015860944044056) (lf 87970662170764) (lf 87970662170764)) (node (lf 1116998273120780456) (lf 860285396503117862) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1621361844068098148) (lf 846774591849726002) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3293509)) (node (node (lf 85837127663781805736280076) (lf 1008923975550238806) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231151776) (lf 122609103339594) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 2056435) (lf 3359103)) (node (node (lf 1400995) (lf 8264979110216524578862) (lf 1400995) (lf 1400995)) (node (lf 120410953375891) (lf 846758099175309332) (lf 120410953375891) (lf 120410953375891)) (lf 14020102025498287898684) (lf 963872585778118714))) (node (node (node (lf 11476770955) (lf 864776894657298456) (lf 11476770955) (lf 11476770955)) (node (lf 3825623061) (lf 1004406080392364044) (lf 3825623061) (lf 3825623061)) (node (lf 106390194929471083827036192) (lf 828755793683021866) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3490073)) (node (node (lf 15944596496403) (lf 7084333436405832597532) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001394393259) (lf 122606955855914) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224444023324234301610) (lf 101162049732664) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359063)) (node (node (lf 270359) (lf 131953073193006) (lf 270359) (lf 270359)) (node (lf 12175328519691862294538) (lf 6936642381429482881036) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8121147507) (lf 963859940119330832)) (node (node (lf 100617059377319) (lf 8265105211006091182126) (lf 100617059377319) (lf 100617059377319)) (node (lf 53332287348761) (lf 747687704002871332) (lf 53332287348761) (lf 53332287348761)) (lf 1056863) (lf 1080981569252753494))) (node (node (node (lf 9731940491) (lf 14630469656) (lf 9731940491) (lf 9731940491)) (node (lf 65424633159703) (lf 1004418175557320724) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925351) (lf 93465468338218) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 14429905047) (lf 8265123215508996046876) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311901) (lf 122607492530226) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584210991) (lf 111057654333508) (lf 7584210991) (lf 7584210991)) (lf 3162467)) (node (node (lf 1564827) (lf 138550948364346) (lf 1564827) (lf 1564827)) (node (lf 15839346828) (lf 846753702739410956) (lf 15839346828) (lf 15839346828)) (lf 66527500640313) (lf 1008895937198424092)) (node (node (lf 129205167055019) (lf 9150512902146787754038) (lf 129205167055019) (lf 129205167055019)) (node (lf 9224371956933029675210) (lf 801730898994544676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2023663) (lf 85771570872336)))) (node (node (node (node (lf 89070240874628) (lf 6862972500923845558288) (lf 89070240874628) (lf 89070240874628)) (node (lf 1071961176664260774) (lf 8855401038958056620110) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16980353243) (lf 1062939679261327396) (lf 16980353243) (lf 16980353243)) (lf 17249050817)) (node (node (lf 927837190414786698) (lf 1080969471201902616) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 66524279136281) (lf 90166329475108) (lf 66524279136281) (lf 66524279136281)) (node (lf 7449927719) (lf 1062952873400696880) (lf 7449927719) (lf 7449927719)) (lf 3350935)) (node (node (lf 12550627475) (lf 927841590071377974) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 6375997508) (lf 1581121) (lf 1581121)) (lf 111225898279995991730552880) (lf 3424633)) (node (node (lf 12953329821) (lf 131956428636256) (lf 12953329821) (lf 12953329821)) (node (lf 1728595) (lf 828743699055116308) (lf 1728595) (lf 1728595)) (lf 16846250203) (lf 15033720928))) (node (node (node (lf 1187973) (lf 9150449830861283524624) (lf 1187973) (lf 1187973)) (node (lf 63225878470707) (lf 9298239994716249522262) (lf 63225878470707) (lf 63225878470707)) (node (lf 778319) (lf 828753596807315494) (lf 778319) (lf 778319)) (lf 3244301)) (node (node (lf 5570453523) (lf 1116985077034582044) (lf 5570453523) (lf 5570453523)) (node (lf 32439015923739) (lf 909832139229970470) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315742795) (lf 1062947375842623538) (lf 7315742795) (lf 7315742795)) (lf 3359055)) (node (node (lf 103914386186381) (lf 1080987067146436704) (lf 103914386186381) (lf 103914386186381)) (node (lf 680003) (lf 14966128720) (lf 680003) (lf 680003)) (lf 16846315731) (lf 3473791)) (node (node (lf 92370051022980) (lf 8043645202929371578414) (lf 92370051022980) (lf 92370051022980)) (node (lf 1728661) (lf 81369766592532) (lf 1728661) (lf 1728661)) (lf 17249050861) (lf 1116994973108994106))) (node (node (node (lf 11476885643) (lf 113260972589080) (lf 11476885643) (lf 11476885643)) (node (lf 4094107685) (lf 1004423672578670604) (lf 4094107685) (lf 4094107685)) (node (lf 1153045214564941984) (lf 93464394334250) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522845)) (node (node (lf 10537312403) (lf 9150368772665060474908) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029082) (lf 12818350128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1639378441399517284) (lf 103359462277180) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3391835)) (node (node (lf 221199) (lf 105565330604086) (lf 221199) (lf 221199)) (node (lf 15772377291) (lf 738667309266403340) (lf 15772377291) (lf 15772377291)) (lf 16712130803) (lf 1116982327450206224)) (node (node (lf 1035923583082487970) (lf 8265123225404600696878) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1549304248486510616) (lf 765702101975515172) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 974959) (lf 1117024657037197347))) (node (node (node (lf 10537279629) (lf 16912449560) (lf 10537279629) (lf 10537279629)) (node (lf 93696104730989123407757334) (lf 122605479460884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925283) (lf 846774590507466800) (lf 1925283) (lf 1925283)) (lf 3506479)) (node (node (lf 48932092846101) (lf 11678318638) (lf 48932092846101) (lf 48932092846101)) (node (lf 139100906021021) (lf 122607492726834) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175194319) (lf 6980042820) (lf 16175194319) (lf 16175194319)) (lf 3178857)) (node (node (lf 1826967) (lf 123158187999296) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 76972793823244) (lf 1695823) (lf 1695823)) (lf 13872496543862660726840) (lf 95668787241006)) (node (node (lf 1053937981793255562) (lf 9150666024534118629430) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9224371956382669815962) (lf 828752498369429540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1958079) (lf 11275468816))))) (node (node (node (node (node (lf 90117) (lf 100065222246416) (lf 90117) (lf 90117)) (node (lf 26941189349391) (lf 8043708263219759530048) (lf 26941189349391) (lf 26941189349391)) (node (lf 68725987057693) (lf 846766896878944292) (lf 68725987057693) (lf 68725987057693)) (lf 8658067553)) (node (node (lf 3154255887) (lf 1008901980485435416) (lf 3154255887) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 105014366699556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258181) (lf 846777889042399280) (lf 7047258181) (lf 7047258181)) (lf 3375413)) (node (node (lf 10330573028833030774806) (lf 14362673238) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1135012671898730652) (lf 101161445752888) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911023) (lf 129749620555856) (lf 16040911023) (lf 16040911023)) (lf 3178861)) (node (node (lf 2214830105) (lf 131955220676686) (lf 2214830105) (lf 2214830105)) (node (lf 16040714443) (lf 738671705970737172) (lf 16040714443) (lf 16040714443)) (lf 140754200477880) (lf 117659019796566))) (node (node (node (lf 2483200005) (lf 9150368766067990708240) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446959) (lf 9150566958536455831630) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101304989) (lf 1062939679261524004) (lf 15101304989) (lf 15101304989)) (lf 17248952513)) (node (node (lf 44533509529617) (lf 1080977167783411736) (lf 44533509529617) (lf 44533509529617)) (node (lf 106115288719529) (lf 1004423674189283364) (lf 106115288719529) (lf 106115288719529)) (node (lf 16577781927) (lf 129749620391984) (lf 16577781927) (lf 16577781927)) (lf 3506497)) (node (node (lf 1286173) (lf 927847087629516864) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 12818645060) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 17181843694) (lf 3219847)) (node (node (lf 1008911880453062800) (lf 138555109113976) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12470512453668770955282) (lf 81370840170516) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 68727732019293) (lf 864791194952532022))) (node (node (node (lf 1006739467) (lf 9150548910053085855760) (lf 1006739467) (lf 1006739467)) (node (lf 837769598262853778) (lf 860277698176778252) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1843297) (lf 91266444984358) (lf 1843297) (lf 1843297)) (lf 3490065)) (node (node (lf 12013723795) (lf 113260167282716) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665770) (lf 122606687420454) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15906726091) (lf 846777889579302968) (lf 15906726091) (lf 15906726091)) (lf 3539279)) (node (node (lf 121508719730829) (lf 100067235512366) (lf 121508719730829) (lf 121508719730829)) (node (lf 1761487) (lf 129755190755416) (lf 1761487) (lf 1761487)) (lf 2072819) (lf 734172510832263184)) (node (node (lf 1368103) (lf 7896134300734210031662) (lf 1368103) (lf 1368103)) (node (lf 48934106587159) (lf 990873288862040084) (lf 48934106587159) (lf 48934106587159)) (lf 16980484285) (lf 981897979403911246))) (node (node (node (lf 15944059559947) (lf 138549740404760) (lf 15944059559947) (lf 15944059559947)) (node (lf 1387141674337452052) (lf 1004393986301149204) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 942187) (lf 828755795830571050) (lf 942187) (lf 942187)) (lf 3490079)) (node (node (lf 3691192343) (lf 9150449837458353291292) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 6980100144) (lf 35738222026781) (lf 35738222026781)) (node (lf 139104396091621) (lf 103361072988220) (lf 139104396091621) (lf 139104396091621)) (lf 3375457)) (node (node (lf 1319067) (lf 131953610063926) (lf 1319067) (lf 1319067)) (node (lf 1053962173398212746) (lf 747674508521160716) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16577880247) (lf 102265520603160)) (node (node (lf 12416524453) (lf 9150666020136072118318) (lf 12416524453) (lf 12416524453)) (node (lf 50033349713947) (lf 90164517273636) (lf 50033349713947) (lf 50033349713947)) (lf 2105583) (lf 783705503086870544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117657408552976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 8855419045659984740416) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101305051) (lf 90165859614756) (lf 15101305051) (lf 15101305051)) (lf 8658034753)) (node (node (lf 5301985295) (lf 864791188308672536) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 860288694903832612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778560549) (lf 990893079265738800) (lf 6778560549) (lf 6778560549)) (lf 3506487)) (node (node (lf 3959660571) (lf 16644374648) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 122607895380024) (lf 516155) (lf 516155)) (lf 62129856946281) (lf 3285391)) (node (node (lf 2214797329) (lf 131955757547606) (lf 2214797329) (lf 2214797329)) (node (lf 53331750412305) (lf 738671707312914452) (lf 53331750412305) (lf 53331750412305)) (lf 8255135803) (lf 11678277678))) (node (node (node (lf 1220741) (lf 9150404794865009737744) (lf 1220741) (lf 1220741)) (node (lf 1369155863667154990) (lf 9150666037728258162766) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 2072797) (lf 91264028901414) (lf 2072797) (lf 2072797)) (lf 3187075)) (node (node (lf 10035389090458612408334) (lf 1008926169741606936) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 105565532897448) (lf 1062972118612672548) (lf 105565532897448) (lf 105565532897448)) (node (lf 1621357445551800420) (lf 6980042800) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3195205)) (node (node (lf 51131384569869) (lf 1116998271979421760) (lf 51131384569869) (lf 51131384569869)) (node (lf 869299194305118368) (lf 129749620613188) (lf 869299194305118368) (lf 869299194305118368)) (lf 7986896947) (lf 3441021)) (node (node (lf 417827) (lf 8855256906177794457646) (lf 417827) (lf 417827)) (node (lf 16309248211) (lf 828743702276407316) (lf 16309248211) (lf 16309248211)) (lf 14020102025499227553852) (lf 1116992774085738550))) (node (node (node (lf 5033517067) (lf 9298239956233342550032) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 105012756086796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 106389051217826615441096736) (lf 1062940778772955174) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3375385)) (node (node (lf 14161436819) (lf 131951865233436) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648923) (lf 122606955561002) (lf 103916399648923) (lf 103916399648923)) (node (lf 16846250187) (lf 101162049634360) (lf 16846250187) (lf 16846250187)) (lf 3162451)) (node (node (lf 8117414155484147122316) (lf 117659421818926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663051) (lf 6051198665889813790732) (lf 1663051) (lf 1663051)) (lf 2072805) (lf 837759150552727568)) (node (node (lf 10847144912193109418018) (lf 9150512897748741242926) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14430134423) (lf 6936723459416915230756) (lf 14430134423) (lf 14430134423)) (lf 1056891) (lf 1135020366734786638))) (node (node (node (lf 1206980094170578948) (lf 12885426200) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 65424767508519) (lf 122605479165972) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925349) (lf 93464394498090) (lf 1925349) (lf 1925349)) (lf 3227941)) (node (node (lf 5838921751) (lf 8043744272225569259548) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 1004406082942500914) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135039063399416036) (lf 1062952873401057340) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490145)) (node (node (lf 1826977) (lf 123157785346106) (lf 1826977) (lf 1826977)) (node (lf 15906611341) (lf 76970377740300) (lf 15906611341) (lf 15906611341)) (lf 9150697582724241866934) (lf 131952334995480)) (node (node (lf 10994736874783047434250) (lf 8265006136212335362102) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510733439179) (lf 90166933192740) (lf 121510733439179) (lf 121510733439179)) (lf 2056431) (lf 1008885487810838544)))) (node (node (node (node (lf 1204363) (lf 136349106503696) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 9298239982621621616704) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810651) (lf 909817291662245924) (lf 1810651) (lf 1810651)) (lf 17249050873)) (node (node (lf 11745222795) (lf 1116992771199516696) (lf 11745222795) (lf 11745222795)) (node (lf 8120639543) (lf 105014366863396) (lf 8120639543) (lf 8120639543)) (node (lf 1892455) (lf 103359462211632) (lf 1892455) (lf 1892455)) (lf 3440955)) (node (node (lf 10537361547) (lf 1080959579355742254) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 122608163815484) (lf 1564859) (lf 1564859)) (lf 62129722499121) (lf 3539313)) (node (node (lf 6509830161) (lf 131956025983066) (lf 6509830161) (lf 6509830161)) (node (lf 1513262256791076880) (lf 747678906567671828) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16980598971) (lf 13825761358))) (node (node (node (lf 11074183301) (lf 7896071233846752313360) (lf 11074183301) (lf 11074183301)) (node (lf 3959873587) (lf 9298140915524447191126) (lf 3959873587) (lf 3959873587)) (node (lf 794719) (lf 6936777503711955402790) (lf 794719) (lf 794719)) (lf 3318163)) (node (node (lf 1204243) (lf 1117024657037197336) (lf 1204243) (lf 1204243)) (node (lf 136352328261800) (lf 860288695038050342) (lf 136352328261800) (lf 136352328261800)) (node (lf 1925227) (lf 8117414167024857743410) (lf 1925227) (lf 1925227)) (lf 3342661)) (node (node (lf 85837127663780156267462668) (lf 1080981569588297814) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231119008) (lf 6376063056) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1990867) (lf 3383707)) (node (node (lf 1466531) (lf 8855274920576303972398) (lf 1466531) (lf 1466531)) (node (lf 133605092909203) (lf 846758100785922068) (lf 133605092909203) (lf 133605092909203)) (lf 16980599021) (lf 981886984287633466))) (node (node (node (lf 13624254603) (lf 1376280) (lf 13624254603) (lf 13624254603)) (node (lf 4094058533) (lf 122604942295052) (lf 4094058533) (lf 4094058533)) (node (lf 140752589668572) (lf 846770192460939306) (lf 140752589668572) (lf 140752589668572)) (lf 3391773)) (node (node (lf 1946329107) (lf 7600842270470639566876) (lf 1946329107) (lf 1946329107)) (node (lf 138001260109995) (lf 105015306240048) (lf 138001260109995) (lf 138001260109995)) (node (lf 1941613) (lf 1062950674377605176) (lf 1941613) (lf 1941613)) (lf 3424599)) (node (node (lf 270351) (lf 136351119769646) (lf 270351) (lf 270351)) (node (lf 14698537163) (lf 666609715228344332) (lf 14698537163) (lf 14698537163)) (lf 8121147479) (lf 981874338628845584)) (node (node (lf 127005338443943) (lf 8855401021365870575662) (lf 127005338443943) (lf 127005338443943)) (node (lf 66526426882073) (lf 8707610890496253411364) (lf 66526426882073) (lf 66526426882073)) (lf 1007735) (lf 1008926174237950042))) (node (node (node (lf 10537246859) (lf 15033171992) (lf 10537246859) (lf 10537246859)) (node (lf 93694038668630720082395158) (lf 105013293285396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990887) (lf 1062942977796210730) (lf 1990887) (lf 1990887)) (lf 3326247)) (node (node (lf 117659959222418) (lf 9150566931048665137180) (lf 117659959222418) (lf 117659959222418)) (node (lf 8389107741) (lf 105015306551346) (lf 8389107741) (lf 8389107741)) (node (lf 7449731119) (lf 5906235460) (lf 7449731119) (lf 7449731119)) (lf 3195235)) (node (node (lf 1826971) (lf 113262583201856) (lf 1826971) (lf 1826971)) (node (lf 129757137682572) (lf 909804095509397516) (lf 129757137682572) (lf 129757137682572)) (lf 13872528070710259417176) (lf 1376291)) (node (node (lf 129204361715851) (lf 8265105215404137693238) (lf 129204361715851) (lf 129204361715851)) (node (lf 8191345281055680184474) (lf 6936804524210208047140) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2023647) (lf 6420169578360718196752)))) (node (node (node (node (lf 1089541) (lf 7895990169053459496976) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260750) (lf 9150548944137946316878) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832853149) (lf 90166933520420) (lf 14832853149) (lf 14832853149)) (lf 17249018097)) (node (node (lf 1187857) (lf 1116998268757737496) (lf 1187857) (lf 1187857)) (node (lf 4362543129) (lf 122606553006116) (lf 4362543129) (lf 4362543129)) (node (lf 7986798631) (lf 5369266224) (lf 7986798631) (lf 7986798631)) (lf 3375425)) (node (node (lf 14698111123) (lf 1008906383364194358) (lf 14698111123) (lf 14698111123)) (node (lf 35738222010417) (lf 14965932100) (lf 35738222010417) (lf 35738222010417)) (lf 140753663541484) (lf 3449251)) (node (node (lf 15100813469) (lf 136354475212896) (lf 15100813469) (lf 15100813469)) (node (lf 63228026216531) (lf 846758097833033748) (lf 63228026216531) (lf 63228026216531)) (lf 16846250171) (lf 16107462768))) (node (node (node (lf 1384581) (lf 9298023783451228373008) (lf 1384581) (lf 1384581)) (node (lf 102816619585683) (lf 9150666044325327929434) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843423) (lf 8707691956389057855526) (lf 1843423) (lf 1843423)) (lf 3293453)) (node (node (lf 10134659219) (lf 95667980976156) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 1004413778718703654) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315742763) (lf 97863514849330) (lf 7315742763) (lf 7315742763)) (lf 3408207)) (node (node (lf 88521223348365) (lf 1117015864165466208) (lf 88521223348365) (lf 88521223348365)) (node (lf 178127595151426) (lf 115461539430482) (lf 178127595151426) (lf 178127595151426)) (lf 16846315699) (lf 3506559)) (node (node (lf 125355601207458) (lf 8265006131814288850990) (lf 125355601207458) (lf 125355601207458)) (node (lf 1810581) (lf 81370840334356) (lf 1810581) (lf 1810581)) (lf 17249050813) (lf 927847087293972544))) (node (node (node (lf 13624369291) (lf 117659019165720) (lf 13624369291) (lf 13624369291)) (node (lf 4094107669) (lf 122604942589964) (lf 4094107669) (lf 4094107669)) (node (lf 140752589668512) (lf 6936777505910978658346) (lf 140752589668512) (lf 140752589668512)) (lf 3359007)) (node (node (lf 10537312389) (lf 9297942725255005323292) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150619963546) (lf 14965833776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1639378441600868452) (lf 103361072889916) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3490139)) (node (node (lf 778267) (lf 113261912113206) (lf 778267) (lf 778267)) (node (lf 14698504331) (lf 738667310071709708) (lf 14698504331) (lf 14698504331)) (lf 16712130791) (lf 1134996725959720976)) (node (node (lf 1035927981128999074) (lf 9150566940944269787182) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1549304248956297240) (lf 765702103586127908) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 974943) (lf 1117024659922944112))) (node (node (node (lf 10537246853) (lf 864786790262095896) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957927) (lf 1062972117538930708) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990819) (lf 97861098684464) (lf 1990819) (lf 1990819)) (lf 3178801)) (node (node (lf 10330428900450345598996) (lf 12215189558) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139101174472861) (lf 1062972119552196658) (lf 139101174472861) (lf 139101174472861)) (node (lf 16175194287) (lf 129749620555844) (lf 16175194287) (lf 16175194287)) (lf 3211625)) (node (node (lf 1564815) (lf 131954281152576) (lf 1564815) (lf 1564815)) (node (lf 61028331806795) (lf 1062926485121695756) (lf 61028331806795) (lf 61028331806795)) (lf 113643749955258445145505848) (lf 100066833752118)) (node (node (lf 1053944578863022218) (lf 8855301948771138011194) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1810525) (lf 8707691955289546227748) (lf 1810525) (lf 1810525)) (lf 9445859000902036996286) (lf 927833891879370768))))) (node (node (node (node (node (lf 286725) (lf 102264245534736) (lf 286725) (lf 286725)) (node (lf 26941189316623) (lf 9150512907644345892928) (lf 26941189316623) (lf 26941189316623)) (node (lf 1567320846489067610) (lf 8707709969688055742500) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 8658067521)) (node (node (lf 5301739535) (lf 1080959575597105176) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 122606552743972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258149) (lf 101159633616944) (lf 7047258149) (lf 7047258149)) (lf 3359031)) (node (node (lf 10330573028833030774804) (lf 14631108698) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 138551150198940) (lf 1004418177973239864) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040714415) (lf 129749620686928) (lf 16040714415) (lf 16040714415)) (lf 3195245)) (node (node (lf 2214830097) (lf 136353267253326) (lf 2214830097) (lf 2214830097)) (node (lf 13893197967) (lf 6567779561946705330196) (lf 13893197967) (lf 13893197967)) (lf 2056315) (lf 123156577935456))) (node (node (node (lf 4630683653) (lf 9297942718657935556624) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688721) (lf 9298140911126400680014) (lf 62125695688721) (lf 62125695688721)) (node (lf 16980386013) (lf 765703200681836582) (lf 16980386013) (lf 16980386013)) (lf 17248821441)) (node (node (lf 10035244966473436872716) (lf 1117005965339246616) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 136902151184567) (lf 105014367158308) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892519) (lf 5906235440) (lf 1892519) (lf 1892519)) (lf 3522881)) (node (node (lf 15944730714125) (lf 963875884648546368) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268288176160) (lf 6980100164) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 17181843692) (lf 3375485)) (node (node (lf 303139) (lf 6863008546213539004462) (lf 303139) (lf 303139)) (node (lf 14698602707) (lf 1062930883168043028) (lf 14698602707) (lf 14698602707)) (lf 70926889492573) (lf 927841589735833654))) (node (node (node (lf 1812045835) (lf 8855446040869469945872) (lf 1812045835) (lf 1812045835)) (node (lf 1089973376620322978) (lf 1004392886252634124) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332555800657) (lf 1062940778772856870) (lf 53332555800657) (lf 53332555800657)) (lf 3522833)) (node (node (lf 14161207443) (lf 117658213859356) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 1062972118746890278) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906726059) (lf 8117414170323392626744) (lf 15906726059) (lf 15906726059)) (lf 3211601)) (node (node (lf 8117288054694580748428) (lf 102266258800686) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1892559) (lf 122610311299164) (lf 1892559) (lf 1892559)) (lf 16980582629) (lf 92369916657680)) (node (node (lf 30239724199943) (lf 8043708253324154880046) (lf 30239724199943) (lf 30239724199943)) (node (lf 12617996333166656897046) (lf 8707854076080038838292) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 16980353213) (lf 1008919577168183374))) (node (node (node (lf 15944059559941) (lf 11677319192) (lf 15944059559941) (lf 15944059559941)) (node (lf 1499191) (lf 1004396185324437524) (lf 1499191) (lf 1499191)) (node (lf 942115) (lf 846770195413827626) (lf 942115) (lf 942115)) (lf 3522847)) (node (node (lf 5838675991) (lf 7896134290838605381660) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 129749620613168) (lf 68723839311931) (lf 68723839311931)) (node (lf 16175177957) (lf 1062952873400860732) (lf 16175177957) (lf 16175177957)) (lf 3408225)) (node (node (lf 1319063) (lf 136351656640566) (lf 1319063) (lf 1319063)) (node (lf 15906611403) (lf 747674509863337996) (lf 15906611403) (lf 15906611403)) (lf 16577781975) (lf 105564055535640)) (node (node (lf 101166412513444) (lf 9298239972726016966702) (lf 101166412513444) (lf 101166412513444)) (node (lf 67626072629275) (lf 90165322580004) (lf 67626072629275) (lf 67626072629275)) (lf 2105567) (lf 819734300642705424)))) (node (node (node (node (lf 1138821) (lf 119856431841296) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169870) (lf 8855446067257749012544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101305051) (lf 990882084149559332) (lf 15101305051) (lf 15101305051)) (lf 8657969249)) (node (node (lf 9731956875) (lf 927841584031383576) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 1004403882979688484) (lf 1515577) (lf 1515577)) (node (lf 1941733) (lf 101162049536048) (lf 1941733) (lf 1941733)) (lf 3522871)) (node (node (lf 6107144219) (lf 16912810108) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 105015977476156) (lf 516151) (lf 516151)) (lf 62129856913457) (lf 3457393)) (node (node (lf 4362346521) (lf 136353804124246) (lf 4362346521) (lf 4362346521)) (node (lf 62127843434513) (lf 738671709728833556) (lf 62127843434513) (lf 62127843434513)) (lf 16980599027) (lf 12215148598))) (node (node (node (lf 1351813) (lf 7084387473004291375120) (lf 1351813) (lf 1351813)) (node (lf 1369155862660497424) (lf 8265123247394833252438) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1810589) (lf 91264834207782) (lf 1810589) (lf 1810589)) (lf 3219847)) (node (node (lf 9731956877) (lf 1080983764853276696) (lf 9731956877) (lf 9731956877)) (node (lf 136352328261814) (lf 860280998456541222) (lf 136352328261814) (lf 136352328261814)) (node (lf 1621361843598311524) (lf 129749620555824) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3227973)) (node (node (lf 85835946946058649289785356) (lf 1008919577503727694) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231151800) (lf 129757338239044) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7718199347) (lf 3506557)) (node (node (lf 1351843) (lf 9297978763947629002798) (lf 1351843) (lf 1351843)) (node (lf 14698569875) (lf 8707691946493453205524) (lf 14698569875) (lf 14698569875)) (lf 14020102025499227422780) (lf 864793393975787578))) (node (node (node (lf 9597722763) (lf 10469212184) (lf 9597722763) (lf 9597722763)) (node (lf 4094107699) (lf 1004400582834143244) (lf 4094107699) (lf 4094107699)) (node (lf 106390194929471084095537184) (lf 1062940778773020710) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3408153)) (node (node (lf 7748434236364146507923) (lf 136349911810076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393267) (lf 105014769680426) (lf 138001394393267) (lf 138001394393267)) (node (lf 16846250155) (lf 1062950674377506872) (lf 16846250155) (lf 16846250155)) (lf 3227987)) (node (node (lf 8117414157133615890572) (lf 119858445107246) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 50033081278475) (lf 666609713886167052) (lf 50033081278475) (lf 50033081278475)) (lf 138555110080740) (lf 864780748316999696)) (node (node (lf 10847144907794593103878) (lf 9298086850338686091310) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1108007568553951382) (lf 747687702660694052) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1056887) (lf 981902377450422358))) (node (node (node (lf 1206980094371930116) (lf 13825064984) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 30239992635415) (lf 81370236452884) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990885) (lf 93465468239914) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 12282159251) (lf 8265105201110486532124) (lf 12282159251) (lf 12282159251)) (node (lf 4362575901) (lf 105015306387506) (lf 4362575901) (lf 4362575901)) (node (lf 1957999) (lf 111056043720772) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 1269911) (lf 131953878499386) (lf 1269911) (lf 1269911)) (node (lf 15839494346) (lf 76971719917580) (lf 15839494346) (lf 15839494346)) (lf 2039929) (lf 10940022812)) (node (node (lf 10994736881380117200906) (lf 8855301946572114755638) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003542139091) (lf 1062939679261065252) (lf 138003542139091) (lf 138003542139091)) (lf 2056415) (lf 1080943082922508304)))) (node (node (node (node (lf 1335435) (lf 138548129792016) (lf 1335435) (lf 1335435)) (node (lf 131403384971407) (lf 8043744299713359953998) (lf 131403384971407) (lf 131403384971407)) (node (lf 16980353243) (lf 90165859713060) (lf 16980353243) (lf 16980353243)) (lf 17249050865)) (node (node (lf 13892706443) (lf 927847081589604376) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558553) (lf 122606552907812) (lf 35737953558553) (lf 35737953558553)) (node (lf 7449944167) (lf 103359999082544) (lf 7449944167) (lf 7449944167)) (lf 3506491)) (node (node (lf 12550643867) (lf 1116988376374771758) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 111063492804676) (lf 1564855) (lf 1564855)) (lf 62129454063665) (lf 3252619)) (node (node (lf 6510092321) (lf 136354072559706) (lf 6510092321) (lf 6510092321)) (node (lf 1513271052884099088) (lf 6789167512429386874900) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16846315739) (lf 14362632278))) (node (node (node (lf 2617368583) (lf 8265006115321614434320) (lf 2617368583) (lf 2617368583)) (node (lf 3959840787) (lf 8855446079352376918102) (lf 3959840787) (lf 3959840787)) (node (lf 778331) (lf 801731998506172454) (lf 778331) (lf 778331)) (lf 3350935)) (node (node (lf 3422724115) (lf 11275567132) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 860290894061338662) (lf 1531963) (lf 1531963)) (node (lf 7449976939) (lf 97862441009202) (lf 7449976939) (lf 7449976939)) (lf 3162443)) (node (node (lf 85837127663781805736230924) (lf 1117010366607327318) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 122610311200848) (lf 565315) (lf 565315)) (lf 1990835) (lf 3408255)) (node (node (lf 1351717) (lf 7600923345159537033262) (lf 1351717) (lf 1351717)) (node (lf 1089990970954113170) (lf 8707709960891962720276) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16980598973) (lf 1008908582051905594))) (node (node (node (lf 11476787339) (lf 95668786282520) (lf 11476787339) (lf 11476787339)) (node (lf 4094058517) (lf 105012756414476) (lf 4094058517) (lf 4094058517)) (node (lf 123709958095008) (lf 93463052156970) (lf 123709958095008) (lf 123709958095008)) (lf 3440925)) (node (node (lf 1946361877) (lf 7895990175650529263644) (lf 1946361877) (lf 1946361877)) (node (lf 7010609527555859234970) (lf 105015708942384) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1639371844329750628) (lf 101162049798200) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3211609)) (node (node (lf 778273) (lf 138550143057966) (lf 778273) (lf 778273)) (node (lf 15772278987) (lf 738667307924226060) (lf 15772278987) (lf 15772278987)) (lf 8121147447) (lf 1008895936393117712)) (node (node (lf 127005875314855) (lf 9150548926545760272430) (lf 127005875314855) (lf 127005875314855)) (node (lf 66526963769369) (lf 6936741473815424745508) (lf 66526963769369) (lf 66526963769369)) (lf 1007727) (lf 1080987066810892384))) (node (node (node (lf 86321394720901) (lf 16107044888) (lf 86321394720901) (lf 86321394720901)) (node (lf 93696104730989123407855654) (lf 1004423673115541524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892515) (lf 1062942977796407338) (lf 1892515) (lf 1892515)) (lf 3162411)) (node (node (lf 48929945346069) (lf 9150593952646429409308) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115557187741) (lf 122607492595762) (lf 106115557187741) (lf 106115557187741)) (node (lf 16175194347) (lf 6979977284) (lf 16175194347) (lf 16175194347)) (lf 3309923)) (node (node (lf 1237135) (lf 117660629778496) (lf 1237135) (lf 1237135)) (node (lf 129757137682572) (lf 76971183210508) (lf 129757137682572) (lf 129757137682572)) (lf 13872528070710259417144) (lf 1376419)) (node (node (lf 837765199679471754) (lf 9150548930943806783542) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9224371956933029675162) (lf 828752496758816804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023615) (lf 7084252365015470014480)))) (node (node (node (node (lf 1409392645) (lf 8043564121643404345360) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 9298122896727891165262) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103053766813) (lf 1062939679261392932) (lf 139103053766813) (lf 139103053766813)) (lf 17249018081)) (node (node (lf 26939175854093) (lf 963883575726948376) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120705081) (lf 1004418176631062564) (lf 8120705081) (lf 8120705081)) (node (lf 1958119) (lf 5906137136) (lf 1958119) (lf 1958119)) (lf 3408193)) (node (node (lf 12550627467) (lf 1080963977402253366) (lf 12550627467) (lf 12550627467)) (node (lf 70922862534705) (lf 14965997636) (lf 70922862534705) (lf 70922862534705)) (lf 140753663541484) (lf 3506553)) (node (node (lf 12953329809) (lf 138553498501216) (lf 12953329809) (lf 12953329809)) (node (lf 12470512453668972421186) (lf 81368424251412) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16846119099) (lf 16644333688))) (node (node (node (lf 1384593) (lf 8043708236831480463376) (lf 1384593) (lf 1384593)) (node (lf 133603213631667) (lf 9150666047623862812768) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827035) (lf 909818389160558630) (lf 1827035) (lf 1827035)) (lf 3326221)) (node (node (lf 10403094675) (lf 100066027552796) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949019) (lf 122606687223846) (lf 67623924949019) (lf 67623924949019)) (node (lf 7181262891) (lf 1062947375842721842) (lf 7181262891) (lf 7181262891)) (lf 3440975)) (node (node (lf 103914654638221) (lf 1135030262674980960) (lf 103914654638221) (lf 103914654638221)) (node (lf 178125514752004) (lf 122609640210514) (lf 178125514752004) (lf 178125514752004)) (lf 16309182643) (lf 3539327)) (node (node (lf 1026913085091496068) (lf 8855301942174068244526) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14765670548) (lf 1062930883168206868) (lf 14765670548) (lf 14765670548)) (lf 141304224653533) (lf 1008911880586788928))) (node (node (node (lf 13624500363) (lf 123156577386520) (lf 13624500363) (lf 13624500363)) (node (lf 3825508373) (lf 860277698713649172) (lf 3825508373) (lf 3825508373)) (node (lf 843877) (lf 801734196724121642) (lf 843877) (lf 843877)) (lf 3408159)) (node (node (lf 85771907383428) (lf 9150404801462079504412) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 12818513968) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139104396091627) (lf 1062952873400762428) (lf 139104396091627) (lf 139104396091627)) (lf 3244381)) (node (node (lf 188431) (lf 117659958689846) (lf 188431) (lf 188431)) (node (lf 15772246155) (lf 738667310608580620) (lf 15772246155) (lf 15772246155)) (lf 16712130775) (lf 11275624472)) (node (node (lf 1035927981531652258) (lf 8855446057362144362542) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1794139) (lf 8707628904894762926116) (lf 1794139) (lf 1794139)) (lf 115457138689183988937637950) (lf 1117024657037197379))) (node (node (node (lf 702640716170477700) (lf 927837185984806936) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107859607) (lf 860278799299035172) (lf 101717107859607) (lf 101717107859607)) (node (lf 1089999768121016482) (lf 97861903990832) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3211569)) (node (node (lf 10330573015638421454868) (lf 12483625018) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105565801365660) (lf 1004406083345154104) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040943823) (lf 120953259130948) (lf 16040943823) (lf 16040943823)) (lf 3228009)) (node (node (lf 1826959) (lf 136352327729216) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929465358) (lf 76971720179724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13872528070709319761976) (lf 102265857007674)) (node (node (lf 8633913991695749628042) (lf 9150449853951027707962) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 68725987057755) (lf 846766894463025188) (lf 68725987057755) (lf 68725987057755)) (lf 2105473) (lf 1008898685172187152))))) (node (node (node (node (node (lf 90119) (lf 105562780467216) (lf 90119) (lf 90119)) (node (lf 61026184060967) (lf 8043744292016778559552) (lf 61026184060967) (lf 61026184060967)) (node (lf 1567305453124927516) (lf 909817289648930852) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 8658034801)) (node (node (lf 5301723147) (lf 1116988373152940056) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651925142) (lf 860285396368900132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315693637) (lf 101160438923312) (lf 7315693637) (lf 7315693637)) (lf 3408183)) (node (node (lf 1269787) (lf 15033761888) (lf 1269787) (lf 1269787)) (node (lf 138551351550108) (lf 105015709204536) (lf 138551351550108) (lf 138551351550108)) (node (lf 8855513644349823500462) (lf 129749620686936) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244397)) (node (node (lf 4362346525) (lf 138552290541646) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998050958) (lf 6789140490831622602772) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8389615707) (lf 131952670957680))) (node (node (node (lf 4630814725) (lf 7084369458605781860368) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446929) (lf 8855446074954330406990) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101304989) (lf 828753594659766310) (lf 15101304989) (lf 15101304989)) (lf 9482761497348356702400)) (node (node (lf 10035389081661512728588) (lf 981902372551442456) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 136901614297257) (lf 122606553202724) (lf 136901614297257) (lf 136901614297257)) (node (lf 66528037642343) (lf 6979977264) (lf 66528037642343) (lf 66528037642343)) (lf 3547567)) (node (node (lf 33537050976269) (lf 1008911880922333248) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268019740704) (lf 14966128708) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1990771) (lf 3391869)) (node (node (lf 319523) (lf 7084369475098456277038) (lf 319523) (lf 319523)) (node (lf 16309215443) (lf 828743699860488212) (lf 16309215443) (lf 16309215443)) (lf 68726792364093) (lf 1008906383028650038))) (node (node (node (lf 2885787659) (lf 9150593946049359642640) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 860278797688422412) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 70925010280529) (lf 91265371340838) (lf 70925010280529) (lf 70925010280529)) (lf 3277077)) (node (node (lf 12013756563) (lf 119857237147676) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 93463052279850) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040943819) (lf 101160439021624) (lf 16040943819) (lf 16040943819)) (lf 3244369)) (node (node (lf 8117414157133615939732) (lf 105564793733166) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1892567) (lf 129749620686943) (lf 1892567) (lf 1892567)) (lf 2072825) (lf 10939924496)) (node (node (lf 56628003266567) (lf 8265069182209072152622) (lf 56628003266567) (lf 56628003266567)) (node (lf 103367511432038939215151126) (lf 1062930883168501780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104127525053) (lf 1080977171206242382))) (node (node (node (lf 1206973497100812292) (lf 12214255640) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 31339772796967) (lf 122605479002132) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 909820588183814186) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789)) (node (node (lf 3691175955) (lf 8043708243428550230044) (lf 3691175955) (lf 3691175955)) (node (lf 4094124061) (lf 129757338239024) (lf 4094124061) (lf 4094124061)) (node (lf 16980517101) (lf 1062952873400926268) (lf 16980517101) (lf 16980517101)) (lf 3440993)) (node (node (lf 1319055) (lf 138550679928886) (lf 1319055) (lf 1319055)) (node (lf 14832722061) (lf 765688907030675468) (lf 14832722061) (lf 14832722061)) (lf 16577781943) (lf 113260637044760)) (node (node (lf 1400875) (lf 9298276001523035996206) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357961242) (lf 90165859450916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105535) (lf 864770297587499024)))) (node (node (node (node (lf 1204357) (lf 123154966773776) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122137102) (lf 9150593972437638709312) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 139103322218715) (lf 90166933356580) (lf 139103322218715) (lf 139103322218715)) (lf 8657969217)) (node (node (lf 11745239183) (lf 1008906378532012056) (lf 11745239183) (lf 11745239183)) (node (lf 4362543159) (lf 860290893927120932) (lf 4362543159) (lf 4362543159)) (node (lf 15906676901) (lf 1062950674377408560) (lf 15906676901) (lf 15906676901)) (lf 3359035)) (node (node (lf 6107389979) (lf 963865989043896366) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 122608163520572) (lf 516143) (lf 516143)) (lf 62129722695761) (lf 3482023)) (node (node (lf 6509830169) (lf 138552827412566) (lf 6509830169) (lf 6509830169)) (node (lf 62128917192721) (lf 6789149498030877360148) (lf 62128917192721) (lf 62128917192721)) (lf 16980599019) (lf 12483584058))) (node (node (node (lf 10000375941) (lf 8855274904083629555728) (lf 10000375941) (lf 10000375941)) (node (lf 1369155863667154960) (lf 8855419057754612645974) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 16980353181) (lf 91265371078694) (lf 16980353181) (lf 16980353181)) (lf 3260675)) (node (node (lf 10805715085) (lf 1080987063388209176) (lf 10805715085) (lf 10805715085)) (node (lf 136351858475176) (lf 122606686961702) (lf 136351858475176) (lf 136351858475176)) (node (lf 1621361844068098150) (lf 129749620686896) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3260741)) (node (node (lf 85837127663781805736280084) (lf 1080977171541786702) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9445602264933595545760) (lf 111063492919370) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2023667) (lf 3539325)) (node (node (lf 1368227) (lf 7084387489496965791790) (lf 1368227) (lf 1368227)) (node (lf 133605361377491) (lf 846758098370002964) (lf 133605361377491) (lf 133605361377491)) (lf 114852675792889672121417788) (lf 927843788759089210))) (node (node (node (lf 10403029131) (lf 783712100156669976) (lf 10403029131) (lf 10403029131)) (node (lf 3825623077) (lf 1004403881369075724) (lf 3825623077) (lf 3825623077)) (node (lf 106390194929471084095471648) (lf 1062940778773151782) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3424537)) (node (node (lf 1220629) (lf 138548935098396) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 1004423674591936554) (lf 103916399583387) (lf 103916399583387)) (node (lf 15772246187) (lf 101160975990840) (lf 15772246187) (lf 15772246187)) (lf 3277139)) (node (node (lf 270363) (lf 123156980039726) (lf 270363) (lf 270363)) (node (lf 12175328513094792527882) (lf 6789068428839538032652) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2023543) (lf 927831143100301328)) (node (node (lf 10847144912192639614982) (lf 8043744282121173909550) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 66526963769431) (lf 747687703466000420) (lf 66526963769431) (lf 66526963769431)) (lf 1056879) (lf 1008923975214694486))) (node (node (node (lf 86321394720907) (lf 14362001432) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424633258023) (lf 122605479264276) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876131) (lf 1062942977796112426) (lf 1876131) (lf 1876131)) (lf 3326245)) (node (node (lf 14429642899) (lf 9150548916650155622428) (lf 14429642899) (lf 14429642899)) (node (lf 8389140541) (lf 122607492431922) (lf 8389140541) (lf 8389140541)) (node (lf 7584211023) (lf 111056580591684) (lf 7584211023) (lf 7584211023)) (lf 3539297)) (node (node (lf 1269903) (lf 136351925076026) (lf 1269903) (lf 1269903)) (node (lf 14765605004) (lf 801717704049704972) (lf 14765605004) (lf 14765605004)) (lf 66528440295513) (lf 927831143905607708)) (node (node (lf 102816082649227) (lf 9150449851752004452406) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003542139083) (lf 6789203550022498926628) (lf 138003542139083) (lf 138003542139083)) (lf 2056383) (lf 1116971880478343184)))) (node (node (node (node (lf 1335443) (lf 6715398548333900709904) (lf 1335443) (lf 1335443)) (node (lf 855780147877691534) (lf 8265105228598277226574) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832853149) (lf 90166933454884) (lf 14832853149) (lf 14832853149)) (lf 17249050849)) (node (node (lf 13892968591) (lf 1008911876090232856) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 1004413778584485924) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047274535) (lf 103361072824368) (lf 7047274535) (lf 7047274535)) (lf 3522875)) (node (node (lf 14698127515) (lf 864791195288076342) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 122609103093828) (lf 1564847) (lf 1564847)) (lf 111225898279995991998988336) (lf 3375481)) (node (node (lf 10805813393) (lf 138553095848026) (lf 10805813393) (lf 10805813393)) (node (lf 1513271053890756624) (lf 6936741465019331723284) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 16846315707) (lf 14631067738))) (node (node (node (lf 2617434119) (lf 8855301925681393827856) (lf 2617434119) (lf 2617434119)) (node (lf 7718002739) (lf 9150666042126304673878) (lf 7718002739) (lf 7718002739)) (node (lf 778327) (lf 828753595465138214) (lf 778327) (lf 778327)) (lf 3178765)) (node (node (lf 5570207763) (lf 1080956280015552540) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 122606687125542) (lf 33539064487979) (lf 33539064487979)) (node (lf 8255283307) (lf 97863514751026) (lf 8255283307) (lf 8255283307)) (lf 3244363)) (node (node (lf 86322065875085) (lf 1135024765116842070) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 6980100176) (lf 614467) (lf 614467)) (lf 16577880243) (lf 3441023)) (node (node (lf 1315106069256880132) (lf 7896071250339426730030) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1810643) (lf 81369229721620) (lf 1810643) (lf 1810643)) (lf 139105067180253) (lf 1080966176089964602))) (node (node (node (lf 13624270987) (lf 105564391079960) (lf 13624270987) (lf 13624270987)) (node (lf 3422855189) (lf 122604942458892) (lf 3422855189) (lf 3422855189)) (node (lf 1153045214564941984) (lf 93463857463338) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490077)) (node (node (lf 10182728842672787832836) (lf 8855220867485170778140) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150620029098) (lf 103360468844592) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1639378441600868458) (lf 1062950674377801784) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3277145)) (node (node (lf 221207) (lf 102266795671606) (lf 221207) (lf 221207)) (node (lf 13893197963) (lf 6936714439023520940044) (lf 13893197963) (lf 13893197963)) (lf 7986667575) (lf 1080953530431176720)) (node (node (lf 819750800968704162) (lf 9298122879135705120814) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1549291054346977304) (lf 765702101170208804) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 1007711) (lf 1117015863829921888))) (node (node (node (lf 9731940485) (lf 16643981336) (lf 9731940485) (lf 9731940485)) (node (lf 93696104730989123407855638) (lf 105013293416468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990891) (lf 828760191729549360) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 48930482233365) (lf 9150666010240467468316) (lf 48930482233365) (lf 48930482233365)) (node (lf 139101174472891) (lf 105015306682418) (lf 139101174472891) (lf 139101174472891)) (node (lf 16175194343) (lf 129749620490308) (lf 16175194343) (lf 16175194343)) (lf 3342691)) (node (node (lf 1564823) (lf 119859653066816) (lf 1564823) (lf 1564823)) (node (lf 15839494284) (lf 76971720081420) (lf 15839494284) (lf 15839494284)) (lf 13872528070710259286072) (lf 1376323)) (node (node (lf 1053944579064422562) (lf 9150593966940080570422) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9224371956933029609626) (lf 828752497295687716) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1958111) (lf 9150287701274697891856)))) (node (node (node (node (lf 2483134469) (lf 8264925050528321617936) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 8265123242996786741326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843421) (lf 990882084955062308) (lf 1843421) (lf 1843421)) (lf 17249018049)) (node (node (lf 44533509398543) (lf 981897974504865816) (lf 44533509398543) (lf 44533509398543)) (node (lf 8120639513) (lf 105014367027236) (lf 8120639513) (lf 8120639513)) (node (lf 16040911015) (lf 120952453627952) (lf 16040911015) (lf 16040911015)) (lf 3440961)) (node (node (lf 14698111115) (lf 1116992774421282870) (lf 14698111115) (lf 14698111115)) (node (lf 96716463925156082222497824) (lf 122610311200836) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 16175186156) (lf 3539321)) (node (node (lf 15100813457) (lf 136355548954736) (lf 15100813457) (lf 15100813457)) (node (lf 12470404365078690807826) (lf 81369229557780) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 9298289549712696230074) (lf 16912769148))) (node (node (node (lf 11275468932) (lf 9150512881256066826256) (lf 11275468932) (lf 11275468932)) (node (lf 133602945163411) (lf 14966128703) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827031) (lf 91264834371622) (lf 1827031) (lf 1827031)) (lf 3375377)) (node (node (lf 12013707411) (lf 102265050841116) (lf 12013707411) (lf 12013707411)) (node (lf 67623924883483) (lf 1004423674323501094) (lf 67623924883483) (lf 67623924883483)) (node (lf 16040960235) (lf 990889781536456754) (lf 16040960235) (lf 16040960235)) (lf 3457359)) (node (node (lf 103914386137229) (lf 1117024660258488432) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459221259480481796) (lf 120959097602136) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16980582643) (lf 123156241842243)) (node (node (lf 1026913085091496068) (lf 9150449847353957941294) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1761367) (lf 81370840432660) (lf 1761367) (lf 1761367)) (lf 141304224653501) (lf 1080969474624847936))) (node (node (node (lf 7453250302387237781643) (lf 131952670539800) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4093943829) (lf 1004392886789505044) (lf 4093943829) (lf 4093943829)) (node (lf 876645) (lf 801734197529428010) (lf 876645) (lf 876645)) (lf 3440927)) (node (node (lf 1237015) (lf 9150422815860589019164) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 122610311200816) (lf 1548349) (lf 1548349)) (node (lf 16175177963) (lf 909830485801779260) (lf 16175177963) (lf 16175177963)) (lf 3277149)) (node (node (lf 778263) (lf 119858981978166) (lf 778263) (lf 778263)) (node (lf 129207314800843) (lf 738667311682322444) (lf 129207314800843) (lf 129207314800843)) (lf 16712130743) (lf 1335320)) (node (node (lf 11342766245) (lf 9150593962542034059310) (lf 11342766245) (lf 11342766245)) (node (lf 51133398278219) (lf 828752495148138532) (lf 51133398278219) (lf 51133398278219)) (lf 2105595) (lf 702640708586242064))) (node (node (node (lf 1171471) (lf 963865983540641816) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 1004393987374891044) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876069) (lf 990889780730806320) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 84628054252200188107210772) (lf 12886278208) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138551351550138) (lf 122607895085112) (lf 138551351550138) (lf 138551351550138)) (node (lf 16040943791) (lf 129749620686916) (lf 16040943791) (lf 16040943791)) (lf 3309929)) (node (node (lf 8191210140627507527822) (lf 138551351017536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12322920488879407095822) (lf 1062926485121794060) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 16712130745) (lf 105564391891008)) (node (node (lf 1433647) (lf 9150666026733141884986) (lf 1433647) (lf 1433647)) (node (lf 53332555816989) (lf 846766895268331556) (lf 53332555816989) (lf 53332555816989)) (lf 8658067577) (lf 1080956279210246160))))))
set_option maxRecDepth 524288 in
private def p24582 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cd639e85dc8e631cd42ee46f58e761772379c7370bb91bc639885dc88cf1bcc23346658de2119a331c6f508cd058633181608cc319840b0465f8cca058232dc65f02c118be32d8160801718bc00546298c52002a6fcc1891bef10cc22786e50e521c9c6fac5890b590b0618582c0858b0c2c16242c786160b1a1f3c43507cd0f1e21b83c6878b10dc1e243c9886e0f221c0c43907010dfe21c837e86a30cdc1a843a386720e8a226c433089911262198448889710cc2254de1832a37826ecc3131bb134d621e8d3488b710ec22d433383420cca6e5c1b11b951bde18986f69b1b12946c64031835a00c26cec1931b3935c63088d709b4b06746d24df38a7a36426b3c19b1acd35b61858d6c9aef10f46bb4d39862e34e210cc3170431087e18b821e837306b40dc41bb835a06ea0fac1b103e907e60d881f883ef06c40fb43f1887a0fc244dc1b311350a1618a828485130c54144428b862a0a2a16ec31305b90b5e18982d685ab0c4c16a41dd835e07720fdc1b103f5090e0d98242848f06cc12341d7835e075a1e6c43f07990a0e18a8282850f0c5414349178626245a125c1b3049509160d98244849306cc12441fd836207f2196c31106590cbe188832e86570c4419543f9887a0fe21fac43d07e90fce21e83f287ef10f41fb445588761152229c43b08a5116621d84589b8306c46e041bf892206fa6d1c1991b45350e21f8d42829b06cc0a64d45862a35126f8c4fb0a4537be07f864f8dce086e38d864e83b7075c0ed849f043537b601283409bd711cc2a646898e361a226f4c1990661379e6f181d889bb1374271847c9bcb12941a44de3812600626f0c4330c22113222bc42108ad377e18b808f1a7137760c486ef025e196635386589b9b06546e64ddb8ff2089c4844dd98b260b5a228c43308a1375e27b84f508f9375608880189ba71b9c38cc71b0e313746015803e8c6b185431a8dcf9b8e11f26e6c4330c2211346b983249b97133c23e42d986260b626e4c1db1b8f128c24f85fa9ad308944df46f78b260b6231ac6151ad114ae041820e8937126c295826f08ce073c31a86f685b70c4c16d4dc58626164c16d4dc3822a05226e0c4cf00ba07ea6dfc5ff0b59087618b821c9b7b0c440cc832a838306b424881c09b77120c2564db98a0613fc23e41ed8352011c0f6445b8c42116a199c625066536de01980dc9b6b17a42ef8582867f008419f4db1835a36c2315c48709760cd40d48047004218aa358c6e10d6136ce248854c806300c40dc4db1806207026d7c48d0b861532324c6990c9136b62528d809b5718642e446418dd21c3c32080aa9b5318940d083309b4f13c41878225010608326d2c08f0161368e17d8da18c320cc26cfc60506453676219860d071e113a6cdc335067f121c19f4d999a52199a2c6c58d0c2617ea6cbc441087e0d226c9c6251b25365602581ea837f06b401981be9b2710ec0d0845a9b23032c1da4277861a09da6b8c3091ae1363e04b83489b1b09ec6c0423f803227bc11f82869b1700c40de4d89887e345c6c3c019022205fa33bc7330ced361637286538e52194a2c7c3d51a6d16362c7858d08f9360e2638506837b06b40de41d9835e07626c0c1af03b535fe188861f054a0cca6bec311066535ee2c8841d0b9135e608683e89a5f110404b8d2e870f0e1c1a44d778b2a0eac1fa4d75886606546b8844f1ae71a8c375c6ed0dd535c60ca83269adf00bc69880189adb162c08782c49ad70c4c2cd8d6989ea17ea6b3c43b0846115a6b2c43d062616742fd414d8a7a032c123414b8296058c0a64d63805e358609f80dc9abf164c2fd4d5d8e0e19aa6adc12301b9356636887330c9518ce19d86b10c66355e33681b686770cd419d4d558a2213526a9c50f1aa312e426a4341866a0d026a7c4bb09a9353628884aa826f01f409b813b02fd352e19f84d91a931ab4383c7150e0d351e09e80af00f919d623f849117ee332419a80271a8e12445fb8cc9004e11fc0db462b83da19d431586a90681351e33686330d620d026a2c56901e20a1a6a1c56901e20f32323c70b0c8d19760b086d90e5219726a0c57b1a7f1944376871c9a7b13e42904d3b82ce059410e85f1051134e627d821c9a6f0c34071855504f215ec34287330e2d34d62c883f489b7014403e44d78876116a22fc4db08be135a292cd3101b9147e28f85e30a4934ce25c84d89a6302f405d817e9a57125c00284ad0ce334ac3384d2f8a0a0e1a696c317043534560d98d148ce711041c346358c6a19ca35ac7210d6900160028001092e0732695c7210df134a639086749a4f001400184bb03d51b3e25d84b918cd18c631886ce8df712b4316c62d0df5085e18b82169a4b181c2bb4d238e4219c2690c1ad0381347e24b84ac9a3b1ba468dc70f0c8134660cb80750289345e077801893df03b400c433186220cc248fc083044202aa48bc2f503320cc2192c3090649226e05f82469127224c14e828f123d224e4958293122d222e449889b053e0a4c445489b912627bc148889a91270a74147829b1125335e28a851319ad345605f8535048d344e0b2816d029134460b3816f029106de0d281b69a1f06bc239823d03b934362f385df022a0b6240cc223044e206264ccc990a26143c64b4c99993214546754d0b8446089c411433d866a0cf2684c1950645) (q (ReplayFast.packedGroup 6 0x1f646e489528fb308944a943d98806367437186b9071e1f644ca859d07b11f662018d9d0dca0624329810d1d8204ba1ecc1211c5a104c71f898481a700bc26d4065805e01f2005c603001620e450889fd11c60e3c031c4031bf1002e301800b11ee1fdc46f838f0b12018c1fd83fd11e6019446c822501a63adc46e80e98466090c63e40d389e2089404188df00c60ff447983fb0b120c2c0c9838f0c0610cc6be8c870bc2177c06986770de214ac0e180e904d62372074cec5020e35dc1fa8d3b0509034e112838f0c7e3aca032c38f11be38b4474808509de019475b88dd0466034c0838d77048a31f46588daf197a144465d40659c5a23a4277808511be0c2c1c784331afa177c03288dd0466034c08383f507ee0e941a588ef06fa155c73340d3858a1a54360837e80cb35f42f185e11d7222e2031c38f1bed002e301840300162124418810b1bf20e2441f81890fde035409786530dca11341e883431085002e20181890c0610cc76187dd0fb227fc185810b0b1237e41c58a2b1476278c0418ec71d9227e411982c50d2a1bac32b8161089a034c09880e901c603ac031806507b21b5c0054ec9854624fa763c9ff0b12042c20181890c0610cc6be85e11d8e1c942d64ec78d1e3b14162823313f13b16185868f0c5e0b1406f8231050d28ee0858d2f1c020d2c1a981e714760b1c38d86990d293b0e2018603071e37e44b744678c5a119a760c0d510ed3afe26985b09d7b1b9475dc70b0b593ae60e8821d02ea0a2275bc2a31171090e1228243018e35da75ac3a51a853ace0418193015537de0c986031bed380604b8e009d6318f43594e0d9c1a0d02084c6b30681034e06981089d5f12b4756c62d0d553aae01580189c6b164471a4ea986a6115422981630bbe0fda753c35306dd3a96273851a9d47189426b4e15832a3852397c1f903ea133c3974ea1805a3a7e2478d209d3b27bc1574e9b8db21b9274cc6570d453a5e04280a89c9f393c1a04e958da21b8c2284e9384760062089c111022600626d0c19d1b41052608b81488cc3346c3304dc5822a3712327c4510c9e041271fce3f07ed3a462f085e90b913a3e31e87089d1b139c2e44e8b8ac217ea744c4f306f914de29b85fa9d0f188c198420d89e60832742c1991b8500ce01981c09d0700cc6904e81895a39fe31686689cfb1a8c73dc6eb08a139e61d283f50bd20f3273bc591081e172273ac2f10c0a0c92739c4030c06113a738c5eb05b539be26281f69cdb18846b34e6b8c46148a734c70b0d3934f630a8d3c9ccf1b0437a44298c2e10a2732c4270336398e31284589cc3109c72fc19b08a9397608b8e349cb7114432781029cb3177c2f183f707ea37041d68de31a59395e03d80db028939561a5837c9c0f185c7034e53842e087427f81fa9c6f164471b4e5189ce147a718c4250c2e38c2727c66f0d65347668e84509c9b10ac1b94e4b864638140814e4993de0a22723c08b06fd391630b842508a50426084812e9c8703ac1e44e41871e089c70a4e3f869638462778e109c7b0c9471080a88483165c08c824105b91c4e38985168e5f04841fb46598cb21cba71dc34508f938e605883690ce510a60cd842908b138de1d283f09c6b0d4c1fb4e339aba1362718c1a108b1386e70d837c9c5f01e40cb8e229c5b0d4c6974e2b812238a603c80b09c4f067c26b4e258c1e0c92711c0910161388632186a29c3f023c6964e1d8c220c9270dc34b06e938666c281309a7b139c69e4e17821a04c270ac611064a384e6b9844e9c2302141be4e0f8e1a1462389c6a50e25383631486a89c17067c22c4e098ca61932703c19f08ad381632886a28e231bac3884e0389f634b2700c5051a5937fe31886ae9bfb161c1f34dfb8e161b926f3c6411b390cce18883328cc71ac43314dc9810602aa6cfc62f0dc536560cc8d7c9af3036400c4d7582c21bd26a5c0850155351e01681b89a77032c1244d378c063426201844c923f13ec10c473d819614f4124473b8e1616c231ac1af0c6904de0178136847f0c5411f4739866a352a0edc1af03b5126e0d3849a8e6f06bc6e44733835e379a394c2991a6d1c9e1848d748b1f0a642c744578876115a295c30f0a551c8e1848d9e8e4312f46ca471b886a35e238ac1691a751c3e0148d468ddb12140db432786120c9a106c30f041907ae0d481ea8dc3064448f444f8866113a13cc30d04f1073e0d381ce8397069c0e541cd834e0732107c30f041d0d3e19b834e84eb0c3413a4273861a09ca161c30b05851b6e1848d0886470c24191432186120c8218fc309063d1a9e012833c87430ce41d0439d86720e721cfc339073d0fa621a83e886fb10e41be465f8d4e197a352c6a70d491a5e35386968d1b1a9c34646458d4e19120b0c6ed02c1195e37686568d831bb436046998dda1b6a321c6ed0c85194637686508d031a64340466f8d3219ba31ec6990c791b2637086c88c771b8431d470d8e1e1c3235fc70f0d7d1b4e38d86d28e171ca439346d98e521b62348c7290d211bc639986f08c5f1ccc31746d18e661b4235cc7330d711a3e399868e8d0b1ccc34246df8e161b7a36bc70b0dad1b7638a86dc8d8f1c5436346b78e2a1ada33fc7150cfd18e638a86388dab1c8c36a46c58e461b1233ec7230cf9199639086648c531c8431446cb8e421b2a2eec7390bb9) (ReplayFast.packedGroup 6 0x29126c8ca41087e10f412f8255148a293429a8db30b8236441de4f4f891e06ea7a6c48f1e97078c0dd4f49836e2912524cde514913a0e2478e829a3f120c21f84411bca347c5244f4789063bb2794c4b9090e3ca27a2c1af035a07927a1cdd30aed3d0630d85829abf18546af4f3f9d5a12aa79ec4831e453cee05080668487155412146918d220b12781c04909723c0a79cce7f036d3cde16482489e6b37fc1a04f1786260c440a08f169e673cac5214f3184022b72534ca431e5629a2797c60b06463cb638f857694d3290c77c8aed04ae29a277ec54705590e8e18983111df902e605c83a29e57122c7764f178b8a0c021d1c52d07452a4e2458a8f804e0d02545c60b0aee0c9c38fc6a50e3d290e77c8a4315162a4c523831506220ab42b68f17154a125c543cf1d1b752976305832689b312ec26c4a43950e3cac5218a5d06260c441268a7d151d3cae1288a869e530d046a484d49e4f19bc3764e4f804e393a6aecd5d09a93c9628784aa9e4715c42564f218a2a12aa78fc4ab1e3b1bfc358833a9e370894113887a948f3c2c5234f198a6611f2782cf050dfd3c1e1898315062e3c1c0fb4f179e2e12142418a929e2f2c8c2458aa48cb71a2432d4f1591f2088447f4f1381ca3acc69fcd3f01fd3c4623b854c9c9f393c3764f0f808e019a0fec4cf00ba07f225ece7f09550d3e25e834e9cf739ec3454f0d8872022c0b047e58fca0a5c3f34f0b862a0c5c784c4a503b93c1e23881dc9e07199c336866b0d6a18ec383834f00ce0e3426a4eff8a1e135277dc04900d52ace2d0830295630c4c18b8f02955b0c4c18b8e6e94fb04fc17e4a47955a291a530c4911b61291e5308a4714fa3bec55881e315652b062408d5495630c4c18a82511dee2ac255cc48f1b612ad6023806a955b291c0198a7c83db12ec0f64a479df22ac412b825314c22ad47838ac1090a2ae409f8a47003e06dc55686398c7219aa55cc31306223bfa556c313062e048c09f8a4700d601040238049155a2ae426781fc9e0f3be4558824f15660c5418882ac9e0b1ac41a04f0380a207d211cc2390cc93c06334862d0cd61c1c242851109aa11842544efd8b860bfa77dcef915620c541888efd14fa093c77d4eff8a8e0c0277ecef915620c5418881bf14c2094477dc2ab15653be618983151def14d41224ef5862a0c5c0eb4ed187a63b42779c2ef0e453bc618585890de13bbe342869a9c7b183c0c882271c793bb601386329dd706c40d782188a77186c28e45378a7614da774c55504660a4c13a4ee78a86152c6dc4ee5833e116a771c1670ce53af61fe85870c06062473982f31d7923a60c9808511d21142770c1210b3a0fd2397c6030e5d3b7e04680188337108c30e819a9c4338841934edd8ace0a2a76dc60307fa113a0cdc19b08b13b6630e84d69d2f064c1c58e9684f3155c07582789daf067476ac2a91d990bae175896c9da7100c0984ed181ca154c1e347318d221cc2767cdfb0b613b3630f8d7c9adf01440d88d6e9c33062408683ff1c321132765c2991d453b264b18ec78532038c2aa82789d8703c40bf4ec1918e265c1ff88ce918f0ff420188c69cb7063c72d4eb7831e040a759c5530aed3abe07180e512b93a8e0718e5c9ccb0324062817e9cbb18240c783d51cb539660c682ef0c0a0a6c1914e3f822a0b6a716c11714570d641fb4a29885a01ec1bb48478bbe148a41fce2d0852394401e883f147a21241c58a2a907f20fc1c7838d145120fe4238389107d38b672884291c5e38b44cf48e381d6238a71dc0511c1138b64cd838f1025387675783409c1313140fc4df983f2015402880b09b8b0be46e24df7832a38726fac1150ded20ae147882a9b8710ac2c883530a960fc41b683ab09c238ea6cfc46b091e003469dc36306e9198633080a899c300a403e4cbd874a0f32658c43307a203946cf8450813b042c1858185196204b404e8a3b0cb532c632a8a3b843603ea4ffc48d0a9923ce28288f293fb085c0ba828a91ef13340fd48ef825e055c07d45af81aa060c09740e98b0e16ba005c00b01d225f2474c37d11bf1afc3744111822203640a2489b846635b21f9c0eb07e51cbe75e844c81d3399407443f3886e0c2c2ab8233048709dc346873481d3204c4cf88ef11d2266c1fe80e881e7237c1d285e907e903a6216831101d20bd408a89171b8634340a38e570bbe01cc0d980d905b626543978d770486226a074c42d132a03cc074890a8487378c21e817f13de09f446e85eb043903a64b7838f054603a44b240f3885a045c72b879d0622089448589530546090c07980d9075a0fcc1fa80cd1b8217ac0ba8d2c81e710f46f1817f01e617ac46e801881e734b46e083f3074a03ca474c8ef11d2266a479c097043923a66be832b05ea064c1c783fd085a1e744ca811711d2395c72c86c312a619141128dc891df266c216838f19c23674372870b0c020bd46fa896e91d31e742ef842d022e39741fb8e571cb226141a58953010a3a220aec15d0155238e2ab827691bf0e941f983cd06b6345a3eecd2f1b823802005c00b0fba22e450748dd86b6047c1fb48b9883e1152418c3531061210e704812c9063177c2f183f70fef05bc33947ef854635f42f085e31d711f76751899a80172334005881287b3120c1a0400b8016267c2018d9d03121ba468d838f07b2))) (q (ReplayFast.packedGroup 6 0x3c3c050839c867f29945378a6b090600841a086b30c7a3c3c0508a66867300d42538009097a0e6c1db8a710672072c53284bb090229ac19f86ad0e0e3bfc537439b894e12f401a81cb14ca00241cd8481069629d4535802108623872253c4bd081200d4004803303962a0425d8481152a00841a086ad0e0e3bfc54d44318976011c0108481087610c421e84410e72129c1a085a50b46154435486b30d5a34a431e870703da07ac55a8f0f1dfe135418584010806020c2858a1f1cce3a22253c4bb0352120419a83410d521ab43328707094e135225ec40914f600cc555446388c6232a204c01f0012121425e86b30682102225ec01f1e4e0022204c40915b5119625e81b688c710ec21e899907fe264a204c01f0012121401a843d08820e84336863b0d62102426183630682010479d8b1a881300d40e58009074219ac383866d0d62007c2428341165a2b2c25d8d54878702fc06e43a1803e1bb21cece83150900d61ce83bb00690e7e26281fa873b29ac010800909060d04355862d073629bc255851514cd0e6e21f8441092e3794531437b8c961b441e4434d871602140c98d1d015504267418a9480d701ac31e8108816f131427540b387be02e2040c4931b2d00d6030836e80132c9c0048f2b154d002601a8491016e002453c8b4101f23d2c585400981022c9c0598a5b004200d41dc83bb167a2d145a0833d0d521acc35786cb0c7a1b7c035840700120f441cf40b781022c9c0598a5b0042048c05b8a79077236dc59e80bf15f20cf46ff80b8816f035401a4081806a02dc5a283bb14f2035459380b314b60084040833d0d6618f477d40f789220d4207ac5351e6d02de040843f087a0f7c59e8df3077214cc57c8a79076a003c1a64081964e02cc52d80211662072c568804701022cf41dc83b714f22d14094833d0d6618f403540818166296c59881cb15a2011c0d48b2700420cd401a8a3f08620dec5a283bb14f22d0407b80f5016e0d945a48d9b0d521acc314863d008e0084315806b00ce043c2c5871b010219721bdc0b314b6072c5688047164e008419e86b30c7a0dec53c839b1692121c25d806b08021ce21cdc0b314b6072c5688047164e008421e844109860d8c035800d0026356a1bdc0b314b62c9c010812915690d460168d20838b3ac46cd40b381662d020d5c5730e321bca059c0b3168a10b40598b45085600d40598b45077629e459381ab0d520dac5a48487076e2cf419a85f70bca10ec21f843d08820d9c5988b390a3612e40e283d11b2e124c6f28ac3034e19941cd80d511e1071621d8b2703561aa436583bb14f20edc59e80b7004a00d451f843f073e18c41a881c501aa23b21a8c43f0882035447241c5816e1b2c1d08465073e10fc218837b071228e20d5cb2707761a9c53c40b3887a11040e286a90d9606ac05983b9005e2cf47a880dc816706ac01a80b307a20f4c1fd843f087a29e41de8df315f200d406a843b11ea15241e141ab806a02cc1e881c50d5e1b7c1fd843f087a048c2038409035629e41de8df315f200a41a6c25703822a9a0d5c3b9027e2cf458983df0b4e2cc41b48b488167071435486cb0d6a06ac1dc802f167a02cc06e813f069a0da459883df073e0e74004846306a102ce1dc8b3d016602fc294434d96920fec2f685e5087e2c4c2e485a7131d0716593833d0676009c2438aa715722d220d5c43d07f60ef421f8533076a004c53c8df315f202d40d58b27004a0cd42fb817d02f210ec2f984411672111450b8a2d1bca0d24561828b08e227cc1b18b31069a18a40e2821d13a114a657c852d07410dee2c3860307a2063c3658339016e03d41d080890a52197c377873506f63b6a318c3e3021e2cc40e5836506ce2b445a4862b14b51266072818f07a2180c6f7844c87b712e436686310d6e1abc1a880031b350f0e12b8db1154d0f0631d8d56839710f4220812580ba133c1b1403596822c9c7aa889b07f6364451f843b087e10c421e844107760edc53c8b3d016e0f0c1e08de51586191c35386a90d661abc3568d230c7a1b5c38382f3006a228445583db0b0e17fc6df872b0e4a1c64378857509e6126414981ca806b2c9c0128f55087e10f4220803516620d941b38b3906922d2452d8471090e0d8c02e8ad109763c3c1c784d4806b062444d8603088210fc6f28ac3034e02dc5938025066a3d541fd8a3f08620d2c4568a5b0092049431480350c5e1c9475f8370915b110421f8de51586069c59383351eaa36442fb85e5087a0dac59c851b06922d242498487097219941cd889f071222b2323c02501ae191c35786a68113021c04486289eaf39a42d54f55968a226c21d843d10e20ff4439489b913621e27a9c43f087a37ca7a8c013017e365c57c847101720d8c1ef8b309137364421d88730a8e226c43b4f4d817e383e29a824891370f3c5a046d59afa222a106c08b04190f5e1eb86d50d551c4670783268a331c4428c47318b161cc444d4f498c1e0c82707ce0f0d41364621f886e94af0654308858707fa0bbc7798a519cd216b2526ca5b0906295c5268a510ae2293c6c883410d6619bc7418f489b23009c5228d1f83c606fa528ca5b09063c7468f4a4d9482296c526856d004a120c1a086ab0c5a347a526ca41004a120c1a086ab0c5a347c52b8571149e29046c88a511b5e14d452682571e9a) (q (ReplayFast.packedGroup 6 0x267c3058eef1d6103867a8849105d60a347b180e105460aa443a8963133e3dc67b683d51edf364c4cc4f6d81c6178c7b581031d6e060c4cc8d6711953dae2aa864b0ca21a1438e8277046625b417b89a117a317fc2bb40e183c20a3416f847f0bc625ec2a4899f0c1600f4408887503220c8c34f821b055a099407083d51332359c7b240e198362f44081849701c212ac33881ce96bb02845ae4f6987aa26627b3c609031e0f542284f658a960c1a7b1cf5112113d86720829f1e793c9614f8f249ebf21cc1e7886e9ebb0f541e989889eb721dc4cd83d1131938b60178e2c9eb309f46c04f558ff2089447c4f5189223cfa73ac1951ce93cfe7a885131e7d3d46611851518313cfe2888c169e7b1f8411288649e77250c11288029e6f03c44374eef9dde0c8a729c22312a50b3e16780591ca53c9e16781fa9d5306347544f25853a21aa790c2a111fd3c4e2fc85f7048e091416580c302fd3c3602882169df7059c09e84db042d3b4e06a8ed19bde1142764c86b044e1f8275fc8ff044623e2758c1c303a23b222bdc4330af53aa61ea8e749d2b0a7c43a400b9c8214140054e938122141a744cde11cfb35cc36d4e758c2239f436d4e73805a00f40dc4e67833a35f2731c97d1caf089c4094e418fb2204a005c31905be204c43b8965130a002c071843905f60bdc466857b12dd38d64aa82251029002e00589a29c5b04fc06e801300f9387670e82250446201a70ec947044e20026ffc2271029357e14582ae8af7035404e42eb85d615ec6af4db781e20744144457b8bc61244601857b1b6e25ec6f488cb05e6356a6dbc491180617ac2f182ef13421724176842f119515ee2488513182d01b6483885307a2240a034c5550af5000e036800300d136461c589829aff1fe411388fe9ac3374c2284d5f85d612446114c1d811e085a175c2eb183a14442f1832d12f612446aa8bf305de356e2a589a09aaf0bbc4d04d55853621d2658c22112a130762f182eb065a17c42488c0517f60c6c2c18c1d0ae225f24b8ccb105de0b844b84cb192d20ba44bf4c4992fa0a6c43b4b5792da0b9c1708c4911950bae1758cb103c61454172851508d611fc5fe81e1007a2f2c4088d4d014207fc1008b57097a2f526a9c4611581353624b8d4c996332c41754d4d89561be437f8d230d62348600283409a3b02844084cb18a2a2422638c02116933cfc1a042e58a960b925a2c49709552d0648688b505e223fa175cb410a962d242888b4505cb178c4d082e505de0bcc4bd891711950b964d0896d05d60b94624cde912f52d260f18c18968b078c5ff4b41921214442488c18967b01640fc4b39842607da175c8cb05d62682598c0791bb637a447f43879b1e0e1a593c4831c392c4e1e98f128c9f063c32748478bd6211a585c18f19612be62408efe95d712046a648e9871623a2568c1891da5018e17480628e6f3bd439b46b7879e1ada562c01f036d2b0e2418dec957b0c4c6af4abb892e3cf255bc02106812abe2408d52954f0c3c7864a9d885a395a548c1931c81163e304858e950b188c6be4a7f883638b253dc1871ce929e60c48e728833106471a44578c2e115a36dc6110db529d6067839a94e30cfc5614a6f98e208046244a6782c605bc0584a6585fe298e183811505b9297e02384bb03d5296e23d80189483105c5204a4d8aaa09da524c051009a34b2522c44f11bf237c1bf4a41874a28fe08b83f49473165408b83af08360fd24f9c4c706c523d604584f3070123c624b81cc91db1104048817e9163061c0c8818d0fbd1b361e786cc84c708cc13148ad89fa11f2455c40d1d511c9e3088726913702141c684ef06fd1ce60d08e628e5701440fd4721831204ba38dc19307163b6a098c18902611bb6113880e81130214044863700cd1b5e14b829511611b363048eb28d971bbc3528d708d6f18240c78e951da1034e09f80d2876b14cc1da46a787f60ef232ec5350a99191e16482868c633acc36887168c57199425984668bdb182470c45a58b4a2a2412f8aea8b4b095c12a8a908ae7004c007807c867f10fc2208de5157a0cfc28a8aae867f110421f8de5156e0cfc2188483004a0d04355862d010212aa19fc441087e379455e8ab71b2e11c406780350736042419f8a7f158a119c013850f1e522aea2a8c1df1a8d14a62a38306867f10fc2208a4884f707846c041a983520804390410988620e6c01a80090772042454e8a4506d20dac54b8a951546120c19d86a90d9602cc5448f4d0a6a345419f827b0bda05ac0b98e3b05b6170c09f8daf1afe0c1a25ec05103f109ee68a827b0bee05f410e433f8862345429a8f4d036600d41cd8a45005e17b40b9833f05b60144749433f8bca17cc2c18dae821300d419f8431001212140bc85e5087e05ac2f984411bca0d2423a8493097a0a2c08484a90a52009c19882ad0ada3872294cb0f04a62bba084c471091a17dc2f285c3021112f601785ed02e602fc7a6801900a2358416d44a98952093c12c8aea89532bf41298ae8894f12147904467887a1104029836288630e6c52f80091e8e29aa204cead1e490e6e019839a873b03fc7028322873700d45308a40867f2934529433988ce12a2084c52309d500d600480350396102419c833f02120e6c7418a8082130084084439b87363a0c54d439b801204241ec86b30c7a) (ReplayFast.packedGroup 6 0x38401e802e8e130d0c283467d93de0a1c33dc0c702fd191e28a8d4088ff1cec34e42e594de144c627820118e903a6111894e81c300bc07080e9168206d423584690bc617c4408803b10ea062c17280a108fe07fc110850712f6191c0f2832d1afa07740b28199050e0dc41bb83570b8a006411d83048c8f21d414682a30552258c4cf80e30aaa267c7b7857b87aa18247a8447f88d611fc4a8850513060e2c776899906e20ddc2068b7b06c61cb402e8b6685cb21d40da85e305ca14144a88221010625ec2bd81e506660cb46be899902ca066432388cb0cfa11fc776867b158a19ac3838d4f18d119f60c580a71a361ba453c8d5a8cf711fc7768cf68af70a3415182a912c6267c7518f6e85cb21d40c5846b08d2141c4c1857b010a11fc2768d5f0cf6029c562866b0cd21c1c31682e48cf718fc35c837e8af707fc43a847f16fe34141d0866b0cd219fc316822b095612c4150849719a6078462542e58956118426a421581e20a22109cd2914bd07364b98227101103a601780e1042a0b940748811039a11ac25e84690a0e178c43a802908fe3bb4109832d066635f40cc870f1196004c06e83430a92056406a8bb8842721d414682a30552258c4cf80e31ee217ac2f18da91bd20b6c4cc88cb12da2d5c2bd41cd863211fc2f181ff045619ec340867d1dda348c38087090cd206dc000802318c21cb426a84610956073463682131885318667f8bbd000a38b462281e106590b965a080e0859f17ac2f182f90b91085601780e1168225ec40882211aaa20444a88505130602140c8887500c206d423f85e31dda1cb463081e51e1a0a346708d67133218441c580a718d2346c10a86a1059e0b941914c6183c2084c0e88d8718c13556408822112a214144c185e31aa9361e14a89629aab2044110895108fe3bb467b838b1332359c6708f0d03c235546664b419682144c2888d5f88fe3bb467a4b4188fe3bb467b851519fd1cb625d84d50db31c0c3848d290cde349c0db40e98052013c6ea8ce0810f25641138802805f00bc0748087033a3a4a0accf5d1eb504c633e8669036d03460c382f10e45022636c869c810f03a401780e1034a13b45988505011e1cb44838777121223fc480860d032a0e245a082df01620dc41bb8853032e0d2c1fd88b5089e1b8c37286b90ca60df40ac808702621c8400f80d101112d0601780e91662023c6af80b1032e152c5a04d5f805e03a4598808f01c2242428289010e5a241c1c48f2b19b12cc675f890895a3104c1b1472d833e02c232ac389120d0f0600f83c11e1d0b2e00f83c1000508a606a80fa820b3bbc1fb40e9805e24242f180e91cce041409ac5e31c4d04162a58ebf0a0a2404483838911fe0654307806109da243403c88b51682100c53c86e50ca62b440ac8a4481d304140748f8e826704cc0a78134826f180432a86570e321cb46df85b10ba63e22074c02f020a038403c854b00c222d42f1819d06620b7c18c8909013611b4235847f08d217e42f88305121a04dc28384bd012203a403880771d3a076447682cb1abd03a64868403031218342f1833105be17ac1528f1310a60b7406a81071dde04cc7c689050cae144c39680e8826f06240ff85050452240433e83890cd23e3401181b6820b24240178ebf020a3d94047819700de01d409b82aa820b242447f860f051a018401785e3166222d40c382ed06461a8c37586571b0e23fc45a81871d7e1414480860f0bd6178c1c48105089e0fec2e44d87920e382c20683fb1c2e2412598c5e3166104de2fc85f713de361a082c8b511fe24345a08e7d14f100be0178136820304140a88100826f242409b8f550a0a35fc4808f87116a13b47c7854b0ff202144868a791d7a1b8c48286b90826386a477c185080629e437386e50436194c4774f8b82ae04ba09bcf551afe242428289011b4624342f1891711fa16243fc8de905be13b442981371ace241a09bc18b0c02152448583d511d21cbc1a583fb06e900be4848f55005e35fc716813705f60bd409c8143121a23f42c485491216180428289010ff20b7c7c54f8f9b26241a7c6c40314f2361409a4f8b90a63e2c39c89069f17062c2f584ed07aa23a4397834b07fa0fdc4824f898a2215d2017cd7f0bc60cc46f4816502ce00bc6bf85e31bd2242409bc8b510a60354175402f8bf217dc09b802f002603727c3c7f9071a24027aacf55121135fe6bf890880c7180c0314f7d9bca363c10b464788d611a42f882131672191c0ee4a37947a22cc1e88a369df701741b842cf8bf217dc16780291df6141423585eb042e014426d8f7d0032050c1b18e6507e93e1602e83629f070a7c49f4f819f020a7c14988909f0327e414888b28ff71ffc3fd87fd87121ff266bccd719a614446684f7f90be24a414a891c9d2711ac2348da51d2602c2725c18d1c953df6670814306d93dee39e828a9ef3217c49f83d312653dde1db83cc9eeb078c6a34f7387520062786c0931e1919c633884aa859f05bc16782169ec717fc0c58f518aee1c7432881029ddf048408b83049d6318247a18450978f1c642bb4bbf8a2233da175cbbf05d52f0668085111a052efe28a8513178d0bae5e08511177d038617582df09223d440708909007a079440888751d6225ec19989990a92267c74a83d517ed3ac60c5822112a207444b182950a92)))) (q (q (ReplayFast.packedGroup 6 0x1c7410283fb02c2041c1f088099aee2032323c00b0bc614247aa8e1d1e7a10840d080e51c82154c09b8e0b07aa063c30382a31afa06647698f6101aa193c32380fe8843002c7208137026a11cc28484770e1104de00585e3026d06864a58225101504de70e83331b520b7c14681a11e7a359c7698459030603541fd8421081638d409b812f021a2534112880c826b002c72086070bc614247aa8e1d1e7a00bc70583d5026a3b2c79d82a31afa06647698f610c9d04d61c4838f026a2022456c50111593c8611289449da722ec11287f0826b140427e8f98801704d401e84fb001600bc43a84fb1da634144cc4ed389f61e6c6dc85410a0a13ec4c18e7d10220214276818b133e237e46f8dee9d6f10344c94eaf91960bc44d04e6385e62302471c1a11da9021e0c680868017341400547ef8e323aca376c0e3031e0a44769439d83a20a9c10a408781aa0bb41ce400b826a002c0438979007a1bb22d8c3a707990f962aa82970aed021e043800b026a00f476443e384aa238a0e6c79108f9021e0058087005e073460e84ff0a060f1e2a0847c839b13fc281802f0a823e6411387911b71021e1e3800b026a141401e8e63010e0a640c7860d1cc60734043855507aa0e247a18c4e878f04d40e8800b0be20f1c10a8159007a398c79283e2878f04d4005828d078e056401e83e3831e18342828e63039a0e241f182271f36202a1f1c18f189e1b9c38c860d1d6625d21e3c13503a213fc281802f0be2054e078828b1a8603ae0d9853d08f9002e09a857d001604d438a80eb10e625844c4899b02b23adc75785b110e6062c30385551ec626746d188c901aa2c4a075c00b0a0a04d47cb87150c1a03ac4c688771eb62594072818f0aae114437386d3079103ae306800b0a0a04d47cb87150bc613b40758e67051a0f1c436886710de0f3c0a943c782b23abc72d40eb8c1a002c28281351f2e1c541f184330bd613b443688670fc221bc18680eb0aaa064c04283cf08a223a437386e306961b4c378862f078e0f9408383990d6f0fe443843e38c1a002c28281351f2e1c542f181590fde0cb46be816303323b2c16f818f08a21b9432985eb09da256c4ae8803117a1adc474839906960fe44af83df07c6035409747ef826a1c541468ea30c1a063c22886e70e323acc4ae471585461fbc0e88714801704d4005857d85520af62f185f10b05002e15e85f1026a15f42f184fb005e3c841d383cd02ca35f4198828d007a002a15ec505026a3e5c2b682bc9f2f3e5c4c0838d0b613e5e1c4838f007a202215ec02f026a3c842f8857d0a0a3e5c439898112c23adc15e85b1807a203a15ec55501c60c3421c86070bd6178c27680850316226c35e86bb0d861afc34487190e16197c2ee8a4d020e0af4118896b122e0b6417b88c905be26740868575132214441d783f507f616c27cbc02f026a3c842f8857d0a0a00f4219860709da17c41d383cd01be05b47cb886d10ce1f8418685550326021444d8a450d861afc1fd865f0bba35dc1f088709f2f0f54303818f08a21b8c35c8ecb1006226c4ad4f2189fe140c2828db71e423e1c7cb8389031e37bc37186b9113600f47cc4f978ebe11f27c3c79d08f93c863c9847c9b6f1e6423e457d854636da09ac4fb0afa35fc09a84fb121215f40178f210a0a241c4808f97071215047c3890a9e4315f44298505005e23fc48389011f2e183c1c48f9512063c842a0890a9e4323fc0c68f211f3737bc373871907aa3aca7c3c8531e423a8c47d457d8afa178c71384fb1f0e242260ec1b1035e30727c3c5e30afa399c282802f120e24047cb83890a82214c48582af0b9a3e5448145cd831e37bc37386d307aa154c07283c88afb364c7c345798afa17342bc4f879f3615047c389069f3700bc7cb4f998e8e11f27cbc7751b713e1e27d8853031e14147c3890b1bde1b8c35c89091202226c3fc4f95874e350a7c3cf871cf93e4e409822112a53d467a8880e813302640bf44498c1211220a9c6090aaa15dc38e86eb0d8211440a9837e889311247c8c6e70dca1c6438585770ba636fa7c7c05503f13e3606a88cd1d4622f27c4c587021a16b432c812e9f0303947254f71885a0dda7b5c7190e16386a754c2a11d5111fe2ff8e5905de11fa7b2c2d912d525264b9822112913d76432822110d53d464bc8221129d34fe69f85769e2b15547784def87aa182422842738d0a09ca161c29f133a17fc4c0896b12c210e4121c5890466038c12142738d1e09cc10082c2889737bc2254f1389ca147a767cf150ff11c86078828a81fb03541798a7908061b9c372821b0ca603f40ab8720805f00bc28f84e5005d3afe2018a7905e63b3a75bc99b0532258274ec3ff12093a4e7c0899f13323a8c4b1464f81aa193a398c30d0e6137766ee844e9cf70e3c73d4e7d9b22204273dc389101124d61e889349c3716ac2e985769c2f267c4b188cb01c63dac0c18e1381aa03fa705c80f044a253a6eac0e30c0e3b2c75b85151b0f194438e80689abf058c1fa4d5b9ab2040a6aac9a11196350620182f11d1134162f18cd3883e114a658c0e3149931d63088e130db52ee63048bb898c3154c1e44bb9831e2ee2627c60d08a1210e0c1884301fd00be246802e97733b1c1ea8e7a96af38745a0c8110e7732c44bd40e190d62194111887480ef01dc4f7402f88de) (q (ReplayFast.packedGroup 6 0x21dc4b280e3133601a44cf84f9130a0e2c219819309ea002c7c688cd013a25bc08282df05ee23bc4d141058bc60cc40b1816502090276173809c820b233443b899b1f1a259407185eb0be20b6416d814d03f201741fc899507fe112c1e68158820304044078873120e04142f18d7d0332232419682df02ca01a44cc84f9130210e401787991bae062c2f8829f01aa090c4b080e3013a25ac17b899d0bfe2c4c2d88988848701a44cc84f9130210e401787991bae17c4143823d12d602740728f9513110416005894f061e01a44cc84f910e6178c27682a3020a368c48b82c2820b0a8c4b0855510e6038c1468069133213e44c08439005e1e646eb800b129e020c187818b09da17c446480d5020a0b7c04e896b05ee26742ff8b1313120e9c1e680ef0486028407d864d0ca600ec09980dd0d4d090e06a818b1c8e28ec35e410590e6038c2f585e30be20cc40b18165020a192c07f85b102b10416342862f04ee042c1188f64820304042f1832d05be35f40b2816303021824034802f0bd613b42f8824310ea1f843af84f509f213dc6eb886d07160b044748451020a0d2c37182930d1e219c143823101d608f41fc88691ada21c2160c3cf0b6221ba082c06910ea13e4436838b0016219404184f709ea178c6be8199109a0cb416f816502c606043048433005e17ac27685f111d21144082834b0dc621e417b886902160b0443382871d8a03ac2c586b68487178c19682df1afa06640b181810c1201a401783d5053e106427a84f708921fc47cc80d504861082224c0690bc635f40c0816303320cb416f841909f20a7c1ea8609020a394446789870716193a082c2df0c1217ac27685a1026e230c1c588e908920d2c1fd8105118d106614f83d50c122044465864f07c2028473e89a10bda10644c9424387f60ffc40441018202178c6f482df122e368c1468609086617ac276824310a621e443482a30b12219c1f9855510de1cc4124ca4110e1090e2f18de905be245c6d1828d0c1210cc00585eb09da0f5468c824905461a2c48284f912b620044018805061e090a4adc18f0716256c07185550af524160348f6d12c509261ea818f001600bc7aa84f509ee09244028f990b1210b439783fd101a045c6bb424980163d5427c802f0eea375c6c383d5031e37bc22486e707fa1c6436689051472240a080c10100d2002c01788750fc221943af884d09f2375c436838b04921b8c53c854310f1092627686b91c8d040614680690202232c45a87f109f20a8c4618249117904061ea818f051a182403480d507c234646c482a3020234d47288e168203063c0804d358bc60cc40b1806907fe34d47498993083239f26c4c28d001600bc7aa84f509f213dc6c485431f3136263278d8787162402080c44d0dce086c0804d358bd60fec2738daa9a330a34034890d102a268415184f912ce261c124c38b1d4504de2ff824880d301a401e81368a0f05b469a42c184661b9c37186890d1e0b0209bc13710a50b067748201058109260c483e0826f002c09b80690bc6389c12480691dae06742838d191c56240268cc24900d23b5c483860d0a0e063c3ba819d09da17c41c48d8707a2240c6c4807f02de05d41e683a91dbe291406d83fb1a3136262fc80391b1201bc0584d87849201a476b89070712178c733828d054a23ec071860d1cb5141e12480691dae241c124854700d2092476b88b50a0e178c733828d01aa243420184990686240a4aec16d05b9141e12480691dae240428385471219141e1c482490bc601a47338ed701aa063c15288fb01c60a3453c8a3b0dcd09264ae82490ca201a2124c06900160924239850908ee141c0ce8e2b1b0e150c12443ab87560d4c1f84d8780d2178c713800b049211cc28484770a0e361c1a181589b0f01a42f18e671b0e37542aa80e3051a181c6e988c90306390606a8d3e9bab0a346e989609b0f181c733828d020e241c45a890d031e0f541f04249849225760058136929b0f540c780e30c0e3a8c06a85151b0e03fa124c5e300d2389c01782491b461532345c3d5031e114475186e70d161c6452086cd12b91a2e4b3895712be16241fe872e849301a41248651807a242a124c5e300d206741988e67051a09246ea88c912c2060c07180d5129a0bdc4b58233149a1a2c32880fa9c3b12fc2754dd58bc601a4733828d1c3a178c034819d06620f540c7860705be399c1468509001617ac06a842107f60ffc5898dd512be257471ac3a507e20d4c24e8d829bab0f546ea4dd39c3a0f546e98dd512cd38761ea8dd51179374e1ea818f0c0e0f826b3c42d029509260058249026f142409b8b30929b00bc2a647ef835e06cc1424729899212f2384cdd30af10f8617983e0849301a42f1819d020e1c2445a8917001601a403c842d04921c760ba80b0849317e42f585f70bc617c403c811104920a2c6e381d88e13002c2f18069020e242c3038e67005e0674198828d0be2060c06a854d16260bdc48180f1093a0764145873d1a85191e71389068843060c22686e70dca086c3298f8b01fd0f8620182059f2211320d0c3470e1104de01e8068826b088c45d41078546399a034c509001638747aa857d00163cf42768e410c0e04dc70581350866063c1ea84210342154c07286471e760c3414c8ecb0fde1bcc28a838f0dce1ca40348801089a) (ReplayFast.packedGroup 6 0x6343b446d78dae27f4150888e87832db46558be718b212141e04a138c1e0c9a508cc9d141b3cac5f3407780e201da083cdd9020e1bda504c587021a10041f349fd8dae27da39ac48d0cb91a5e1fe89888d1b18241e78d610d991a1e3438a4c86170c2c2aa829304661cd4346869713cb29344cbc157058920ae4cb8227105527766fd8dbe93ab1c7c5e8498d85de263241cc5ff07aa3422043c3d3010d1a4614f83d50d6d027606a80e3053208cc085809d1962175c343c6910d0d205e41c88169383192438049bb810a020c4e3441985e610624d5c71f1d651fd60c681830fe9265e415822113c9212e0ca84509077212c41d498d85d227ea4aec70b0b5120e641c822712b920e64c689ec9057284c11289c0904f3cac6644817904e205c41447e590561f941508299104d20ae4158838931b08944d349898c0629124c3c75704461d324aec2211355205e111881690972094111884a90672574419881a9083261c420495d92ba08941108a08930f261c113898892bb26dc11389d29083257442248339066088c4204987941a08844ee495b92b6261c508822113c5261e6858d6892b7256c42447e3930e3c6c3f382230fc5262611289ba930f22643f682211109261644188af044a1faa4aec81f044620d24adcd0b107125261e889d4920b0f541e989d091df1cf47a683bc8b1f14542c748e9855a079246fcbc3183e095c65f48c7833e388a45fc18f0af521b63058322908728dc4368843115d21b61ea83d31469210e1e788a8901312741a4473b99ca144467147318c12182c506471d87520f3238dcbc10a2a144c683468b94260bcc470408781ca021a096c18705da172c74c812c8ca317e42f585f70bc6194232cc04f009a05fa328cdc703b919361de85330a99192e0b782dc87e3104c1f8463582ca1c722bec0df051510662c38401021a1062102c609040915062098ee08897104c1fa41018aaa2f1a07fc1b1035e06cc4fe400b820200f407f81010afa150400541cd85222562005c00b09ee13d4017844b0399090e11988688203002c080854101fd01a636086a28017002c01e8242801703fc034800b1eaa204415e82a90e75172e0c382ed064503fe68280fe889713dc27a800b005e3e6422582210f15112e0178dd6883304bc32c8dbe8583038c2aa8d3e820300bc3ba8dd681ff040407f803d10a503fe08080ff0ca104de0b283cc81ff01a4017813701fe26643cc85ca81ff040407f81370582106403c842f0893139c1bb4419801600f459842c187aa182409b80ff00d200bc79282c10c9a10642a184491bae038c043876c8833232c3258962858303fc79283d50c1204dc034800b005e193420c86350c9e0b7c27a85eb0582112a31ac3d50bd6178c74483fb0c6a0bf474646358a86112e2fc85eb0bee17c46eb8635036206cc225464f85da0b8445f441991960bb40438e8901ca0fec1ff898b0832264a326c97b0f22172a09bc101026e00f4483413781fe3c940808137005e0f840fcc47b0a9904de09b80ff07aa18240fc896712fe233c325c0e3010d07e61ea8609031e07e46a088bd0aaa0fca1f0c1970c9904de0808137032e17c43268197035e192a1d3c1d9050904de1ea80ff00d200bc09b84f709ea0f5430483e112fe233c1d3808701ca3e544c743e187aa18240c781f91a821db46eb83f30aa63e5446242c1847a0b5c59e82d883f318241f088c0826f35544bd4107823a07e207fc069005e03fc43a875f1bae150c080868b01fe21e40348875005e1d7c6eb887310ee178c080819d1cce0a342f88107026e19344264107879e3cdc16040ff8bc60404733864f01fe01a44cf802f0f3a375c2a180ff0bc604047338069133e00bc3ce8dd71336067419882df051a268c08386b70c9a233235bc60301aa100c21041079f2a056207fc1010d16178c0808107120e040407f868b8bc6399c327c03d055d11263c68dd681ff178c080819d0662399c1468069001600bc2f8810701fe13d427b8df903b2054c224864b033a193603c842d0162299c088814500563b7a325c1b3051601e438e444988921db46eb85ed0a860c122f6c5eb0be208f4225c95d0515112627b84f507aa18240c782df07c2035421083fb07fe112422585cb8a86375a225c609031e2c4c3ca4449874e265c7778d7681ff06743cd80ff1196368c70e8079085a28a405881111dbd03fe2f18e67051a067419882df12a20c3c1ea8609031e10cc1f080d51342108417b83fb07fe25b44c9810b0832262c07280ff1086192c030862f00fe02c220cc5eb1c690e9e3cf847c848701a4484410180d2002c01781011ea209cc30482c307aa0e9c40888070486200c2aa8e51102a0fce1508f2d1cb1090e728881505421d1c6eb82431cb10e9e005810104e60b0c7a8818f00d213b439d84f9129202141c588de85873d743f042739f2625f2121c69f1f2a1c64366880a820b0b844a2410180d2002c01785e30be204044858953133e1e7440988771336020c27c8dd7032626141c582431afa0cb40b2819905be2334139896510ee0a440824273930a0c3c1438231047a25bc0858f95131a03945858aa70b961a54162424380d2267c27c8985133621dc00589530bd6178c276828d0546259407181051b4637a448b89a305be25bc301858904660fcc139898d0dc6290438d8994820b))) (q (q (ReplayFast.packedGroup 6 0x2ca423285111645119618881050bf2179c28e897a87ef2b641fb83a3862a0c5c4a18313128a3be41198aec820b2b64189831706220e8c55683f7020a251a225c013001a03721d1c3a316190fde5238201159109d60c681910fd5098634f871905421b320dec009166a098455185f702fa179421d816b08822b7c2918515037a077c0f1803d043a35f473e8840837b06f41bb82611546362c235846706d906f659a800915be14542fb85e50a460984551802d02fa06f40ef8abf043a09d471d8acf0402254213ac16b0bca05f42fb8b3500122b7c28a852314b202c468e426380c20dda130cf2b163d057e302829d0e461a7c7b5869c82b7217c06a88b681cf0a4c11985550b1217fc1fb86830e2e1c9413182610aea16ac24080e70d260b140ad830b0a1612540a7c02308c9039e2c485ff04660a4c1fb87250b56134c2d683fb0aaa1c5c2ba84810d06098c130802304ee053c39182650ada1a2413a8c59149a125c0af80e7061613b428585310896165444b8411115d16560e181b50e7223a2225c44b0e72215a298c40301ae2704255444b9272249c208c6230a39053e1498233029d0fde342868f13c90f1e6aa8d731ad10d7e2a483c682ab0c5c28185fa823f375c291411b8236047c20f843906be10d408d8d931406175c0aa85d108aa397c229819f113e239c30e86210c2e20f45118a21144a089c15082f10b2a0c9a08fc11b0a6211bc2468411023e058c22584530756177c1fb85db07621892225c40d0235047e08f811a8823046c08f811b02c6112c21b811b08220d7c21c88e507621034298811b091a11bc22985df07ee189643683768a63046c208835f087210dc2988625068e2392312c3470bb7046c2078d9306be175c21c81550ba210dc5008a1d113a0bc42058453143618841508625143116562ed8f568a63046c2ca85310a66102c6af84548823104472f459582360d7c21c84370f9e16541d287c08b2b046c08f81630b2a11f42058a2a881f185c20784528f9f047c0b1844b88160eae1fa85df08a5047e2058454823710dc219843906be285c21a8a1f074a1f141d5811f0236006401587ce875710dc219843906be285c21a8a1f074a0eac3e283470b2a112a436c0291d1920c630f85828f9f104c1de47cd8b2a3a641fb43ab892212341d58b4716562aa45728dd287572b8c1af848d087210cc28f8a2686bf0eac1af8413106118962ed8f5710d90eae1af88a707561f3c31283431e790fe60ce832a875710d421b843307f2229c21b835f0c4210d41a18a2f0c4a281c2ed83ab091a3cea1d5c437086a1f341af83ab0bc6107c50a8ed31be9176e2ed81550ba2143c2898f2c914f0d7c1a18435086e10cc516861d14611fde20f819f08a90eae1af87f70c4a185c30e83ab068610dc21a8a31140e229c79e8437086a28cc0aa815f1cc223ac72c80d514761a7a3fbc3ab0f9f10d421b843307f30d0c51643ab8a660d7c2f185df06a60fe4339435f86863d0c6698433086e1f3c21a8a2d068a0eac1a9836d091a22b43fb859508fa0d7c1fb4f4399a610dc2198435082628b279ec435086e281c15088a69e772b945a34f3786a60db216cc1210b3a0b62571c5130a1e2b8a796c3270e3e15d274cc48d1d313c6e6df85330a5e05dc1e643f186b20fc21fcc16f070a0fe2774c61d19a504de76c855d026d285621c8435086e0d1c1a28a149da70d5423e45958b2a166423e4ec58c2a148250dc439086e10cc50d8a171d6718742294e99898611f2572c51515c938ce25d8e329d2702bc4764e8d80a60062723c051003138f602680530ce538d606080189c5718842294dd3887210cc6e94e238c320cb2710c48b036d385e306844e98eb065463a4e05862a157c2fd4df989f632fa6facee308a923de16888f69bab375410c42458a6e09126f7c3a10cd619fc1154dd5812607ea6e9ca930d8e0e42098c13104551b1e36386ac9b7f14c429785fa9357064430589ab064d0eae2ca83aa9b13164c16e4b0981b2036c6f14b0796122c1c0bf45598ab6156423e44dd8a7e137228bc4ef071a145a6c3c1911c4202aa6b4c2271425318607283d318c1358630f8e669aab18340c9838f08a135261508d709a7f171c0a24d3589860d8a68cc4a10bf5342e7758018843f06bc10f43b5876a0ef2684c191064918e631c8ab49a0f11a423884ea932f0e3471e468785de18145288e5882a31304275414f82a2053c34342778d3e1a6c344868f132e09da672c0f11a862db47bd4c939932324a19fc33f00111c4e3078713064132fe30d8522925712e45604915922a088c4954cb189062ada51ac48b14691fd60c587f48b6315842d847318c0e1cc21cec55f0739316614c8cb09673132459c4bc389122b125e0c61d1c4d08562b4821496db12940ec4a7f8b3229fa59ec2f91be905667ad81591ebd28e624e847c9277182422649359a920cea498c93b12620f4c42e49118206381418f46dd82da0fd2202c4050dba1ab21a7c34f121106f624781bc90c32444493485590be215c111885490b724d443083cf10b524d61ea89348cab23fc42982a112150d3e32a89008097012c1a74a378eba1e0c1e88784946b121c2418c2294531214244848b19fd0f6e24f81d881730f6c05c49119272088c488488d852e22324fec3831b0527a614c89e885830a64160488f832a) (ReplayFast.packedGroup 6 0x10c288848100360b2c24b84ab0dfa1c1c37c8d29035a00b400c804100d621b402886cf03522abc17280b8835333b40d48c6880d71444240849709561bf438386f91a5209ac5ba806b18d201746a88cec84d7010477d85110902125c25586fd0e0e2abc38086810dfe1b2431d86f91a4609ac57c42e5840207aa135c11b096e12d425d8b67158e028422f839500ce0e5c116822f000623d4000844705e21b0c35f81cf0d4a177413586da8597120461f8c41179a06b40168019059612c437e8707155e30f402e8c2509762be2165c5711eea30da00dc0430a22120400d8053036d006e021801b00521444240851f059630fc24b879b0956006437c80511a5231a41008d268597008c021801b0052144428f82cb17261e6c00c807301b90b2e288851f092e129c37c86fd1a461c1c0028aaf04021e6c05cc02910da00640288c668037120405c83a1036e2d8c5ba801b092e129c37c86fd1a461c1c0028aaf04022dcc44e8b668173144424080538cd618e4334404380a628a405c8eed19ea310c5908b2519fe2de405085130086007c5e182cb0cda19ac78186c90cfe1c1c1ca822d045e117c47a806901a102e6029802905ca00640d880b885cb014405cc2e519ea310c67f80b918d90b965148eec80a7227c0d6802d109206b40168019114e014c1728e730e36147c7aa81e310ca335c07c803305d5229e02e805106e121266f1883180160872029c8a7035a00b400c851f1022002c43a818b07d201447868053009a2544339822114de260c4bd838b1edd0fa61b8837706ae0d6c215834b07f610b420f8983132626844658999021a161c301838b07d118a63148d0090531fb4148829f053620a442488370abe20c2453c03d0a3e242244fc51f181e3cfc6118a3506761ab438384d51a9e227c25c8bdb00722274609489f982e13546a784b917b6304c0d8805d10da00645af803b01421ffa44ec1b100ba006241ec34908e20d8a3e7c7cf055e0acc0fa819d11da0d223e7c213069223b40ce82ab0f83157c145472d8c36047a017c21d1a7200bc70e41f7898a07da392c3471f2a11f2391c16704391c8661c820118c50ece1a380ef07651c3602686728e07120c6a643b3879a0ecc23e46cd80421a8624184971691199e2998e988ccb34045a28c468cc7364c49c465b8d561ab431cc62d0e0e354c255462981422e0228bc1f31a59119e2f085f10a4507de1cf81f700aa08721b0c3610ce5109e5248d0a87cf333c28a8cd487bf305428a8c1a863b0e2c45143138e7a3512180c3d301ca356c6304269978200fa129c4f9101108de047821c846b024427c8672842715741e64207898a1caa093c58b024d07d62b48720808b166c16e4043978619ac33f866d0c76199c6918489003e028428982cb00ce08b411781f5000e010c0228207030e0c7423084b7039e09a41358d748393125c79141c788ce37920d3ce81074105de0e8821c82e3038c32d8c58824f06241ff8e171d360f9a05cc4890402144c396406b8402297a023c105008e3be45794047808e2d0c05c806100d6049c189816902e20c4417e8d3f05fd049e0358a7304aa2c42035c04716863a0c03540b9808e2d0c0358ab914a901ae05c812714aa01ac5344127808e2d0c05c8aad159a170c54f802706260c4418081230c72388205ccb11153e3be41298af280d70c4c1888a7c808f0c4c18a80471dee2bca023c04700d6298454f406b808e01840da8a6900d62b34013848706260c441298b11027e0c042d08e33036d011e0358acd0976121c19a8a4714aa008402380b902462ad40bb8636817301ac5668a5501722a7c1298b11008e008425d8487066a291c09381779a5207b452f81a7046e08d433281c70c51049e18983110e062acc26c40b994aa00840358acd090e02e409181771622049c0198a7282ef291c18983110602168426c8add0e06080410940b9948e2ad431b8d291e62297a035c06b00422ac452a406b81722c440bb817b02d205c40358253153e06fc0f1824d160d01ae05c8b11062e0c4c0fe8b2f14e62ac42438a550092049c03540b9862e0c4c0fe84d3156202e41ef85c506e902e618b831303fa2cbc52381a7156202e453984b9090e07243318b3b02d205c41db814483930c5c18981fd017229cc05a8ab114aa0b7c2698a4706ea17141ef85170392071c2134517862e0c4c0fe8b2f009200842438335148e069c706442787f60c4c18a8317062226944d689a7084e16244d481950e5d0f7e1898311060102e65978f17167e0ee459d83df01710dce35186c1071a13bc0428e55010a0e3435186a10c861c34054851700c2134c1b94693887e3a2a341c1971c5115061d285408cf703c42b48d45051607441594663866a37b429686628cbf00ac71a4625861a038c32f45db810a265a2ebc2b305110fa62278e9b07d11746311832c8b2b164c6d545318c46399a073c2e901cd1476152855f0b05146611284f10c1a35541c78518892b0dbc69a8376843f06c410f44679a8636b2232cb6d04290fde18b862109f617ea1d1c61b054e160a19bc31501da19ec125c55f050d08e66eb851c83eb12246ae8bc2820b0e8c56c846504460c4c18b83f703ee11dc18a81f50026092c57681051652370458a83370966291c0d385f90bce2c8c28e8497158212044b1896d04721c0a232cad9020a)) (q (ReplayFast.packedGroup 6 0x380402e8dad00aa147407b851f1ef23cfc66b867d003227bc12e82eb017e0a1c0d4803f0bc2389a1b0c05500d6147c01e80c503a2068c19b8cd70cdd0cde02a806b1115068e02a806b01ee222c38e40c5807a015403580f70a3e256c3f1883307a60a7c38e40558a3a0af425381c3094a0cfc0d1803b06c20cdc6f283e900aa032c062824b0bba3c2202ac51d094e0cdc6f28055094a015e1aa835e80ab0af40d184a7066e379402a867302ce3b641de842d00ad0fa600c886d0e190cde1b081a30076129c15e851d07d20cdc6a1801914923c221f4c1a306c203dc01d803d10920af4035851d0a3e2d041d48a4900310d8607b81a3007600f4424806b0a3a147c1b0801912f620440c883e886c3015407b81a3007a129c035851d0a2e032c062824b07520d8478445dd870e216c70040b981720a442ee45179092070c19f82bd1b6a147c19b85171e121f8c70280ed0a8e18741258841096e08ec0c7871d10520a6c41589fb131a1624353872e8a2f0cdc1b0c1c3067e129415e8d8f113101561dc81a30076129c15e8db50a3a01546bc80570c3a0eec2294055894a0d7c1b080550692350c28b8f08834701ac28f81a3007235fa0d1c4a716da0af401f8e1f03860cfc6d6855f094a14740d18019047e27bc2a486391b960e1a253c0f703ca006c00782690bfa05d428e801b0026003c25380f703ca01ac31c851f007e13440478861045e0f4442a45fd8a3a006c009800f094e03dc0f282bd00d6147c10e886110aa13441e8863b045d14760d780170035134628f871b1efe1c7219bc0ef0425068e0068013003612945b6873300b7292477d8d2c80af0af46da806b01ee00f47a281e50346070c78584a5067e0d7c19b83611bca015402b8d2d09a23c2402d8ec280af3c2c02c81f30a3a05fa02ac05500ae134219bc0f703ca12947a2835f0a8e070c19f806b007a068c01d82bd1b6a147c00c833702ea227403086391bca363c1aa8f090fc612dc420836d1c0a1c6c38e829b082617f450588e10d16386244ec37706e20edc1aa82131bc90cde01d8f450032070c19f803d057a0cdc7848d2d099e33841b84361812a0d82240ca29146a30442408c0e8e0314fc2a2847c8a3b03c4784406b81ee1c047a281e5094a365c0358ed50c3e059c28e85831e1217c42ae8899870e34b442dc4cf06bd20864108f3e90933cfc51488219dda1cee4248515177d01ae07b870100d61cec79f871b19ae28a441085711dda212667a851319fd208666b881310ee089414889530e2a259239dcd9301ee147c4cf851f1d2a1aec38eccc917ee28d4776470f8c3e1472380c06b0a3e00fc484867d805603dc79f870119ad01ae6c98311007200f40ce8e670bc2178c2f2861f0e1e06bc5b68dad011e369470f8a490cfa01aa387c03d007203dc28f801b0026005c724857b1e7e1c6c66b81a901de0f34060870184ba0baa2bdc03d008624fc49c891d031e155407182990af51afe49c8e27075217841e646bb9ed221d2337c3eb10ea0f4c4c5465b81de1c7231dc0ef0c730ea410945dd851e226225bc8410fc60f4441944a78abe3922223c35509a10fae4be8e57133d0f1607c8876872f21ac4be83d512f10e561a18d4306ee0dc41f58f8486f703941e881031ab20f12172ce6500d602c2165cc990e7509ae1bd8102845f24cc4878223124906a642d89308173224414d89ec808700f442f40038172010c05081a91822302c5e6849709561bfc38086fd0c761b24340870700060e5c1ca822f045a2b04557845f0806111c17888f5096e3aec35d41a9867609ac3558bd30c5a2d1205ccc0901722f3a021c01b0026147c021833b1822302c5e68b59092e12ac37e870703523034222845f0b4e2ff438788b9133106a625586fd0e0e2abc1b38c0680871aac31684ab092e196c5e9401b8086006c24182cb0a2a06a432d833a8353010c16585150352006c24182e517a6125c25586ff0d622adc5b0806b17ba08046a642e580863d1c00d42cb8352010c00d84830596393c60c42cb890614447a38bcf092e12ac37c86ff1a52348c358800717b201ac55b8b5a835306a400d804309060cec288865a84d71444241865b156d07ae250855d069106a60d6802d0032010c00d84830352312c681849704d60b2c25686f90dfe348c35881eb00a231cc1008d20859715c47ba8cd684d7010c0d48c4b092e006c24184ab0dfe1ac453081eb89062adc5bf41a98086006c2418515035231340f58f1d096107ae2b88f75187506a602185150036120c05cc4971e3d006e021801b188a33dc24b81a918de06c40358b7b03d602e460841eb894e39fc1d041a98086006c622849719ee08040d48c111452129c002c6f90e02348c3378005036d06a600d8c450402010c67b85150a3e06b401681a916f602844248913007a20820d4c1ad005a006467d851f1e1a244c0f18885199a03e40198bbc817300b477d801880d706c40148e468037006c021851109020b2c24b84ab0dfe1bf43648707035206c40358c09181602e45578c0680d706a40d880430a22120400d82cb092e12ac37e8707005a01ac00c8cf300ba2abc67741a98086144400d82cb0902125c25586f91a52348c0038bd700d631aa003c201097623c400381ea817330244368b591a9e13540508bd709660e5c1ca805d088a0de45688c0c80d7) (ReplayFast.packedGroup 6 0x2d9211ac85f127e1ffc6bf8ddb1eaa364c0ff88f3127224bc1ea838b0c52028c6f78b7c845f18a45be8cf30906008478286648133196404c422d805200fc0018005015a20c471d8029001608b459885230bca179c30a8b311dca241c47c88530eea242c32a801b07aa1c8402182b0845b053c0058e6b121108ae1798690829f053c0018f4f10a6364c483890b07aa0f7c7958cf30a2a33e20f9c7230661054e6838348829f14240028131122a053c159850910aa119411783d3053e0f9a0a7c00311260ac47a7814f0a2a332c7958bf8829f2fd46638f4719a104c66bf8127801608da077c347018315a40a9405580aa350a002c0051ba2000c2528d9716da06bc06084fb00d634bc1c381c7079616c4075c4df09ca11f2060c005007e00a46e88003121235fc6c98b6d094a06bc3fc890700d60e3c0c9860d1a5e0dbc48083fb09de021452240a396ba305204fcdb908fa1314696406b8cce0d941de405581d619ea021c113032e05fc058806f13dd00160028003007a2db46d68039094a365c78581af00aa010c00585b90b6617ec2b1848d08f901565b68043011e36b425281af091a11f427585630a66380c11f81c700ba08d2002c003007a2db404784a51b2e3c2c7ac80050026002c70f839f023205fc0ce8b6d035e129404f8043897e131470f4005807a2db401c84a51b2e06bc00c800b1c3e292402e83871b4a00f46d68d4316da00e40d7801904fe12947ac808f1b2e3c2c70f81ef05ca067c0cb8d4307320d0c1468005121237e4159401b90a6241c47f88b5121624341ea8d40800b0014483890111fa22d41c482e318ea32f474e4005918225e44b989690712042c65e812712ed000e28e804300aa000c01c806b0036000c01e80550086028c2528d8d1eb2001407780cc800b028c02184a51b2e001402a8003011e0c5c146851f073239940c0819f10ea26641bd83a91315028e02a8003011e23cc10e85f10cb6202200dc0550006023c01e83170086147400d80c1017e02ec05e80a3043a12743e740a3807a0c5c25281c71a5e380474984cf1b4a027e1af82b280370154001808f007a00e418b80430a3a006c06e84a51eb2044c0cb8d9702fd01ae00d8019094a09ec0358d970016387c524805d072a0e1a001c003000b03dc4244003800a0154021851f000600ac01f81e111e601a4021800300aa00ac01f81e1003602f40608013083e23cc1b683ab08aa27cc3914069902236444cc4053883e0dda001c51f0086000c0f089088007001402a81ff00860a3407b848100a6000c2408c1b18462e3460780251b363ca435986ab0d5a304c34086c50e0e08b411584d508be028c050809f096a18145af836700d2307a029c1ff1dda014c5dd8cff19f2008c09881b70cda19ac364867f0e0e08b426a845f0146028404f84b9096a18145bc8cf106ce33f4034c4450b4e0e4419180690701014e776814f00a606dc00080231726125c33888f0829f31140a78bbc800b010c07b81f303c22124002414f892e053a002c05503fe03dc24083611dda30fc67a8497000a12aa1b0c0f70902000c60b43379e020e82135c46b1e2109a647b83290bf507ce07b84810a3e208448440ef8232029e3ee81c680d707cc27f8e1e80b724bc1c5893880ab03dc424804300aa006c007851f00b601ac01f80a71272364c5e082b0814f147c021806b10be031402d891d051a029c49983d104d5029e02180550a3e01ac02d801b01de029c31c893e814f15b4157406b8086147c01e806b04d222a444287e30fda0d0c0418d930552228c4c288b309e60e2c0c9860906fe291436183fb0c8a098c0534269808609a41548d9300d600f402d851f133e262c1a188111306258c4cc82eb87163b2a134c043007a147c035883300b60ab402180550c76006a035c03d00b6010c146851f077e09a415487e3102e01ac1358ee9096d09ae2ab80e51ab6390a134c3bf007a016c021828d0a3e09a445987e31122154c6c98843130a390c30486d10e2e15da134c3bf01ca01ac180895b13f2364c2ab884304d501ae0c6818f031621146c9883680b7010c02a801b051a147c0d1805b007a0a8c153883312b61f8c180818d031620da02dc04300aa006c0d1828d0a3e217c02d8933018a01ac180893e834707d40658d4280d703b42af806b051603940658d43126503160c6818f0cc624a2035c0ed001e0a34152855f04d224a4430828b0c2208ec72582e11241016e42f80ed001e016c0658d4312663de41e882691271016e14581f50abe3de202ac1e116d9010e28f806b00aa010c01e805b0fc6256c14f8cd71681016e07b804303ca074402d833719ad016e02180f703ca07440d1803d00aa01ac28f805b06ee0fac20f86ba80b7031402d8013008603dc0f281d1034600f402a806b0a3e0d9c1f58ce11cbe1aea062c05b0026010c01e837106da10b4670405b808600ec28e80191bc6002c02d4043818a0d0c02181c71b5a35140658b6d00d6147428f873d1afe00e400c81ef0016387a021c0c500aa01ac07b801b042a003c01f80ef0a3e224c2688cd7127e010c1ea86be818b0154035851d01ee147c062801b03ca003c00982eb1c9212841a488f316610bae28f889309a2335c7bc40c59bca0bac69780c516d90bae02a806b01ee147c1b082eb0e361c7449f829d12510bae6f2836116da))))) (q (q (q (ReplayFast.packedGroup 6 0x80c16a87ac840736a407f4181857612d207fc181036606c41428dd900fe06bc101878f0eda1e64085818901fe12d461482bb04160824119878d04461e4410f877481ff06cc0d882851bb203fa111c43300fe0c3c0d981af0c2237dc351869b02c20cbc378420380fe060410181b303620a146ec878f0eda1e64005810b031210cc19187471b421e44111879b0c2a3a92191c1b303620a146ec878f00fe0c3c0d681af04421dd43c8821f08d61e34191875e830306cc0d882851bb201fc18785170c323684198832d0e8e06043af878f0eda1e64041810b08661dd410f82a90f1a0c8e191879c8a2f06cc0d882851bb206b43c882d518b62f5400b801104ae037428b457b836606c41428dd90f1d0b1e20085ae858b16142c3858914821eca0b8c2c502e20b1a142c775050a1e7c2be81f9051a0a9c3c6875f01c60bbc72c818d096a15ec34f8257147515f67a287748af701fc0d681af03622f845ea82011795145e03f81af03622e6c5cb820117210a16142879089a306cc0d782a7072112d603f81b3035e06c462d8c79040230ca24dc88f0f7a063c3b2432f8a9e15f215fc62119a5085e0d981af042d0ade3c6879f0f3a039c3c74285850a11ec23783870a990a163ba82a903f311bc0fc421f836606bc1518285050617840b2832e842f0a941c8417183d2126a07fc78f05ce1db203fc78b02e201fc60e857b096a0e2c2d6875680ff1e2c03f8c1d0e8d01fe3c581b3035e06c477582170be217ac0b780ff05ba01fc3be82b70ef501fe3c5817100fe087c77585f101fe06c40d7821702ce247c15f87a90f463b543b087ab1ece1b8c35c889a857f1e2c0b8807f03663bac2f581b1035e085c0b782dd035a0afc3d68f45051a08cc61a8bf10eca3a8c65d8485092e12b46958f38857f06cc77585eb036206bc10b816f05ba059c2f18d7d1daa0a340d982bf056e1ee215fc1b31d461d8c15bc233001631f210fceeb0be203fc0d881af042e059c2f184d10f761e043d28d7d1daa0a343b38ea30f9101fe0b88193013610cc3c584d1035e06c4308821f0bba089c15b85171bee0afc77582170be213b403f80ff0b7a1e9215bc78b043e177411381b3036231f415b8c568bbb16b43cd421f8f1605c410f81b3035e06c4775891f042e17ac32587b6896b13440d781b1123e1f1a10fc611032613440d98227043e38546fb82bf0f5e04843e183ff07fa1dbc59e87ca857f0fec1138372843f0b7c10f878e82e312d43c584d10f8a1e142d687d509de10e40d981af0362307477582170eaa15ec2f885e30bd601fc0b7816701fe0b743d387b5061a16f43de83311daa0b7c3b487d70316181c185823318be0afc0b845bd861a06cc0d781b1044e183c0c88c7d18ae30b415c826f857609b41378d748b5b06bc0d8891e8b3f153c145459d810a361a2bdc4b50f1613442bd84d789ae1d522bdc4b50f1613442bbc38f071a1f1228ec3fb06e5145e5488e1509af0e243a742d58eda0b8c3c7421f836606c416a82d702de17ac10f44d1812e141410f44b58f163bac0d781b1042e059c2f184d6872b10041ca4121824212d2102c3d5040912fe24b8485095912de245848317d50c863028a51064112d60d981b10b3a0b72253c187030a1d3223fc60f0e2111ae15481e487d318441f444658abe117e30e858288ab157c144444d8c0611321f6c2a1031a35a21f4c6cb10950f9e0c78ed087bf186473343cb853e2f1a1d5c02716910e8e047817687432574372439f97be3cac642412f830e043409743958b0e18142d640b3804e122c79a80b28723157c14243878c3e0cb21c0c55f074509fe17a827e86ff066476a437b81ca0f4472d436183323b32191c23302e10c065c18f2b17390b9620f836e84ff34346f4427b8caa006a11ac5bd0b6e17ea117c3650ce5067e246809e82a7266c4ce814f92d6039c4b040a383120ffc6ee402f87da167a002c7870ef2088c3bf40038006028c002861b0a4612fc27b877506bd00160028b31000a00bc0018f550b863682002c0a3005e184c002800311e607ac29f848d0b66170c0a78da1066200fc0b3816b0022055404f414f8006028c00288f31afe023c0cf821c805f00140a78153005e35fa0cfc4bf057a202424680ef055500be001808f005d054e0a78b3081e7104c079414f8146001400183110c3e054c0cf814e845b0d1c78c8212829f3d54683802f029e363a0adc9411272217c499815b0931067e0cf800282a7000c0a9819f9a0e365a0a9c003033a028c30f8153045a0c44062819e845b17c42508349012238e20cfc003091a13aa0a9c00301460c4430f843f029f157424684eb018b12fc26085fa81470014001814f045a028c01c8a670c6a08bc3c38235018a0c440ce80b111da3b7c0cf81a302a5067e117814f014603146c9857a818b053c1178929056608bc0a78005127e028c42f80c505420c0449982351282000c26982150af611fc0cf83fb08a908d600280a3029e08bc01c822d046a04c60988b30846b217c062893f0f0e067430c8e6701623e0c1578edf0602068c499422f8006139c48580a31dca000c0058e6b120e214c0c785230bc2137c78980390eea1954180801b12061a0c1d98ede814708b40a78005007e00b411a800b0a4639ac3108ecf121607fc3fc8853120e0f5431480a3090a08bc0508b771a9a) (q (ReplayFast.packedGroup 6 0x42c11982bf02421e4a119c7c70f7e0e2c6c987d482171d1c055801708f611bc08587c707161f5410bccd31dd2185c2a6410b8f26042c00b87471cda048623d846f08f211d41c58db682170054008807d063203fc18382fd002a11e4090836309ce3932055c01709ae02ac3a7810b1c8a1d6a085c07f09e214243008d930466364c0d981b11cc2334c45c87430bbe058c08582dd0e9502ae03f84f1023608941c68e450f9618040558d930f7502ae07f82df1a121a6c72287cb01563ba43e440ab836606bc0d88cd3117217842ef816302ca0a2c16e87a51e2a1eba00bc747042e02ac00b42718806020c11284b081571e4c03f82250106064c44d86c30c8a02aa10bc799042e39843b64217842e1d1a10fc3d30aa60a7c5e8410b821601fc045843901fe0b7c0d981af094e1d3419286a30d362a9c33b8ef101be083c2a7827105161d2210bc217002e087c15b87991c621e4215bc18500fe089409180ff05be0c643078d0906061e4c3cc842506e5087e10f81b303621e643cf8d8902c6115a10fc5a1042f048c07f83071b261e6200bc747002e085c2bb821f0f321db415b80ff05be01fc1ff87910442385210fc5770f32085c00b876d043e0ade3c781210f2d087e07f878f05ee3af43cf4017842e15dc00b87750e8e01fc18781b3035a06bc04182210eda1e4c3cc8791030a042c21c846b0f3a1d7c3048f671616087a00bc5770f32085c07f82b505fa1dd43b68017035a06bc008846b0f3a03743af80d507aa2e8210bc0ff0afa0bec3cf857d0af615dc3a3879901fe0bec17a81b3035a06bc10b87af077e1ec40fa87a1058a0adc2aa87b908d61df21dfc475077e0d2215bc07f09e6180c0c98433061e1bc431f8d4a842f1e4c2c48603086601fc18781b3035a06bc279859f0dea085c3ca81f5056e11ac3ba421788f611bc23c84750aa6155c7c382170f19167e0c986431a9515f62bd85770e8e1e443cc807f01fe0b7c6fb86a30c861b822bdc07f0af61d1c11087908af71e6c07f81ad035e066417a82fb0c461dd46be846b05460ada2bbc2bf0f35135e2bb84d681b30eb406c83bc8837106c039835b06dd145e300829d0b5639a47a445079d56051225ac113028910561d28cbd082a141a044c10d1bfa022406844b1871e064c6f344af871a1ff222ec40b08b2059465e4449896211742574435893a3462213c29d13aa3bca20ec039084e02c21d3c07f03fe06cc0d7847503620e9a207c18d12210e9e14183a702da17a416e43f7836606bc3e0439585e20e52117c091045d0fce21f8f1a878f06541e340878c16021a11fc47b047d0e46308884a84eb065413a432f832235a2191c43b07ed0c7e02888f685cf046c53642e382362c6216ac11b166d0aee08d8b028573046c54c429782362cca142c1ff00fe378a13bc5ff1c350276173809c84df10047c4426d853e2532080c293020103f60c480fc810f0a84043423f8ac608fa111c60507e5080e17986b6832f180c75f418189121b620b0c183107105267008f7c81ff05242bd816101fe0a1403f830f036606bc21784e7040606047488435021e065c3a3808303260c8c111806104de1e4c279838b1d2e198431f80df0cee1a3c145852b1ada09b43c6426f829234f41424223850a03fc21784490291065e14281490c2a03fc2738d7b085e005423c8e2f00f234ea0a4c22301fe01e407f8223032e0a14137841d029109be137822301fe005423c8e2f06c509be07f8285085e0dba111c0ff050a368c111423380fe08cc11082250f7d08ce4c3807e8447058425a857b00fe0c3c0d981af03621d1c3cd8791010613c411281910c1e38946298c2915ae1a6c15c82bb0c5e09bc37880df0b3e1e3210fc7950dde07d4312878c841702443394209836606bc07180e50ef607d43c14203850a185407f84e71af61e5a0c0c0ff1cda1e620b0c0ff050a368c3c882e10af503fe3b681610e8e03fc703828482c303fc6d481b303620a146ec878f03021e44101810d086a01fc110818501060c3c105862f02c2082434d86790d2a1e34684831f1ada173c133852a841706cc0d7820b0f1a07d43ca80e50ebd082e071875e8303060407f82850f2e139c105420980fe0884041830f036606bc317869b1a120c7c305828d07221e720c0c07f0f220884101818501060a1407f81b30362376418781af043e07d413b81810f6e1f440858437041218bc34d8222841306cc0d781f50fa203943b54181836601fc110818501060a140d88dd9061e183c712869b041219dc6d381810c5e042c20787b2830301fc27881b3035e07d418780df0516153c3788181036606c41428dd9046509de0d981af043e07d403f87910442080c0c28083050a06c46ec830f086a04343cd84f10c1e3894351869b02c2037c145854f0de2162c119c7b101ca1d8a111cd09063e182c14683910fb5087e03f87910442080c0c28083036606c41428dd9061e06bc10f8223086a043411987b70f521f6c2c5860b052e155468486a304ee05841368c288467043421a807f0442061404181b303620a146ec830f1c4a1a8c0b082330f42038c3b1423380fe08842788e250d3619dc2958da70d1e183c21a8083061e35b4137878c84471e5c142840f01fd087e2a382848417185c73b420980fe088456b4203840608241718790841306cc0d882851bb2) (ReplayFast.packedGroup 6 0x15640be440f89063c7a204c48318e102c60ce80b08703186c6da838103020772202cf41091a15621f8c4e50e590f9e2df8d06877f05a40bd80b08737281414a89f0867f01c400c43359aee0d8a187c4cb06c50c2e17d8c830607097c5cc42fb84b2093c63c411d823a0be608c801885e318b422442d7998e03e45db42c994c60b5a162cf671ae6352215bc3a507e107be0f7811d1ce234b2134c3890fd508ce015823284a313e43398d2f1f1d091e0c3829b045109162ae8582834715a40788ce50346006476f811d02d500260048434846b002412242338012149204cc0090131031600480c4842f002411a41cb801209a2021c0090085055600481548383002432c41bd801236fa0dcc0091c0906b60048abc8357002429b41a7801235ba0d2c0091cc906060048dc682ff002439b417d801216320bcc0091ad505ce0048d3082e300242fd416b801205fa0a1c5c3060d042600481af0b6616e42708dce81af1114202833a81670bc463a40a3871e24b2040c10d014500d643a8ecb12c500260b88035037a1714059810901ae00240408173152a009424183410d5618b46cb846902f9035e0b5810901ae3dd45444109821211a46cb41099e5605ac577810914a605c401a81bd0012121404085c50cba15b40d3410f891a08ca084c035037a0d9c08481b500121204040810f165a2c5c58d850f09561bf4383892b15b5043e087833f001202040da8171006a06f40a18109090217141b380b315861aac316830509560b240c082b70371043e0048081036a00d40de8109090202cc01183bb02d6043c57d8af108120d020b8c035037a05e40d2825f02e106960bc8f2b161d05e6004808102e605ac01a81bd151202cc54a802509060d04355862d1b2e11a40bc8aab0b8205f632e856d095905e60b98009152a120c059802506822a6c3568707042e3bfa0b9cf7501af035c0b98a8d1e562bfa0b9c0d702d62ba429a85f302f20cfc0e18289048e003c0e0416b82d609540594171877610c20b5c23101ae02cc0b58afd1eea16920b5c0b302d6035c12b8a8d092200d40de85c50bca17cc2c1854d08e6365a0b5c0b304ae00247ba8035037a17140408d97152a11a4239802509060d042a686ab0ada1bea059c0b30861042601a836b0379035e19f828d0be605e40e182890bca05ac2c186d4816b00ac1e140b3806a0eec0de403582f210ec21f85f3021202cc05a8a75058a0cfc0e18289006a0a4414f89f513ee0f440e54035816a04242f98179067e070c1448d15019e00d41628a7502fa10ec21f816b02e62a345278b07095206a401e8e2c816b02d421880b301f2035c0d68aa081af10c412e80b5886204241fd843f087a0ef41da8f53001e2ba40e08257151902ce08480d7016a00240598485004618cc57f40b381ae04242f98179067e070c1448009016a12140d28081086200d41dc8d15149e2bfc5828ae9066a2a3c059852d0d5218ac58040d7821217cc0bc833f03860a2400480b50102035c2188d1502e215c41278aef004e2c9a06bc25d016b03dc54a80b5004a0e6c004848305f20cea05ac00909060d04355862d05f629d419f80b501ae2aec1fd83bd1ea62bd206bca7502120fec21f843d03562ba205ac39b0012120c1a086b30c92042405a80d704a204a45308a4e85f70024241834105f3042454686ab0c5a002419f8abb15410b1608485e50be6160a0d6c3fb087a110453081ac839704240be817902d605cc5838aa11a2a05c20cac07916ad05c61278af4821304240e1833e821f2bbc12b8a6a81bb00ac06e41098bee002453881710ada072c0ca84bf0dfe1ac4549810f086200d40848a530a7604fc1628462821f12fc37f86b115260fec06783bd04ae043a0cac1710ada0024040819505f1072e0b8856d00120204538819503960be654a82c789062a1a0e5c009090a12fc37f86fd0d621c1c5498b0f03962cb412f81088397169c69984d9039505c60ca843b087e05640b842c5965a144456d42b78a1e2b9a119c4c50b8613aa0e5cb1703962b2a10bc4b909762a5c0e58a80830306047958aca830308047958b2d0d9e060456041b996363cac54d419583c606520d6c49506ee003474f41ab9be60ef20cac3fb087a11040dd81b90062367a0b8cb1d1e562a82090c195079e154c213411b81ca0f9a087cf5315dd042e014803e81832db406040fb871e1a32055c10d058d02961e98f80802301fc008810b0e8e08943cd408989f2148a008c011035a00de5f28f2b1935005e2008088802311ec2378217002e02ac3cd812101fe0b7c03f846f08f23d14146801109a20aa424d803701060e3c3b487a70f7a038c3078d090d3e1a8c10d864301f6029406a80610ee2151c2758f70806f005c07f82df0eaa1d043a4874d01c6103c1e883430ea1004607f847b08de36bc2a685c500221d543ac81ab0e82143c1ea8cac802301fc278811b002e03fc16f830f035a020c1c7873f0fae1da4303818b06da0ddc240835300c200443e980a50f6a18fc2c5810f0cee1a3c378862f041e00dc0b841ab80fe13c408d801701fe0b7c18781b3035e1d543ac860d06da0ddc1a9875300221d2c2c5830b0e9207d43a88553079e06aa008c0ff002a004417c807c8243042c3c38745071e1e12085c017015713e465f80ff08f611bc6d78ec50a99005e00b80ab0e8e))) (q (ReplayFast.packedGroup 6 0x6410581b904260c5400d821702a20dda109c3b104250a2e10582b30556006c276828b061f0d5400882e5868a0d7a145c05b0c3a114c20681b9861e27cc0dc425184a200940108b4c845f0edc066415187ee157c18a84c3091a08b4117828b0a6a3a6451c8009066a0542117c4a51bca3a641c181bc842f20f41a483ef0011082e10587f705c9082e1b8836f0a4e0b9431a820b045e02441a284fd057a02c415583f706bd082e1b782e50a4e082c1df801b0b360d24404846908e2085c27540b981720ebc1c485a68b370dbc31a83b70425082e2f8820b03d505f62a2817c8a4f000c6a3836f06e20b9450886350a4d068e0d181b303e9149e0d4842b0b6227fa172c02d00060b92134c7ed04d21fa2016c02d007d132626684c908810b9617280370036016c1a1806d80da2842137c0d504dd141e00d805a80d71604035401f804e007a25cc3150971029630780a483b7009c0ed44f7991e321c274c50f191912be010859e803f007c0118b5287e3155407188be83af25ec4cf887503ae262a1d7c85912320a5449140058b5a001219ac61306690c8e23684ea85d719cc0f542b187e20f02051ce9906dd016e3fd805b0ff612bc051427b9b720872128cb6b003a2e720edc02116a9075e30580a4811f3bd40eb808f03b50306007803e80ff1aec4cf407597462fac12b8c8080d715fc062835e8037022c27680110a3e139427384df108e119c03580c106ca01d470484fb00fe0c8c69c8e6b02de059c0ba803f0bae003c4498507003501d604580110be6022c28f80c106ca137c27384e509da00441288e6b09ee13e469a807502c63bbc743425180d6247c13d85090caa0acc2cd40c180d6119c423851f09be139404584ed0182382412884fb00fe0c8c69c8e6b02ea175c48588530ff2241c48082eb11f5030604580110be6030213dc08b001639ac76740c181821424045851f00d6247c13d8e6b09f200442728623023e20241578d7d02ca16c213dcecf0562149a060c06b123e147c272827b0c4639ac27c84f70182202213dc36f083e01ac48f808b1d9e147c7a784df09ca142429880ef035101ae28f808b0022374413d83af068a01aa09dcf0702750426274810882370f4408d40a58542029204fc5ad013d067e2d6819e87cb182c1f240d9882e03622ccc1891a6d0ade2cc82b683df024c0f740eb8b7e03aa2e3c38d1c2116fe04580108b5b3074008458b807600f4008801887b7070c2df43af8a3e09ec04584ed1a6a022c00884a51bca071c1d780ea84f70dbc1ed85230c3639ac24a851f09ce10b413d453199562f9c64e8179185d149e449859a89db003401f44dd973a2f8c12b8c7a89532f7c5cc825718ed0d8e1b8836308260dda20cc18308310a1e14387ef13dd0a0e2c581af050510e636b843887e306a47b983cc818f031c0b5433993c226a44ef80e713610b262ff8574854b345c1e6420f9e4a31220afc6150a46057c28f408b9ca2022a0afc4f709ba170c07f408b807a147c269890d041e242c045853111fe214c0c685c702bd083e04585ac83d33a840f24181895205c2045c08b03d20784311808b1be2070c52381d9108e06020f4c08b03c207a2106cf951bc907a604582b31bf22db20f3c5cf1cc625fa045c51f09ce17dc045803d03cd057e177815e83cf214c485890d0566188c323877504560f8445a408b8a3e0a941538f4f09ce377c47c861b0a4613e4480808b001613b442987770eea1dcc47f856d0a3e211c284890d1cb20bbc34d8677041e08340f383f10a4e0b242f68be1192e23f4242849703d20ce22fbc03d055e1dd42f9c61b0a46135e27b84d6866b15642d9817080eb0cd423e406f80de01d400c45e5860e320a2eec59102e117262f585c88b9f0bbc17688ce83470c540d145c787aa3b9448344d5890e24d426a45bf948e06022dec31513de00640b580c7051516b630d84670b05169e42e8927052a246a2b1c563124d169649b886307a224f22cfc02516950f6e27d83da8b372da46468c850d9a309a2cbcbe5173e09746434179804e1a82060c569018205e467244e38c2a138c08f458f804a2e0a2c6c467050d162e23c82868b1304941b7405980b23c9a2bec479051515ee08a82fe8aef066454243b38766296a2b1c85707a224920e5c31100a21ca40e54557910624144ef41339b0a04ca29dc65f14d2069229bc59705b90e060f28f410bea0e02296c5c3091a149606284ea859b0b340dc4503891a09ac27544ff8c3e091227ac4e909c211e2279c11902d6030c16e42f9833a0c44056807700e201e417c816a89af13d41af441981aa10621abc3570ce508160c7820486270c4c6a144d188560dda265c1bd1b650be617c8304897f139c20844b988f205c2166c5e9059a0a1a164c2ff047a0b2224cc403093101fe27d81ff00fe0c5c30d855902e112c624684ab8982165c23e44a98d26159423e44a79972095c5de443993d610e4507449b831e1f9a24ac6210a45090612082dd0b3611f223cc5670ac611f2235c1ff00fe140c27f835e88c7132c0b844578a9611f2220c57f0b0205c20fbc1f7043110fe262847c887b171c183443b8b1e2ee221cc299112d013e027807c886b123c05b4425884a13aa1c9c11902d50cf60b78167028d04ee028813b00c9069e22283930d8e0cf209dc13b034d10c617886aa884b) (q (ReplayFast.packedGroup 6 0x7dc5ab4107898a041c73741cb901e26641138978838f203c1138998815b063c05641c583a208520e0c2251059042e2f0810a837712ac16d41a98baa1c4a0bdc17b0bf219ca00bc399002d069e1e9855301ca18c41e441a5892e0b1a04ac019012a0d5a0d1cca11e562faa0cecbbb04ae32da0bfc03d000505e6415883a82b7155c0bc815b110d05e62ab8905129105ce799810482d704147958a8282b70f3c1ea887e82a31cd4135857d055905362358131850a34b2095cbe91e56327a093cd15029a0ef2092c26911420e344574095812a0062017c5b70a7200ba08cc05f1a2d042e2f485f10bea0602064c9bf053e21ea058c0b105220a7c4b240c783820192061c00b0a4103064268295117902ee30183a1089902e646487f10716230a058c867052621da057c3ad147d02b60c981890fbd029e2a18456814b2fcc7958cc2801305c4004856a811f138423e4079831a284a03bc3d50fc101d6413867503762fda038cee1029a0b62037ca13064e1cc451e406d88ee0c8a021c9bb1b0d00fe2dc85b3097100561a28ed2800b09a41c7831c8007000c00a80b1000a02bc0378311011e2f04056803f005201c403c8d610c3e0cc4018828d0622022c036857f0a92151c0e58525060a1dd4240856d003203040d2863b023201d41de824107f6124c0ad84ad0dfe1ac419d804280df02c401f806f0116049c598406f81620054030807700de023c77c8ad315aa351c1278a42811f02b4057810a80df01bc03b8015006200140588bc1015a02bc04582bd0b2e01c400a80290062018429480ff003214ec1de83670ce60d3a03bc0050162005405680af007e00a4155855f00f201c42de81b1036603fc1fb82fd060e05b46c4406f817202c2021cca30a1e326a01fc005002a00a401f80ad015e3bd40148dad16da010c13e80ed057a1072021cb6d035e07040b580190232032405340058162010c00282af1cce178c2ef801507f20f7c18880ad015e02e418281f904d6035c6c08237018612f427940058162022c03780050caa005405680af00860abc01481311662002c77a808f1b021074524846908e211cc25181a5018207ec152811900ee1bdc2a640778262360416f831f03ae05fc1f38cd680df195400a80b100860abc56a80ad015e00a40188bdf00ee320c0378233060501be07f8ad5022601bc0b580bb01820c2a03bc043055e195400a803117be02c46438c85191a01e41838dad184e05e428785c3191d010e00180c7002a00a405880431cce0f7c1fc85e10fde0be2021c015015a0c540148043035e03fc1d382df014a0bf2021c0150caa00c45ef80ad015e0c54014804304662e6403b825f190501de18a8015015a02bc014804305fa01c403b83930031031e18a8015016202bc05680c7021705cc119813f01fe01ba063c0b1051a031c0d7846f036611ec0fa87890eba08243c1854d0aa6381c45f8784818f005415980b1015a02bc18a8029018e368419885e10bc6030c00980ed0b7a05ac08c810b04d607ea085cd2d03b2035e2348dea818f005401882b3016202bc05680c70052004c030853b05f210ac1de40c78162030e00a8029067d030606180c6817301e400a40a58116085402187890f0e1d743c180a50efd02c6085801480db11ac11b405b89920d7a029ccd517ee3d1c6644041891a03142d984ea807313d42d9800b02e100b63fa826e802b000c6a38015006d006e2e18e22802b000c00d80151b26082c1a18385016200b4036401b802a364c0d140158006014c00a8343118e026c105801b1a8e0d541a2835f036228dc1e0401b8082014c00a8343118e00e400d86551912323c27488428083000c10584c31e9e014c00a83bf06f2026c01c801b00821234275848d0b8614fc07f88ad0669010632a8c89190a076c1b281a71915005600180530c6a026c01c820b003603045e080151a8e01041bb83b7038e02e2020cc85191e01040ed81c4808332145b480210081005602980c1178218d404d80390416006c02d81eb002a379405cc4550171005624684c3045a005465e8d3480b7322402d8c848183014c04d8039041619546448c8516d2008402d8c8f1b361acc31e8c8516d2008404d804180ce3c3c0208c51099e0d8a02dcb6900423d3c5ef848b15261acc357863d0dbe016c7878c5080b704941b283dd1916111406b84070b42048c09585e480af3cac26e405380b6006c0298003005a00e41058345068600fc01580571dd219546468bdf191e2e64287825f03ad015e00880570caa06a4644405b8416014c1b2835301820d0c01f802b0769014e105801b007e00ac0a8805300b505461b2805b08a6391430e848d0c99023630c85dc8073082c0a881fd0072187c0ce80b1011a0c4400d863514ce23b40f585470a92084c27583628427131c23141fd82a2364c2838039061e082a01cc0030071068e00d834e80730abc0a880391b26082c1a18385035202c464e802d141900e66c9801b00b636940ce80b1011a00e431a809b04162db40d1834908d211d42508edd0376006411d81fd05610546001828b0c6a0acc0a8820b05560d541fb82e482a30acc1458bc1055618d41fb803901360a3418a820b1eea16040a88013011a0d6c1ae805d00860f0406e81b90ac6151c1af83b50b4a00241fd82ef0b0a0c820dcc34706bd054631a83f70072) (ReplayFast.packedGroup 6 0x5d402681f9018d05ce019806102e507563108df083731f841488802835b01b4683848d03610326064829d0536221a0d5cf6707aa1c22035c06b00310686305857480b31cac02c814482fb083c1cf413783ca000a081cab51d1e1362075c2611a9103060e18a47035e05f2041c083109902e60e188f28107020c45a81a1119a0304153855f01723ae40d540b9834223340608137119202e4465830b0fe20e3c08183d10e1e23144608eb5044e079c7608e14818306844668137119202e4465830b0fe20e3c081876d117a06b4460822701821c9c07583e8835b22d40d088cd026e232405c88cb06161fc41c7818f0106187c1548245118a0f4462786e70d1206ac76a8167043a070c1488278835704dc464818f0172232c18587f1071e313c3748d1b117607ac15841a1826e232405c88cb06161fc41c78253026e232445a80b911960c2c3f8838f1ece1bbc35283ed11821ba468d818f034103ae1e88ec1118a0adc0dc40b9810602e465f88cc817304dc05c88c901d6173446240eb81d604dc05c88c1026e232408181e71d5103ae09b80b901060c443118137119222d413a8ecb117a351410a81ab03aa03ac2084103916a04dc464810307aa151c46641038206151c4668083035a230409b88c9097e3d9c3748d1b04ea18640c78ecb1cce22f43f881a18e2a06820d6c1030a8e233414d8137119218441c883e91cea1b9c15f88c5035a040445e41ad8632020c2b4864f035a07641d1812a857f0e4437386110aa60f2a081c03d02050a96373868907c5068645d81eb1b91040e3f88137020623220b4c18d07a6154c1508a8a826f04dc46280831b26230418587f1054a05a41e98495034226aa152cd9311820a3415080c108ca23320b4cee9119904de6c9813711960a9446680830c3a15740b4831702e2151c46786010b0a2f043f883431186062c46081a1116a0e74060832f0a3a1a1a0b4c13711960a944668bc10fe20d0c461838d0aba07ac6c988c10c1e117c146859c826f0a94466876d0106157430e8f4108b638ac28d813702d21104017834709610a9615282bf11950a961528d9311820a8403c818d0c0e1fdc20f83430fe20dcc46142a5810612546c981a191962304113830b0fe1020e4268d051192020c15288cd08d6232c466830b0fe20b2c46288bb060636742a38ec1056e0682181c00b0dd2346c15842a5810623343b684d68107232400583d50106232c27c82a51185020e18587f1071e0c0c041430b807a22d2165c3d10595020e426818b1186141445d8083001619047b343038016064c6a58d1b0dd23d9c42642cb8c1a002c6aa86e91a360ac445d8505069a230a158c38f031e3722152c08b0fe218241a64103871e232c05cc84d011602e43f888c905620a9427c808b0fe2064c73588c1068623141e880e51bc21b9c10d86d302060f24630828d0a9e3d0446642b189f2026c71e8ce0854b0fec7538ec109ce134213ac2a3109a094e76588bc84a3007c25742418bc6172206dc0db077901c617a8070846f0d2c2e3421183c2000a0ebc40b074a117422c85e91abd073e108813a83771824306899e81d325e40748998834b27bc15640ed9a0e02dc076417b893a27f20a9ceaf12f504ae09588c082a3125c0e741358596324a06bc0d70a22237a095c135119503b607f81ba808317a42ef804081bb3b0411b40d798422f1412b8cc0819b09d4066408f84ea023c0c58834811f09d406688968073180c2284009891a035c01c8009011e15b42ae85810a8e14945238105034a2b82047c48d0072002400885030a860d1c04740d78072002400181e100220d1c06b82a90aba16040eb84b1061d035e246800900160d1c01c80110a0616e41f9808e808f12dc5f18485194100e6004800303c2004401c85f3091a0ab40788f950482054201cc011000600ec004846700d607840f185090072011c1a3831105460aa43118d93018a029c27285310346035c1dd80dd0256245c222815281af197432684dd06d63cac12886a1179101ae00983a90549011e6538c2d19362f9424b84b7075500e6001800b03c200241a38e6b197e0ab46a181f50a7a03aa004c06b0a8e01ac722800303c6150c18585b30b7200440058159008e00e4004406b8022035c076806d1a0e0d2474c817b00d503b630d830281af140c001803b03c200441588253091a035c1568151069203b404a431d80d200da0bbc00b02ee2d5a183c30710250c3e0058b57062e05c2185c1591421090e1218866860f1f644cf414f829e266a159c5d3056503360c9849a80fb004400c80cd00f90c0e129852282ab159c0aa42f991622142172c88d11290b6e20988dc85b31c042ac8154858f0f6c0ee42b38bfe16a2158c2531cd50abe2ac858285573004659824f1989033608980cc842f085c1cd4205853e081213dc5ad04f50a4e17a8e84805f130401740af882e02ba046c311011906c60d8843e85170044045879a84fb11b41d9426f85de145a134c48d0f990906271851e846f26744c88401119107f60fe8878845b25fc6ff89a0842f0a844f4416d865a0cac2f18ee280d301a473d880f071a2602056c0ad127504660b68175023107de10e81f702de1bda105c09506910826683806d013d07f64d189671d9626720fcc0db1af107ae45d82251195076646088c911960f1c3f841d78016)))) (q (q (ReplayFast.packedGroup 6 0x1d40f2867506a1014e0ef8052800b001409241558816075a0a5c8750fc2219428c8872826f1fdc00480c5818a3a8409b40c59c8a03140368cd30c3a27fa062c48d0fee0044233849508b618840ea80c51bae19440b28535050504f616981fa82732ea45d38139175614545cc413982722eb40018f2b170e077c0a58baa827304f45a78ab9027104f609e817f1732147c68e414b974e143c5c78497029610245a7414b971e125c5d3850f17322bac38186fd03fe08043838b9504ae2b0209ecba71d4204e67958b86822b066408a407d875a01f2085c38b02e5041e083828d0aee083a083c08b002217ca018c0390c0600c2082c28f10cd03ee0c1829f1c25003e03d8073001d03e60c88f2e801f003c00c40ef8172200a04ac08b0022025202ac0550d35032e40988030172203a054c1e71c7e25c204cc05119c100a601485c302fe02642e288ef0a96049c00a85b5000608ec2c580b5077a0dd41ae88dd01de37ca014c5c302fe171404c812700520dd204cc0150ae617140d9886d06d900a62dd85b503660f6c140802881233cac5f6403f92ea25e44be880701f625ea00ac003002a17042e1803f0066088a01fc01502fe368c01f80990122002407c4091815200fc00a85c30b8205fc6d18429067a139c0ca8091063902a600a85c30b8205fc00880a9012607e419e40a9807e02640bf80111dce34b201fc17f002a17042e18d11015200fc6d180ca82070b1c0f240cb819603e62738547049a05f2065c0110afe13d415640a98a8600542d985b902e203142e185c1029600fc6e28f4d1a2612340bf80111b4611f424f81e51dba3bf201fc0150b861704689814b091a05fc00884c5015214d468a81b1007e11e424f810a815300542e185b30b7205fc0088b3d020e02a477381708153131424685f10a5e04140d84099802a12342d985b902fe00446d18e3b040e131416c8b3d0a6a06c40e9815511d101de07c86f280ab03e4317402781f21bc200ac015004e0152037c89b130101567b88a611421009e2a38da308520e5c21480990a8e01fc6d1820f002a05fc047806f0d46190c3608027101e01540348981010a13bc1be80a906960184726405588520d0c0ac40278a8e10a46d1820f013200540bf807f00aa0f5441f802680ab1f841c78027806e078c64340158132151c0bf8da308520fac00a807f004e089c03b81c6802b05fc04c8da316ae150c2a580110852009c02a8069002a34ba02ac42902fe071c6d1854707d61cc41078b570a96023c008868d08a239d437382e10e320f9402a83c712da262c4b18dc503e21c9202ac5470a9605fc6d1880b100620146e281f1068e0152013cda30a8e083c04c817f07d62d5c21780270852023c4bc880712f621ac1c78ecb0d1a25644ba8d4302ee07440fa83b90196086407a833c8133009c76240298426029a013c17f0022009c28084fd014d009e0148a610a8e009c0058da302f900a6013800b0bd6178c0bf80111b46168409180f703ca0f6c21782cf16721204014820f0a7e057c2a28db91b060dd2014cc85191e31445b481db0205009e217817f00223b9c2a58215004e05ec1ba4027885e05fc0088ee7048204f40bf81391b4600a404c8efd00220a9c0d240238046163c5f14023804e008c5ce4223891e36c40a541a580e60692085c0090511030e15b810a817318243f083d5031e038c14c85550172030c3738223102a368c7208082844724ec1fd82650b320ff4041880d00e2039c40240c38c120f5408040b9900e088c40a860907aa040434f86e71a920e4405c861509ce030a111c55507aa088a05cc44310222d5c03480b9087503e607c829684a712547a840f984a60a1c15c82d51eea0ac407c82ba8563094c1718025086e10cc1eb83d8850f0b8c7a382d484a70b8c17382d51e8e0a1a0ebc1d70bc2094a143c0330571094e2ef8252822b045417a814684fb0e64504424d801634b45ab410583a6093202dc10500b50106082804084270414109427b820a14b20c0c105030109e608284ca84eb04142204261820a1092119c105046508d608282348133041404c40c5820a03120dec105037905c6082817084a732f41d286dc849b375413d4109820a0422059c403016504ce2ae8cbc81fb035420182f301fa16640508132801f003c11d8286806337ec2d54007975e05fc1268bb5000e2ecc5d8850f00622d4413081df173602841294031806209867958b888063001c0ef8030800f2e6c1268bb5176614445c8848704c22e5c5a286f91a52348c003426197662e6c5c88497049a2ed42888487168a102435086f90dfa2d440008d230e0e23c456081ff04af12cc25e424d975e3cac7508b88842f05fc00441eb84b2093412d8b84830b161c4ee8eda82e7085c17288a482d706143fa82f8820b07ac0828173149504160f581050042095c523816b15aa125c18a8311111615b4593416b9eea07ac0b5417382e6298453441eb82fe07ac2f383110bea17bc1874257820a095c0198f2b1549095e07b8aa514ee3be412b8af684a7147c3ff423999062f8417d825d1e9a2e6a063c4770471024604880c6819b0bdc2ca408f811e110c066402d85e600b2037cd7100dd08e623d827c807f123401f42158116004430a8543047106160c18185030e1f9a0f5c5e70bf2148a0ecc14b0105031e008817302ce) (q (ReplayFast.packedGroup 6 0x10a40418963000602344bd88e305ee21d44cf896d013a381c408408d80322664042842906320bf42c9831900aa0ab40058274810b023404280550032266475982ac811b021400c87391331021600c8999084621d44d08083010a00644cc800311c6267c20c8eb6810b020c4b1805510ea038c4d0828d12f6034434f821b048d015643a896301c600644cc833312f60a5401f8083061a0234408805300aa262c1e98ee9133d01560c38e4502aa0d0c4d0899313060344086808500a9023600c87f7133100fe00c8e611331006643a801912f60a6c0674019807e023404180151342000c145837f1b7a06646ca899f05be177c10283fd13263bbc16d80af153a006201fc08d0106110c001828d019e25ec1bf82a3007e267a046c08d02fe2042046c8750886000c046807f07a2262c2ae80c50a8e2684301840314f2044437785830d4a187c4bd829b0b95023604d8403134202344bd810b019d023604d84031342151c04d83ff13260a2c20189a1001602342a580c3131603540c4899f03760a7c589409b8006037c16f80e512f6026c08883868137037c072897b0136048c001899f037602b437380fd054604044b140fd85be388c17989a081f70a7c4cf40e58636033a06fc09b0006002c07d80df01c603944b1898b01fa0444125839d0c762d5c30f8387059a383a07ec0fb02ae026c091899f015a1b9432985ae81f7026c09180fd133e02b4373821b01f503f62a380fd1341044614682a9007a25ea085c29d01b7151c4cf40cf888600f418c80cf0106036c00684031342151c029844300fd036e18c80d782fe2d5a067c01513420ff44c9844305160f845ab800d10ea031c4cf80531b6a0f44520898a818f110c35d8052817302ec041403d817200f44c583d110e903160bf80c0807b000c01e80c481733a2405c8d56818b110c0608c75013202f617780bb802a268205cce89002a0262059c09912f502ae2098f3681470b7c6d0409f82fe1fe2039c073027e03fc0fc406b80d6056204cc2ed010500d61518034812b05fc04f408f80c2033a03ec2f3015501ee27c809480ef156c2c140758ac2031a014c0290cb900b6091802c80e337e41c0406f8a920aba031c7e5021610e202ec06d1a0e028a015c48300e9002602e8d0700da2d5c07f80091612067a004ce8300ba341c03680ff03ce00ac05e80bf00120eec13480c501ba0aaa015c05d1a0e01b45ab802b050a067a02ec4e1002a2d5c001800b005603fc1e181f703a6029a02dc2c316ae002c1ea8252807300e45ab405985e607f2028c307006a382c077822510ca007e7658942803b094400f8b59003a2e2a018cdb502e10036001803905460aa4146809900b607f401a8031133621dc006808300c63af4101896f132a15040ac400d80060aa40bf82a3001616b40cc842d00de0144006805d001201ec0898019028e0ca411a827904d6035c02c83fd1a5a26540ba807c80bb04442c5400d8b5a003452484b480a3002c0bf85ad161207e46968051001201741ba406f8b5a0bd40f781f9022900c601a81fd00de219c4b083d5031e06ac1158eb10a22020c2e9803101760ba41fd83fd12ae01c44af406f83fa00d4300817f061a1554047880f029e21cc05986bd00de1a1438b82c917a214340ac80770b0e15044c8406f90e605fc4078ec7038623cc03740b381c6062c10d868918b208c413f82290105023e05c81930d1a1554186860101ce3b2c434886f011e1b9c3718719059214442868197004e020c2c285870491023e2278edb14f20fec4388071010500d64cc8035133d016e0bf8069042223ca01fc99910ea0fc44b1403982fe000c01c806903c223ca01cc17f013e023c0e5828d0b5a02cc01c803f044e39d436d8c7507a21a8c1fd809913161bac1168edb14f2264c06d8082807f02cc0bf803f07d6027c04781cb051a16b44bd8099045a016c4ba8343024225cc041808509de100c4c4412186860d1c4b9808509de26241fe897714fe0d7a02dc60d06f500e6059817f000600fc1f5809f054e048404781cb051a04944bd860d013208b402d897507a2046c152803880b7000c005805b068604cc4b98977010a13bc34b405b8b5a05d410e8d2d03a6016a092c17f05de0492059c17f100e02cc17682ef0106005411640b382fe201c04f81cb051a16b473a8c7507a20fec4058099045a02cc1fe8083101a036e08b83a501b603ca01fc17f007e049604c822c82430494401403f8ada1684313817f051a024c01f40c1868601a2049c17f0006002c156817703a219ec2b48093043205c4266813c807f15b40e5803f0242202c113898a807f201c0c9803e813f3b2443a40998016027c10c817f0012134400a8098813f027c001800b03a2074c156857f0181027e30c8003001606f40a885c3091a0cc40f9816703a6027a0a8c00b0c32054410881f282a3171417b801502fe05446e0809906e905460058211043104a640987e11022203c1368802824b25641138962819f033c1fd812903b100de1788704800300045cf8c9b004a32946538483006e12447a58c8700ea15446164001806e32946538d1f190e06fc0ef8c2d19362aec37c8d23024a00040a8826504ce345463e4125994a00dc68f8c87037e077c6168ca719362aec37f86b1024a366c65441259d0600da03ac1c91d5a0f62029c07500a6) (ReplayFast.packedGroup 6 0x4dc034404f992e0134675848f1eea05fc261836906ca2dc46748013011e13ac04d8006809b325c023c01d09a604d400c40459e56300a00ec51f00273a8423384df09ca022c0088217003a01140f2803b094a11f4023823f002601ec106404789be13940458011094a11f478484fb008e12940e78a4900ea0522023c01b042e137c0458011080a04dc023810700a613ec045801100d60564009841b068610b42c48130808f004410b888b00a6112c0354045803a022c6e8401d8006137c272808b0022085c0f2803b094a04dc202801b08fa007402280010176041c0278ce10ae6136c026807b1c060d24031808d06250116233808b0022002c107805300b62924035401d89be13940458011042e0794252847d00361014273801d008a083c0294045826e085c02d815903a216c429a81650c9a02d4022843d0109007600e85090172011c05dc5350951011e023850901760d046508c9d0ae20f1205dc6ab0c5a09745f38beb0ae2112205ccba102722d345ce8ba3196215c421840b583d604e412f825517dd02ce7b386e50e161b9c38c829f07aa0ba413b8511035502be43d80d511a102b613782ef035101b62a1806c8137388c0044095812a000400180ad19ee085c6638cf5015e002c0bf8cf30ae2026c735888b03a209ca04dc01b07d5025604a8001015a33dc10b80b3015e06bc0058cbf094a05fc24682610986026c0a18008812b00040568cf7042e002c05c80bb197e02d404a40bb99ee085c1078cc6817302b400d8cf6816b0b5c67940b3815a33dc10b8cc7020e02cc0568cf7042e331c000817f016a3364004825b176d02d605780ad19ee00540d78217198e02d45db825d18122ae4216805c816b04fc0a0805c816700540568cf7042e000c2bb837f0a0502be00180ad19ee085c0f440ad89a6000467a851f007d029615482a303f9028e66b84f680b7016c139405580aa26bc0e0805513f500be00182a9005d00a60148e230cb902760d0871f14b90266289801881270aa427f408d9a1e14da044c0ef102501c61c68d4a808b10b40a2857b1acd00be001800d0032020c1518e0b02520e3c028401b842e00bc6be861f0c46006c281402f803605fc00881630332000c0178ea101120e1c038848d0126043c05a80450609022600d8ea10132140a017cea102fe0044001802f077a14cc00d848d0112341c0b3820903ca077438785028113188c08f405f853e014a017c00300be35f40b3802e80bf10ac3118d070bc600ec1dd8365013605fc008805f0692082c0b6867302de05d42468029045d017e31185e100760d940bf842b06d606b400881191eed00be6be842b02ca0cb4044809d1cd601b4683803b069200bc2f48569011900be0b2816302fe00441b2836b02e20f340178f7305a2017a04ec17f002217c4404827b09ca16c408f4089865a0d9404486730be209ea04dc61f1afa059c2c182bd05d502662df85d109ca15dc3118847060a047c0018d7d1be2040c0b2823d0b19024e30f82ae811b03dc0cf8102810b222c052407f8a2a112202ac81913660884417403f8a22006200bc07f007e266402a8609002e262c0d3887480ff3a5402ac99f00fe21d401f89990c3e0214046829112c6157c02a408d90ea005c4c583d100a50216042807f811a01fc05e897a811b01fc01f899912f6005c4c5887507a200646e6808d13260ff405d408d80fe242406c841b0b1501fe01f8999010601fc2018547134101fe4bd8017131621d41e880190166373201fce45134201fc4cf819b1b263acc041815312f6103401f899280ff01fc6c9897a80ff005c4c58875003205a201fc605003221d40c1808d0649005e00b8874807b10b408a4017807e031400b8908806b057472e4017807e266400b899f00320b144bd8035007e266400b899f018e03ec00bc017048a0a342a389a1007e2664145834706be00f4042897a807b295c15b8992802f151c4d0803f1332005c2ef861f148225ec4c983fd053600f201fce61002f020c01f89a100fe25ec00b8963052a026c4cc80930131026e201803c8127006453d808d8d3a1c2c1ca4017807e2684041801900fe25ec53d86a30d3203c400b899f0266023200bc03f1342020c00c807f12f629ec35186eb02c20a844cc81551a86005c4c9407f812601fc042899e80ff01fc01f89a10106106404cc1551325024e199807e811b350c13e899280ff2664041803f134208ac4cf855d0c3e02142c14055851a160a01fce450106035401f808d00aa024c4cc8099013601fa04cc4151326026404dced7121102661ff81bb01461082049c99901aa060c2b4855d12c6267c0dd807f058101567228054811b0a7c06d40858552242202ac0c10032000201fce451332020c06a897b0536026401e83fb07fe264c2c88541074a0bf41fa800702c605bc1194019800600644cc8055010a0234151809b131600fc30b80931c0e2d5a01fc055007e020c04d898b10ea02144cf89a108323ad44c9409b8006015404682a312f621d40c68085133e154c1e98087084e02e2046c01913320ccc06b8085133e015400181c5131602341e98874811b000c02a800b00322664199897b02fe20440c88eb90a9e02144cf829d084e2684214809901f1021600c899900060154153846480ab02142a38019133202346d482ad00a9023600c8999010a))) (q (q (ReplayFast.packedGroup 6 0x364c00e400f801e251c432801b0c3e23e4154894f0126160c2af894b07a2014c1488942803b003c4a3401b929e006c031400f80ba0c64013800f0152007473080b6803b003c18c805d00ca009c0548e450142005c7298e590d3e1c6410f82270c1e00b4026400f80ba019414d818d002e01e434f86a30e32190c00e80551c8a003c03388d911b6087c46a834300e2234a00ec04b00ba0194013800901aa0bb414d801700f21a8c32b860f003a2764086812f025a0fec131401d80ba012c028801d00ca009c027829b002e183c06180610085014602e8065004e018c04389d10b4210644ec8541074a350c19c404b80ba019414d801700f21a8c32b8e4500a2012c4f3807d13b622ac06b89ca80a33914032829b002e01e435186c1010e014402d89d70686226c4e6405180ca021c20c804d083e019414d801700f20634307837300a1019602e80170c1e0c6400780bb109e032403d80b5110e009c52e88830d3a39143858889072a2204455840d06e621f2031c02713bd01860278009002e0e3405589c6801f0174730800f002a007600e89e0801f398402e800f129d009e013801c809b01340aa806880bb017422180558632004402a800080bb3ba44a74051844e01444e2887d02aa05a44e14051844e22ac440834302d2273a01ac2a90c3e01dc38781dd01a1009e01380c90036254a013c027006a018c4a98609003621ec7b386e30d720054057811b136e01cc1a1889b1369009e013801511b20c64053888700ba184401a806300120354176808100c2276c06189ca804f0054031803500a201b418c80b51c8a002442780c905da0364393802702b60fec1ff80610bc217a42f885650ac2220443e854b0132111c6e58e3680a318441ea8f6705420f1c37780150d4a172c028403580c60e3c00b40279c8a39d463a815b082a009c1ff88d907aa213a013c9db07aa220200fc01f068e026a00fc3591c6d007600789548037110c47c886507aa0a7c02982a300aa007a007c06312a6003c00e801b00da01cc07582c500ca0d0c035401b803a003c0c9838f003621ec06480348037007400780c9071e064c301830914ba0f1c39380ad00361a6c2d1856f004d007647c8017071e21941ea829f1d96250c1518052801f00641c7822701821b9c37287190e16027428880a3001e02d42d084430122002c0598097018a00741fe854f1aca26e2007c08f071e110c01788651b7a02cc17a800e81830e3c7b38864813b0274051c3d510c902762218579053e0302047c08f0105025e15980c4804f142c013408f92a608ac432406b871e0e2c03540619bee2a442ed86a307f60184360823706e9006e00d809c801b073443540059b26023c0028009002e01ec0008225000621941bf8715001a02c4051408f9b2610b400b807b10e60e3c000822510ca025c3ee88f31c02045404782928117045c20b8e7902ca2a7404540d9853a0f1a06bc22703221a8c321807081a7089427886790a56070c068c0f703c9033e10e8010818f00ec79580f717ea00ec06380f717be144c0678bf8818f00ec07b80091e562fea04ac0c70129033e26a8461081d031e39d8ca1008b145402240c5853e349201bc0371581015600b8063071e253a00ec01d00a900e600e8038807f007401f4019803a006200bc01d002d003600e800c8183007406040b7803a04aa009c01d0025028600e80a0800b007400240b5803a0382054c01d01d1024600e862680e700744de406d803a2212035c01d1391019600e89d280bb00744f14051803a235a020c05d00a2010202ec3bb042e0dda028c21700e63dc2022c50f004900be00e8003002e003401c80c506fe0a8c02e838f00a100ae00e802f007100960638033195a328c5d2802500060114647825d17da077c618802b195d01167ba80908083112c032403b8012025400e80448037176423f4013816a000a008c01d01ad003e790806a8013000c0048013042e01b408481e8801300240098502801315241a880030a8e004c00d8549016e341c01d800901ae0534700863b0691002600182170076151c00981e90036152405b8041001214a453282ff085a049c2af800f0021002600d80130082085c26980a917c2320c00480071929032e7958bba818f0244651400982fe0022044c17f019501760bf808880ab05fc02a402f82fe00ba01cc17f00710046008805c818b05fc705405182fe0142061c0111b8503060bf814a801f004400740bd82fe034a05dc17f02d502e60bf81b8816b05fc0bb40a782fe09ca037c01100dd02860bf8178800b05fc002409b8022029a016c17f005902660088180811f05fc09d408d80220d7a032c17f00c9022e00880f2810b05fc40a407f82fe203a03dc17f0fc101d60bf881280d705fc402406982fe2072033c17f0fe5018e0bf880080b705fc412404f82fe207a026c17f1035012e0bf8822809305fc405401182fe0042004c0130012123400980ff05f608e429a811d021203b2003c021000e01240258bf317fa15c4241802506821aac3168be100fe2ffa025c0070092012c12e8cc280973d1c01040498042085c66e8f47180900d67b386e91a3600d2022cccd01323212010ccdb008a0134675802115722dc2010c04f19be325c6718cdb009a33ac009817f00c20084050804906de019c2158637086a1ad4632804b06f2) (ReplayFast.packedGroup 5 0xa40ac8d450162090c0168a6106ed003600b800100260e3c00280190056029400a8041010603540064019802e0004009838f0c1a001c002800b002205644d180150c32388c0418d7d05be171406a816302ca020473c89948027001c0028873133a266c00a829f01060354063802b0082003607b83008017005c00080070016006c01b80b100a5002e0068872800f005c00080050c3e0aa4003838f0026002c112803700620074000855d06fe020c01083d10031008600b860d0dda151c4b34013800a004c00ec54710f1004e00080070552187c1bf800500260f4412280198a8e263a009c08301aa2e840198a10801f1c3c0004007800a151c4ce40058002005c00282a90546003c0c9838f01ee000401585a114220564003887710ce039c43480410a8200f406e887100320612003ca1107aa001a007c001000a0a8c15480f70056010400e8300800b00040078005006e02c40634005802e00040078013071e064c2d0801b01a60564375800514f23b6c1ea808301162652009c87313360a7c063400f8002005c009838f06fe020c53c86eb01a616841c3830500023b540b3861f00ee003c012802f0119004e00085a106fe0e1c1828db51daa058c30f8021006e004c68a82dd005e01ba010c035000100760008873029e035401e8082802700044398961052204e406a808306c236f417a814e80230f5402f400d80be266a000c0030002003400882ad0026059c45c80388023000400681e1007200740b38ed8801b000400880d10042003406340078082001c0d1802307b21aac3168dbb092e0844013400181ee002400b81a3008a0002006c00d0536041201ac1ff006900160ff8004801f11ac007401183fe004201bc715001d00be0f8800e800f001c5f1402d800e2fba013c00717910096696800e80430744007401980b2020a003c019000e010400480c71e56096401240078032001c010825f0195001e0138009000e00fc0048f2b1779001e0da801904be00fc0038ce6804b33740238c90803300940208f2b0032031c1278025005e002465c8cb5005a02f462e84bb196e15c42888036805b0064063824f005e0024016402f9e5631ea012c0190012009479584a7007e0672012c019036a015a00ccf2b004a00640048094804b009c79580bf001200947a680f5056a31540178d6316d500be2448ac51b3207b2013cf2b036a00240128489004606dc01386690c5a32840048211185602545a240279e56009a016c03b049e32e465a8b6f196e15c419b402b805e00aa013c03b04ba2e7200ec00b019d006e6aa86eb01a500166c9800f00f6005c439887904e20014041400f801e)) (q (ReplayFast.packedGroup 2 0x1fc001807501120a8c00840038006151c000837f0106001403d80d50552187c03f8085048a012424c800f0171001600180170002002400280070026064c1c7800d10ee21e400a808308560334005828d00560a8c34682431dee21bc00f8c7f07fe21c2005c001000a003443c8009000e10ac066854b0016) (ReplayFast.packedGroup 0 0x6364c0004003800a027c000800500f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24582 : (runProg 6 (evenMask 217) (s24582,get4 s24582 0) p24582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h22 h26 h76 h86 h88 h90 h100 h102 h104 h106 h108 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u99 := (R (R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108) u116 116)
  have u68 := (R (R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108) u116 116)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u67 := (R u99 (R u68 (R u65 Z118 65) 68) 99)
  have u4 := (R u68 Z141 68)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u35 := (R u99 Z1765 99)
  have good : Claims4 f s24582 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4784 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1130,Z5726,Z1130,Z1130⟩,⟨Z2358,Z7244,Z2358,Z2358⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z305 15),(R Z4961 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1382,Z6176,Z1382,Z1382⟩,⟨(R u49 Z2542 49),(R (R Z7498 u88 88) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3551⟩,⟨⟨(R Z589 u4 4),(R (R (R Z5200 u20 20) u22 22) u86 86),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R Z1549 u90 90),Z6464,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 Z2849 127),(R (R (R Z7824 u104 104) u108 108) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3800⟩,⟨⟨Z758,(R (R Z5393 u22 22) u86 86),Z758,Z758⟩,⟨(R Z2003 u35 35),(R (R Z7028 u108 108) u116 116),(R Z2003 u35 35),(R Z2003 u35 35)⟩,(R u122 Z3110 122),(R Z4222 u20 20)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1190,Z5829,Z1190,Z1190⟩,⟨(R u106 Z2386 106),Z7288,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3298 127)⟩,⟨⟨Z369,(R Z5032 u76 76),Z369,Z369⟩,⟨Z1413,(R Z6216 u108 108),Z1413,Z1413⟩,⟨(R u113 (R u99 Z2634 99) 113),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,Z3617⟩,⟨⟨(R u79 Z660 79),(R Z5255 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1628,(R (R Z6557 u98 98) u116 116),Z1628,Z1628⟩,(R (R Z2909 u88 88) u104 104),Z3866⟩,⟨⟨(R u79 Z794 79),(R (R Z5416 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2107 u42 42),(R (R Z7090 u88 88) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3177,Z4422⟩⟩,⟨⟨⟨Z194,Z4891,Z194,Z194⟩,⟨Z1280,Z6032,Z1280,Z1280⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7357 u98 98) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3395⟩,⟨⟨(R u65 Z441 65),(R (R Z5077 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1468,(R Z6282 u116 116),Z1468,Z1468⟩,⟨(R u113 Z2731 113),Z7628,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3686⟩,⟨⟨Z716,(R Z5311 u20 20),Z716,Z716⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6680 u108 108) u116 116),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u122 (R u106 Z2994 106) 122),(R Z3974 u76 76)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5463,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2192,(R Z7156 u104 104),Z2192,Z2192⟩,(R u122 Z3220 122),Z4626⟩⟩,⟨⟨⟨Z247,(R (R Z4935 u20 20) u76 76),Z247,Z247⟩,⟨(R (R u26 Z1310 26) u58 58),Z6106,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨(R u49 Z2514 49),(R Z7424 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3464⟩,⟨⟨(R u15 Z517 15),Z5145,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1501 26),(R (R Z6390 u88 88) u116 116),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u102 Z2787 102),(R Z7714 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3756⟩,⟨⟨(R u15 Z741 15),(R (R Z5348 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1913,Z6915,Z1913,Z1913⟩,(R u127 Z3056 127),(R Z4070 u76 76)⟩,⟨⟨(R u68 Z1004 68),Z5505,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2305,(R Z7204 u88 88),Z2305,Z2305⟩,(R u127 Z3249 127),(R (R (R Z4735 u22 22) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4791 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1141,Z5740,Z1141,Z1141⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z7250 u98 98) u104 104),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z318 15),(R Z4965 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1392,Z6184,Z1392,Z1392⟩,⟨(R u49 Z2548 49),(R (R Z7507 u88 88) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3575⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5205 u20 20) u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6476 u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2859,Z3817⟩,⟨⟨(R u15 Z762 15),(R (R Z5404 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2038,Z7042,Z2038,Z2038⟩,(R u63 Z3128 63),(R Z4246 u20 20)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4835,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5833,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2390,(R Z7309 u88 88),Z2390,Z2390⟩,Z3317⟩,⟨⟨Z377,(R Z5044 u76 76),Z377,Z377⟩,⟨Z1438,Z6227,Z1438,Z1438⟩,⟨(R Z2669 u20 20),(R (R Z7550 u88 88) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3632⟩,⟨⟨Z689,(R Z5265 u20 20),Z689,Z689⟩,⟨Z1645,(R Z6562 u98 98),Z1645,Z1645⟩,(R u49 Z2926 49),Z3875⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5439,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2113 106),(R Z7111 u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R Z3198 u58 58),Z4458⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4901,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1286 u90 90),Z6040,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2475,(R (R Z7380 u104 104) u116 116),Z2475,Z2475⟩,Z3420⟩,⟨⟨(R u65 Z450 65),(R (R Z5084 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,(R Z6310 u98 98),Z1478,Z1478⟩,⟨(R u113 Z2739 113),(R (R Z7647 u98 98) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3694⟩,⟨⟨Z721,(R (R Z5319 u22 22) u86 86),Z721,Z721⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),(R Z6704 u116 116),(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,(R u122 (R u106 Z3005 106) 122),Z3998⟩,⟨⟨Z937,Z5485,Z937,Z937⟩,⟨(R Z2214 u35 35),(R Z7174 u88 88),(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3227,Z4642⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4940 u22 22) u76 76) u86 86),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1349,(R Z6130 u98 98),Z1349,Z1349⟩,⟨(R u113 Z2525 113),(R (R Z7446 u98 98) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3489⟩,⟨⟨(R u15 Z529 15),Z5170,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u26 Z1507 26),Z6404,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u102 Z2796 102),(R Z7727 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3761⟩,⟨⟨(R u79 Z745 79),(R (R Z5352 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1960 102),(R Z6947 u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z3063 127),(R Z4106 u76 76)⟩,⟨⟨Z1038,Z5600,Z1038,Z1038⟩,⟨Z2319,(R Z7211 u88 88),Z2319,Z2319⟩,(R u127 Z3253 127),(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4796 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,Z5750,Z1167,Z1167⟩,⟨Z2378,(R Z7255 u98 98),Z2378,Z2378⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z335 79),(R Z4988 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1397 26),Z6192,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R (R Z7512 u88 88) u98 98),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3591⟩,⟨⟨(R u79 Z645 79),(R Z5218 u20 20),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6514 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2872,Z3831⟩,⟨⟨(R u15 Z766 15),(R (R Z5408 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z7057,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3153 127),(R (R Z4270 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1235,Z5855,Z1235,Z1235⟩,⟨Z2401,(R Z7318 u88 88),Z2401,Z2401⟩,Z3324⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5052 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1445 u76 76),Z6242,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z7581 u104 104),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3639⟩,⟨⟨Z695,(R Z5299 u20 20),Z695,Z695⟩,⟨(R Z1656 u88 88),(R Z6620 u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u122 (R u113 Z2943 113) 122),Z3880⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5450,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2122,(R Z7121 u104 104),Z2122,Z2122⟩,(R Z3203 u58 58),Z4490⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4910 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1291 26),Z6060,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2479,(R Z7399 u88 88),Z2479,Z2479⟩,Z3437⟩,⟨⟨Z460,Z5091,Z460,Z460⟩,⟨Z1482,(R Z6340 u116 116),Z1482,Z1482⟩,⟨Z2750,(R (R Z7670 u104 104) u116 116),Z2750,Z2750⟩,Z3716⟩,⟨⟨(R u15 Z727 15),(R (R Z5324 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1896 u38 38),Z6890,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3019 63),Z4026⟩,⟨⟨Z948,Z5495,Z948,Z948⟩,⟨Z2249,(R Z7183 u108 108),Z2249,Z2249⟩,(R u63 Z3235 63),Z4682⟩⟩,⟨⟨⟨(R u102 Z277 102),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1361,Z6148,Z1361,Z1361⟩,⟨(R u113 Z2530 113),(R (R Z7471 u104 104) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3498⟩,⟨⟨(R u79 Z557 79),Z5183,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1516,(R Z6424 u104 104),Z1516,Z1516⟩,⟨(R u63 Z2815 63),(R (R Z7745 u98 98) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3765⟩,⟨⟨(R u79 Z749 79),(R (R Z5362 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R Z6989 u116 116),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,Z3091,Z4174⟩,⟨⟨Z1064,Z5630,Z1064,Z1064⟩,⟨Z2342,(R Z7220 u104 104),Z2342,Z2342⟩,(R u127 Z3257 127),(R (R Z4752 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z4801,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R Z1177 u88 88),Z5825,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z2382 102),(R Z7276 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z349 u67 67),(R Z5009 u76 76),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1404,(R Z6207 u104 104),Z1404,Z1404⟩,⟨(R u49 Z2607 49),(R Z7520 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3613⟩,⟨⟨(R u79 Z656 79),(R Z5239 u20 20),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,(R (R Z6543 u98 98) u104 104),Z1606,Z1606⟩,Z2884,Z3860⟩,⟨⟨(R u79 Z787 79),(R (R Z5412 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2083,(R Z7083 u88 88),Z2083,Z2083⟩,(R u127 Z3164 127),(R (R Z4298 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z4857,(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨Z1248,Z5861,Z1248,Z1248⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7338 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3375⟩,⟨⟨(R u1 Z426 1),(R Z5071 u20 20),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1464,Z6262,Z1464,Z1464⟩,⟨(R u49 Z2706 49),(R Z7595 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3680⟩,⟨⟨Z705,(R Z5307 u20 20),Z705,Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6644 u104 104) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2955 113),Z3884⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z5459,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u122 (R u106 Z2172 106) 122),(R (R Z7132 u98 98) u108 108),(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,(R u122 Z3214 122),Z4506⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4929 u20 20) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1299 26),Z6088,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2504 u104 104),(R (R Z7406 u88 88) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3458⟩,⟨⟨(R u106 Z492 106),Z5100,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1496,(R (R Z6362 u88 88) u98 98),Z1496,Z1496⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7690 u98 98) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3735⟩,⟨⟨(R u15 Z732 15),(R (R Z5341 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1905 102),(R Z6907 u98 98),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3045 127),Z4042⟩,⟨⟨(R Z966 u67 67),Z5499,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z7195 u104 104),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,(R u63 Z3241 63),Z4721⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1366,(R Z6160 u116 116),Z1366,Z1366⟩,⟨(R u113 Z2536 113),(R Z7490 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3542⟩,⟨⟨Z581,(R (R (R Z5193 u20 20) u22 22) u86 86),Z581,Z581⟩,⟨Z1536,(R Z6440 u116 116),Z1536,Z1536⟩,⟨(R u127 Z2840 127),(R (R (R Z7760 u98 98) u108 108) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3793⟩,⟨⟨(R u79 Z753 79),(R (R Z5369 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,(R (R Z6998 u98 98) u116 116),Z1977,Z1977⟩,(R Z3095 u58 58),(R Z4194 u20 20)⟩,⟨⟨(R Z1072 u86 86),Z5650,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2347,(R Z7235 u116 116),Z2347,Z2347⟩,(R u127 Z3261 127),(R (R (R Z4768 u20 20) u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4786 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1132,Z5727,Z1132,Z1132⟩,⟨Z2364,(R Z7245 u116 116),Z2364,Z2364⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z308 15),(R Z4962 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1388,(R Z6178 u88 88),Z1388,Z1388⟩,⟨(R u49 Z2544 49),(R Z7501 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3563⟩,⟨⟨(R Z590 u4 4),(R (R (R Z5202 u20 20) u22 22) u86 86),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R Z1550 u86 86),(R Z6467 u104 104),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u127 Z2850 127),(R (R Z7825 u104 104) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3810⟩,⟨⟨(R u15 Z759 15),(R (R Z5394 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u99 Z2015 99),(R Z7039 u88 88),(R u99 Z2015 99),(R u99 Z2015 99)⟩,(R (R Z3122 u108 108) u116 116),(R Z4230 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4811,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1191,Z5830,Z1191,Z1191⟩,⟨(R u106 Z2387 106),(R Z7290 u116 116),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3299 127)⟩,⟨⟨Z373,(R Z5033 u76 76),Z373,Z373⟩,⟨Z1425,Z6220,Z1425,Z1425⟩,⟨(R u113 Z2635 113),(R (R Z7529 u88 88) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3618⟩,⟨⟨Z671,(R Z5260 u20 20),Z671,Z671⟩,⟨Z1629,(R (R Z6558 u98 98) u116 116),Z1629,Z1629⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),Z3868⟩,⟨⟨(R Z810 u76 76),(R (R Z5417 u22 22) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2108 u42 42),(R (R Z7092 u88 88) u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3185,Z4426⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4892,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1282 u90 90),Z6034,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2454,(R (R Z7359 u98 98) u116 116),Z2454,Z2454⟩,Z3397⟩,⟨⟨(R u65 Z446 65),(R (R Z5080 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1469,(R Z6284 u116 116),Z1469,Z1469⟩,⟨(R u113 Z2732 113),(R Z7633 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3688⟩,⟨⟨Z717,(R (R Z5314 u22 22) u86 86),Z717,Z717⟩,⟨(R u100 (R u99 Z1796 99) 100),(R Z6682 u108 108),(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,(R u122 (R u106 Z2997 106) 122),Z3978⟩,⟨⟨Z917,Z5482,Z917,Z917⟩,⟨Z2193,(R Z7167 u116 116),Z2193,Z2193⟩,(R u122 Z3221 122),Z4630⟩⟩,⟨⟨⟨Z249,(R (R Z4936 u20 20) u76 76),Z249,Z249⟩,⟨(R (R u26 Z1311 26) u58 58),Z6108,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R u49 Z2518 49),(R Z7429 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3465⟩,⟨⟨(R u15 Z518 15),Z5146,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,(R (R Z6391 u88 88) u116 116),Z1503,Z1503⟩,⟨Z2790,(R (R Z7715 u104 104) u116 116),Z2790,Z2790⟩,Z3758⟩,⟨⟨(R u79 Z742 79),(R (R Z5349 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1923 u97 97),(R Z6922 u98 98),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3057 127),(R Z4074 u76 76)⟩,⟨⟨(R u68 Z1010 68),Z5506,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2313,(R (R Z7205 u88 88) u98 98),Z2313,Z2313⟩,(R u127 Z3250 127),(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4793 u22 22) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1142,Z5744,Z1142,Z1142⟩,⟨(R u106 Z2375 106),(R (R Z7252 u98 98) u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z320 15),(R Z4980 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1393,Z6186,Z1393,Z1393⟩,⟨(R u49 Z2551 49),(R Z7508 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3578⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5206 u20 20) u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6484 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2860,Z3823⟩,⟨⟨(R u15 Z763 15),(R (R Z5405 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2039,(R Z7043 u98 98),Z2039,Z2039⟩,(R u63 Z3140 63),(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4836,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1204 u20 20) u22 22),Z5835,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z7310 u88 88) u98 98),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3318⟩,⟨⟨(R Z378 u4 4),(R Z5047 u76 76),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6228,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R (R Z7558 u88 88) u108 108) u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3633⟩,⟨⟨Z691,(R Z5266 u20 20),Z691,Z691⟩,⟨(R Z1653 u88 88),(R Z6563 u98 98),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u49 Z2927 49),Z3876⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5440,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2115 106),(R Z7115 u116 116),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R Z3199 u58 58),Z4462⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4902,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,(R Z6046 u88 88),Z1287,Z1287⟩,⟨Z2476,(R Z7381 u104 104),Z2476,Z2476⟩,Z3432⟩,⟨⟨(R u65 Z452 65),(R (R Z5085 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1479,(R Z6312 u98 98),Z1479,Z1479⟩,⟨(R u113 Z2743 113),(R (R Z7649 u98 98) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3697⟩,⟨⟨Z722,(R (R Z5321 u22 22) u86 86),Z722,Z722⟩,⟨Z1871,Z6884,Z1871,Z1871⟩,(R u122 (R u106 Z3008 106) 122),Z4002⟩,⟨⟨(R Z939 u20 20),Z5486,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u99 Z2230 99),Z7177,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u63 Z3232 63),Z4646⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4941 u22 22) u76 76) u86 86),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1350,(R Z6132 u98 98),Z1350,Z1350⟩,⟨(R u113 Z2526 113),(R (R Z7448 u98 98) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3491⟩,⟨⟨(R u15 Z531 15),Z5178,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,Z6408,Z1510,Z1510⟩,⟨(R Z2801 u86 86),(R Z7730 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3762⟩,⟨⟨(R u79 Z746 79),(R (R Z5359 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1970 102),(R (R Z6949 u88 88) u98 98),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3068,(R Z4110 u76 76)⟩,⟨⟨(R Z1046 u22 22),Z5604,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2326,(R (R Z7212 u88 88) u116 116),Z2326,Z2326⟩,(R u127 Z3254 127),(R Z4747 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4797 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1168,Z5751,Z1168,Z1168⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z7269 u116 116),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z340 79),(R Z4989 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1398 26),(R Z6194 u98 98),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2594,(R (R Z7515 u88 88) u104 104),Z2594,Z2594⟩,Z3593⟩,⟨⟨(R u79 Z646 79),(R Z5219 u20 20),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6524 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2875,Z3832⟩,⟨⟨(R u15 Z767 15),(R (R Z5409 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7058 u98 98),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u127 Z3154 127),(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4853,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z1236 26),Z5856,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7321,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3326⟩,⟨⟨Z406,(R Z5054 u76 76),Z406,Z406⟩,⟨(R (R Z1446 u76 76) u90 90),Z6246,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2700,Z7584,Z2700,Z2700⟩,Z3641⟩,⟨⟨Z696,(R Z5300 u20 20),Z696,Z696⟩,⟨(R Z1657 u88 88),(R (R Z6635 u104 104) u108 108),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u122 (R u113 Z2946 113) 122),Z3881⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5451,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2125,(R Z7125 u116 116),Z2125,Z2125⟩,(R u122 Z3208 122),Z4494⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z4921 u20 20) u22 22) u76 76) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1293 26),(R Z6064 u98 98),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7400 u88 88),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3452⟩,⟨⟨(R u26 Z465 26),Z5094,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1491,(R Z6350 u88 88),Z1491,Z1491⟩,⟨Z2753,(R Z7671 u104 104),Z2753,Z2753⟩,Z3719⟩,⟨⟨(R u15 Z728 15),(R (R Z5325 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1899 102),(R Z6891 u98 98),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z3024 63),Z4030⟩,⟨⟨Z950,Z5496,Z950,Z950⟩,⟨Z2252,Z7186,Z2252,Z2252⟩,(R u63 Z3237 63),Z4694⟩⟩,⟨⟨⟨(R u102 Z282 102),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1362,(R Z6150 u108 108),Z1362,Z1362⟩,⟨(R u113 Z2531 113),(R Z7472 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3506⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z5185,(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R u26 Z1519 26),(R Z6430 u108 108),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u63 Z2826 63),(R (R (R Z7749 u98 98) u104 104) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3767⟩,⟨⟨(R u79 Z750 79),(R (R Z5365 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6993 u98 98),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R Z3092 u58 58),(R (R (R Z4189 u20 20) u22 22) u86 86)⟩,⟨⟨Z1065,Z5639,Z1065,Z1065⟩,⟨Z2343,Z7227,Z2343,Z2343⟩,(R u127 Z3258 127),Z4753⟩⟩⟩,⟨⟨⟨⟨Z35,Z4807,Z35,Z35⟩,⟨(R Z1179 u88 88),Z5826,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2383 102),(R (R Z7284 u108 108) u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3295 127)⟩,⟨⟨Z353,(R Z5010 u76 76),Z353,Z353⟩,⟨(R u26 Z1406 26),(R Z6208 u104 104),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2609 49),(R (R (R Z7524 u88 88) u98 98) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3614⟩,⟨⟨(R u79 Z657 79),(R Z5243 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1617,(R (R Z6544 u98 98) u104 104),Z1617,Z1617⟩,(R (R Z2906 u104 104) u116 116),Z3861⟩,⟨⟨(R u79 Z788 79),(R (R Z5413 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2095,(R Z7084 u88 88),Z2095,Z2095⟩,(R u127 Z3165 127),(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),Z4858,(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨Z1273,Z5866,Z1273,Z1273⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7341,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3378⟩,⟨⟨(R u65 Z434 65),(R (R Z5073 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,Z6264,Z1465,Z1465⟩,⟨(R u49 Z2707 49),(R (R Z7615 u104 104) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3682⟩,⟨⟨Z708,(R Z5308 u20 20),Z708,Z708⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6654 u108 108),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u113 Z2956 113),Z3885⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z5460,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u122 (R u106 Z2181 106) 122),(R (R Z7134 u98 98) u116 116),(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,(R u122 Z3216 122),Z4522⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4931 u20 20) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1300 26),(R Z6092 u116 116),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R (R Z2505 u104 104) u108 108),Z7412,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3460⟩,⟨⟨(R u106 Z503 106),Z5101,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1497,(R (R Z6364 u88 88) u98 98),Z1497,Z1497⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7694 u98 98) u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3739⟩,⟨⟨(R u15 Z734 15),(R (R Z5344 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1906 102),(R Z6910 u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3049 127),Z4046⟩,⟨⟨(R Z967 u67 67),Z5501,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z7199 u116 116),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,(R u63 Z3242 63),Z4722⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z4955 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1369,Z6164,Z1369,Z1369⟩,⟨(R u113 Z2538 113),(R (R Z7491 u88 88) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3545⟩,⟨⟨(R Z586 u4 4),(R (R (R Z5195 u20 20) u22 22) u86 86),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1542,Z6444,Z1542,Z1542⟩,⟨(R u127 Z2841 127),(R (R Z7761 u98 98) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3794⟩,⟨⟨(R u79 Z754 79),(R (R Z5370 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1980,(R Z6999 u98 98),Z1980,Z1980⟩,Z3096,(R Z4202 u20 20)⟩,⟨⟨(R Z1074 u86 86),Z5660,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2348,Z7236,Z2348,Z2348⟩,(R u127 Z3263 127),(R Z4776 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4787 u22 22) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1135,Z5730,Z1135,Z1135⟩,⟨(R (R Z2369 u38 38) u42 42),Z7246,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z309 15),(R Z4963 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1389,(R Z6180 u88 88),Z1389,Z1389⟩,⟨(R u49 Z2545 49),(R (R Z7502 u88 88) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3572⟩,⟨⟨(R Z591 u4 4),(R (R (R Z5203 u20 20) u22 22) u86 86),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6472,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u127 Z2852 127),(R (R Z7830 u104 104) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3811⟩,⟨⟨(R u15 Z760 15),(R (R Z5395 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u99 Z2016 99),Z7040,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z3124,(R Z4238 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4812,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1192,Z5831,Z1192,Z1192⟩,⟨(R u102 Z2388 102),(R Z7297 u98 98),(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z374 u4 4),(R Z5034 u76 76),(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1427,(R Z6222 u116 116),Z1427,Z1427⟩,⟨(R u113 (R u99 Z2636 99) 113),(R (R (R Z7547 u88 88) u104 104) u108 108),(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,Z3619⟩,⟨⟨Z676,(R Z5262 u20 20),Z676,Z676⟩,⟨Z1630,(R (R Z6559 u98 98) u116 116),Z1630,Z1630⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),Z3873⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5431,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2110 106),(R Z7093 u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3191,Z4438⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4898,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1283 u90 90),Z6036,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2465,(R Z7360 u98 98),Z2465,Z2465⟩,Z3399⟩,⟨⟨(R u65 Z447 65),(R (R Z5082 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,Z6288,Z1470,Z1470⟩,⟨(R u113 Z2733 113),Z7639,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3690⟩,⟨⟨Z719,(R (R Z5315 u22 22) u86 86),Z719,Z719⟩,⟨(R u100 (R u99 Z1797 99) 100),(R Z6692 u116 116),(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,(R u122 Z3002 122),(R Z3982 u20 20)⟩,⟨⟨Z934,Z5483,Z934,Z934⟩,⟨(R Z2211 u35 35),Z7168,(R Z2211 u35 35),(R Z2211 u35 35)⟩,(R u122 Z3222 122),Z4634⟩⟩,⟨⟨⟨Z258,(R (R (R Z4937 u22 22) u76 76) u86 86),Z258,Z258⟩,⟨Z1341,Z6112,Z1341,Z1341⟩,⟨(R u49 Z2522 49),(R Z7441 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3467⟩,⟨⟨(R u15 Z519 15),Z5166,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,(R Z6395 u88 88),Z1504,Z1504⟩,⟨(R u102 Z2791 102),(R Z7716 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3759⟩,⟨⟨(R u79 Z743 79),(R (R Z5350 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1958 102),(R Z6927 u108 108),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u127 Z3061 127),(R Z4078 u76 76)⟩,⟨⟨(R (R Z1018 u88 88) u116 116),Z5507,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2315,(R (R Z7208 u88 88) u104 104),Z2315,Z2315⟩,(R u127 Z3251 127),(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4794 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1153,Z5747,Z1153,Z1153⟩,⟨(R u102 Z2376 102),(R Z7253 u98 98),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z328 79),(R Z4983 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1394,Z6188,Z1394,Z1394⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R Z7509 u88 88) u116 116),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3579⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5207 u20 20) u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6494 u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2866,Z3829⟩,⟨⟨(R u15 Z764 15),(R (R Z5406 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2040,(R Z7050 u116 116),Z2040,Z2040⟩,(R u127 Z3151 127),(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4838,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5853,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z7313 u88 88) u104 104),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3320⟩,⟨⟨(R u68 Z380 68),(R Z5048 u76 76),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6234,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7559 u88 88) u108 108),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3635⟩,⟨⟨Z692,(R Z5288 u20 20),Z692,Z692⟩,⟨(R Z1654 u88 88),(R Z6564 u98 98),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2932 49),Z3878⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5442,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u106 Z2116 106),Z7116,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R Z3200 u58 58),Z4470⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1289 26),Z6052,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2477,(R Z7390 u108 108),Z2477,Z2477⟩,Z3433⟩,⟨⟨Z455,(R (R Z5086 u22 22) u86 86),Z455,Z455⟩,⟨Z1480,(R Z6330 u108 108),Z1480,Z1480⟩,⟨(R u113 Z2744 113),(R Z7650 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3701⟩,⟨⟨Z723,(R (R Z5322 u22 22) u86 86),Z723,Z723⟩,⟨Z1886,(R Z6887 u88 88),Z1886,Z1886⟩,(R u122 (R Z3013 u90 90) 122),Z4006⟩,⟨⟨(R Z940 u20 20),Z5487,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2238 u108 108),(R Z7178 u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3233 63),Z4674⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z4944 u22 22) u76 76) u86 86),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1355,(R Z6143 u104 104),Z1355,Z1355⟩,⟨(R u113 Z2527 113),(R (R Z7450 u98 98) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3495⟩,⟨⟨(R u79 Z550 79),Z5179,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1512 26),(R Z6410 u98 98),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2806,(R (R Z7741 u98 98) u104 104),Z2806,Z2806⟩,Z3763⟩,⟨⟨(R u79 Z747 79),(R (R Z5360 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R Z6954 u88 88) u108 108),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,Z3071,(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R Z1048 u22 22),Z5605,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2327,(R Z7213 u88 88),Z2327,Z2327⟩,(R u127 Z3255 127),(R Z4748 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4798 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1171,Z5823,Z1171,Z1171⟩,⟨(R u106 Z2380 106),(R (R Z7273 u104 104) u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z341 79),(R Z5004 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1400,(R Z6196 u98 98),Z1400,Z1400⟩,⟨(R u49 Z2595 49),(R (R Z7517 u88 88) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3595⟩,⟨⟨(R u79 Z647 79),(R Z5220 u20 20),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6538 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2878,Z3854⟩,⟨⟨(R u15 Z768 15),(R (R Z5410 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z7070,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3162 127),(R (R Z4290 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4855,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1241 26),Z5857,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7325 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3328⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5057 u20 20) u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,Z6250,Z1447,Z1447⟩,⟨(R u49 Z2701 49),(R (R Z7592 u98 98) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3661⟩,⟨⟨Z697,(R Z5301 u20 20),Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6640 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u122 (R u113 Z2947 113) 122),Z3882⟩,⟨⟨Z864,Z5456,Z864,Z864⟩,⟨(R Z2135 u97 97),Z7126,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u122 Z3210 122),Z4498⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4922 u20 20) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1294 26),(R Z6082 u108 108),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z7401 u88 88) u98 98),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3454⟩,⟨⟨(R u26 Z471 26),Z5096,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1494,(R Z6354 u88 88),Z1494,Z1494⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7679 u108 108) u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3726⟩,⟨⟨(R u15 Z730 15),(R (R Z5326 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1900 102),(R Z6903 u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z3025 63),Z4034⟩,⟨⟨Z952,Z5497,Z952,Z952⟩,⟨Z2261,Z7191,Z2261,Z2261⟩,(R u63 Z3238 63),Z4710⟩⟩,⟨⟨⟨Z284,(R (R (R Z4949 u22 22) u76 76) u86 86),Z284,Z284⟩,⟨Z1363,Z6156,Z1363,Z1363⟩,⟨(R u113 Z2533 113),(R Z7486 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3517⟩,⟨⟨Z569,Z5188,Z569,Z569⟩,⟨Z1529,(R Z6432 u108 108),Z1529,Z1529⟩,⟨(R u127 Z2834 127),(R (R (R Z7751 u98 98) u104 104) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3773⟩,⟨⟨(R u79 Z751 79),(R (R Z5367 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R (R Z6994 u98 98) u104 104),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,(R Z3093 u58 58),(R (R (R Z4190 u20 20) u22 22) u86 86)⟩,⟨⟨(R Z1070 u86 86),Z5641,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2344,(R Z7231 u104 104),Z2344,Z2344⟩,(R u127 Z3259 127),Z4757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4808,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1180 u88 88),Z5827,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2384,(R Z7285 u108 108),Z2384,Z2384⟩,(R u127 Z3296 127)⟩,⟨⟨Z356,(R Z5030 u76 76),Z356,Z356⟩,⟨(R u26 Z1407 26),Z6212,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 (R u99 Z2632 99) 113),(R (R (R Z7526 u88 88) u98 98) u108 108),(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,Z3615⟩,⟨⟨(R u79 Z658 79),(R Z5244 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1624,(R (R Z6552 u98 98) u108 108),Z1624,Z1624⟩,(R (R Z2907 u88 88) u116 116),Z3863⟩,⟨⟨(R u79 Z792 79),(R (R Z5414 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2104 u42 42),(R (R Z7085 u88 88) u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3166 127),(R (R Z4306 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),Z4878,(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨Z1274,Z5869,Z1274,Z1274⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7354 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3380⟩,⟨⟨(R u65 Z437 65),(R (R Z5075 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1466,(R Z6268 u104 104),Z1466,Z1466⟩,⟨(R u49 Z2719 49),(R Z7616 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3683⟩,⟨⟨Z711,(R Z5309 u20 20),Z711,Z711⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6664 u116 116),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u113 Z2958 113),Z3886⟩,⟨⟨(R Z913 u86 86),Z5461,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z7135 u98 98),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,Z3217,Z4538⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4933 u20 20) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1302 26),Z6102,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u49 Z2509 49),(R Z7413 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3462⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5125,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1499,(R (R Z6382 u88 88) u108 108),Z1499,Z1499⟩,⟨Z2781,(R Z7695 u98 98),Z2781,Z2781⟩,Z3745⟩,⟨⟨(R u15 Z735 15),(R (R Z5346 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1907 102),(R Z6912 u108 108),(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R u127 Z3050 127),(R (R Z4054 u20 20) u76 76)⟩,⟨⟨(R Z969 u67 67),Z5503,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2295,Z7200,Z2295,Z2295⟩,(R u63 Z3247 63),Z4723⟩⟩,⟨⟨⟨(R Z294 u86 86),(R Z4958 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1375,Z6170,Z1375,Z1375⟩,⟨(R u113 (R Z2540 u97 97) 113),(R (R Z7494 u88 88) u104 104),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3546⟩,⟨⟨(R Z587 u4 4),(R (R (R Z5196 u20 20) u22 22) u86 86),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6452,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u127 Z2846 127),(R (R Z7763 u98 98) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3795⟩,⟨⟨(R u79 Z755 79),(R (R Z5371 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2001,(R (R Z7017 u104 104) u108 108),Z2001,Z2001⟩,(R Z3097 u58 58),(R Z4206 u20 20)⟩,⟨⟨Z1075,Z5661,Z1075,Z1075⟩,⟨Z2351,(R Z7238 u98 98),Z2351,Z2351⟩,Z3264,(R Z4780 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4788 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1136,Z5738,Z1136,Z1136⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7249 u98 98),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z315 15),(R Z4964 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1390,Z6182,Z1390,Z1390⟩,⟨(R u49 Z2547 49),(R (R Z7505 u88 88) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3574⟩,⟨⟨Z618,(R (R (R Z5204 u20 20) u22 22) u86 86),Z618,Z618⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6474 u108 108),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2855,(R (R Z7846 u108 108) u116 116),Z2855,Z2855⟩,Z3813⟩,⟨⟨(R u15 Z761 15),(R (R Z5396 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2027 u104 104),Z7041,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3127 63),(R Z4242 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1202,Z5832,Z1202,Z1202⟩,⟨(R u102 Z2389 102),(R Z7308 u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3316⟩,⟨⟨(R Z375 u4 4),(R Z5042 u76 76),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1429,(R Z6224 u116 116),Z1429,Z1429⟩,⟨Z2652,(R (R (R Z7549 u88 88) u104 104) u116 116),Z2652,Z2652⟩,Z3620⟩,⟨⟨Z688,(R Z5264 u20 20),Z688,Z688⟩,⟨Z1631,(R (R Z6560 u98 98) u116 116),Z1631,Z1631⟩,Z2912,Z3874⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5432,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2112 106),(R Z7108 u98 98),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3197,Z4454⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4899,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),Z6038,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2471,(R (R Z7378 u104 104) u108 108),Z2471,Z2471⟩,Z3417⟩,⟨⟨(R u65 Z449 65),(R (R Z5083 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,(R Z6309 u98 98),Z1471,Z1471⟩,⟨(R u113 Z2738 113),(R (R Z7645 u98 98) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3691⟩,⟨⟨Z720,(R (R Z5316 u22 22) u86 86),Z720,Z720⟩,⟨(R u100 (R u99 Z1799 99) 100),(R Z6703 u116 116),(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,(R u122 (R u106 Z3003 106) 122),(R (R Z3986 u22 22) u86 86)⟩,⟨⟨Z936,Z5484,Z936,Z936⟩,⟨Z2212,(R Z7170 u116 116),Z2212,Z2212⟩,Z3223,Z4638⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4939 u22 22) u76 76) u86 86),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1343,(R Z6116 u88 88),Z1343,Z1343⟩,⟨(R u49 Z2524 49),(R Z7445 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩,⟨⟨(R u15 Z524 15),Z5167,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1506 26),(R Z6396 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u102 Z2793 102),(R Z7725 u108 108),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3760⟩,⟨⟨(R u79 Z744 79),(R (R Z5351 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1959 102),(R Z6936 u98 98),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u127 Z3062 127),(R Z4090 u76 76)⟩,⟨⟨Z1023,Z5508,Z1023,Z1023⟩,⟨Z2318,(R (R Z7210 u88 88) u108 108),Z2318,Z2318⟩,(R u127 Z3252 127),(R Z4740 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4795 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1154,Z5748,Z1154,Z1154⟩,⟨Z2377,(R (R Z7254 u98 98) u116 116),Z2377,Z2377⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z334 79),(R Z4987 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1395 26),Z6190,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2574 113),(R Z7510 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3589⟩,⟨⟨(R u15 Z634 15),(R Z5216 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6496 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2871,Z3830⟩,⟨⟨(R u15 Z765 15),(R (R Z5407 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2050,Z7056,Z2050,Z2050⟩,(R u127 Z3152 127),(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4846,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1208 u20 20) u22 22),Z5854,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u102 Z2394 102),(R (R Z7315 u88 88) u108 108),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3323⟩,⟨⟨(R u68 Z390 68),(R Z5051 u76 76),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6240 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z7564 u88 88) u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3637⟩,⟨⟨Z694,(R Z5289 u20 20),Z694,Z694⟩,⟨Z1655,(R Z6610 u108 108),Z1655,Z1655⟩,(R u122 (R u113 Z2940 113) 122),Z3879⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5443,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2121,(R Z7118 u98 98),Z2121,Z2121⟩,Z3201,Z4482⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4906 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1290 26),Z6056,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2478,(R Z7395 u116 116),Z2478,Z2478⟩,Z3434⟩,⟨⟨Z459,(R (R Z5087 u22 22) u86 86),Z459,Z459⟩,⟨Z1481,Z6336,Z1481,Z1481⟩,⟨(R u113 Z2745 113),(R (R Z7668 u104 104) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩,⟨⟨(R u15 Z726 15),(R (R Z5323 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1894 u38 38),Z6889,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3018,Z4018⟩,⟨⟨(R Z941 u20 20),Z5494,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2248,(R Z7181 u104 104),Z2248,Z2248⟩,(R u63 Z3234 63),Z4678⟩⟩,⟨⟨⟨Z275,(R (R (R Z4946 u22 22) u76 76) u86 86),Z275,Z275⟩,⟨Z1356,(R Z6144 u104 104),Z1356,Z1356⟩,⟨(R u113 Z2529 113),(R Z7451 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3496⟩,⟨⟨(R u79 Z551 79),Z5181,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1513 26),(R Z6412 u98 98),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u63 Z2814 63),(R (R Z7743 u98 98) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3764⟩,⟨⟨(R u79 Z748 79),(R (R Z5361 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z6961 u98 98),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,Z3079,Z4158⟩,⟨⟨Z1063,Z5606,Z1063,Z1063⟩,⟨Z2329,Z7215,Z2329,Z2329⟩,(R u127 Z3256 127),(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1176 u88 88),Z5824,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2381 106),(R (R Z7275 u104 104) u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z346 79),(R Z5008 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,Z6204,Z1401,Z1401⟩,⟨(R u49 Z2598 49),(R (R Z7519 u88 88) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3596⟩,⟨⟨(R u79 Z648 79),(R Z5236 u20 20),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6540 u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2883,Z3858⟩,⟨⟨(R u79 Z786 79),(R (R Z5411 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2056 u36 36) u38 38),Z7071,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u127 Z3163 127),(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4856,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u26 Z1242 26),Z5860,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7333 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3372⟩,⟨⟨(R u1 Z415 1),(R Z5070 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,(R Z6256 u98 98),Z1452,Z1452⟩,⟨(R u49 Z2705 49),(R (R Z7594 u98 98) u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3665⟩,⟨⟨Z702,(R Z5302 u20 20),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6643 u104 104) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2953 113),Z3883⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5458,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u122 (R u106 Z2168 106) 122),(R (R Z7130 u98 98) u104 104),(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,Z3211,Z4502⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4926 u20 20) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1296 26),(R Z6084 u108 108),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2503 u108 108),(R (R Z7404 u88 88) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3456⟩,⟨⟨(R Z481 u42 42),Z5099,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1495,(R Z6359 u88 88),Z1495,Z1495⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7685 u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3729⟩,⟨⟨(R u15 Z731 15),(R (R Z5340 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1901 102),Z6906,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u63 Z3037 63),Z4038⟩,⟨⟨(R Z964 u67 67),Z5498,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z7192 u98 98),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,(R u63 Z3239 63),Z4714⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1364,(R Z6158 u116 116),Z1364,Z1364⟩,⟨(R u113 Z2534 113),(R Z7489 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩,⟨⟨Z578,Z5190,Z578,Z578⟩,⟨Z1530,(R Z6438 u116 116),Z1530,Z1530⟩,⟨(R u127 Z2837 127),(R (R Z7752 u98 98) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3774⟩,⟨⟨(R u79 Z752 79),(R (R Z5368 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R Z6996 u98 98) u108 108),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,(R Z3094 u58 58),(R (R (R Z4191 u20 20) u22 22) u86 86)⟩,⟨⟨(R Z1071 u86 86),Z5648,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2345,(R Z7233 u108 108),Z2345,Z2345⟩,(R u127 Z3260 127),Z4766⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4809,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,Z5828,Z1181,Z1181⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z7287 u116 116),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,(R u127 Z3297 127)⟩,⟨⟨Z363,(R Z5031 u76 76),Z363,Z363⟩,⟨(R u26 Z1410 26),(R Z6214 u108 108),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2633 113),(R (R Z7527 u88 88) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3616⟩,⟨⟨(R u79 Z659 79),(R Z5245 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1627,(R Z6556 u98 98),Z1627,Z1627⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),Z3864⟩,⟨⟨(R u79 Z793 79),(R (R Z5415 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2105 u42 42),(R (R Z7088 u88 88) u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3175,(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u76 76),Z4881,(R (R u68 (R Z188 u67 67) 68) u76 76),(R (R u68 (R Z188 u67 67) 68) u76 76)⟩,⟨Z1277,(R Z5942 u116 116),Z1277,Z1277⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7355 u98 98) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3392⟩,⟨⟨(R u65 Z440 65),(R (R Z5076 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1467,Z6280,Z1467,Z1467⟩,⟨(R u113 Z2727 113),(R Z7627 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3684⟩,⟨⟨Z714,(R Z5310 u20 20),Z714,Z714⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6674 u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u122 Z2992 122),Z3959⟩,⟨⟨(R Z914 u90 90),Z5462,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2189,(R (R Z7155 u104 104) u116 116),Z2189,Z2189⟩,Z3218,Z4542⟩⟩,⟨⟨⟨Z244,(R (R Z4934 u20 20) u76 76),Z244,Z244⟩,⟨(R u26 Z1305 26),Z6104,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u49 Z2510 49),(R Z7416 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3463⟩,⟨⟨Z512,Z5136,Z512,Z512⟩,⟨Z1500,(R Z6388 u88 88),Z1500,Z1500⟩,⟨(R u102 Z2782 102),(R Z7709 u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3746⟩,⟨⟨(R u15 Z737 15),(R (R Z5347 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1911,(R Z6914 u116 116),Z1911,Z1911⟩,(R u127 Z3051 127),(R (R (R Z4058 u22 22) u76 76) u86 86)⟩,⟨⟨(R u68 Z999 68),Z5504,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2300,(R Z7203 u88 88),Z2300,Z2300⟩,(R u127 Z3248 127),(R Z4733 u76 76)⟩⟩,⟨⟨⟨Z300,(R Z4960 u76 76),Z300,Z300⟩,⟨Z1376,Z6172,Z1376,Z1376⟩,⟨Z2541,(R Z7497 u88 88),Z2541,Z2541⟩,Z3547⟩,⟨⟨Z588,(R (R (R Z5197 u20 20) u22 22) u86 86),Z588,Z588⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6456 u98 98),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u127 Z2847 127),(R (R Z7766 u98 98) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3799⟩,⟨⟨(R u79 Z757 79),(R (R Z5372 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2002 u35 35),(R Z7020 u104 104),(R Z2002 u35 35),(R Z2002 u35 35)⟩,(R u122 Z3101 122),(R Z4210 u20 20)⟩,⟨⟨Z1129,Z5705,Z1129,Z1129⟩,⟨Z2352,(R Z7241 u104 104),Z2352,Z2352⟩,(R u63 Z3265 63),(R Z4781 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24582 ok24582)
