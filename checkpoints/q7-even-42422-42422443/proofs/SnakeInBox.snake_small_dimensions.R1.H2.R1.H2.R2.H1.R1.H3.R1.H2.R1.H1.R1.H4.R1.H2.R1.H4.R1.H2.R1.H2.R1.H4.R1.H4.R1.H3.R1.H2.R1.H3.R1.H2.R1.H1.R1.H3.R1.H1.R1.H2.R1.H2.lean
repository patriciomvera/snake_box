import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s27255 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 6510092321) (lf 13422362648) (lf 6510092321) (lf 6510092321)) (node (lf 15772246155) (lf 14966390792) (lf 15772246155) (lf 15772246155)) (node (lf 16309182643) (lf 7305793448880598712356) (lf 16309182643) (lf 16309182643))) (node (node (lf 900799099506311300) (lf 878304192388087836) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1581231) (lf 864776895999770652) (lf 1581231) (lf 1581231)) (node (lf 135804250415315) (lf 860288695843356722) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025499227553884) (lf 111063828348996) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1543675923) (lf 981891932828155950) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 117660629778496) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 884831) (lf 778327) (lf 778327)) (lf 3178765)) (node (node (lf 6107127819) (lf 981902379597906006) (lf 6107127819) (lf 6107127819)) (node (lf 1613893) (lf 1008905279020630068) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820872) (lf 6125057699778824273932) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211591))) (node (node (node (lf 1335443) (lf 107212047581200) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 1135006070465789976) (lf 1466531) (lf 1466531)) (node (lf 16040714443) (lf 1044940126306500620) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 11006738468) (lf 16577781975) (lf 16577781975))) (node (node (lf 7453250302387237781643) (lf 13087653934) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816485367955) (lf 98967723868206) (lf 102816485367955) (lf 102816485367955)) (node (lf 136354476007638) (lf 909834889686761540) (lf 136354476007638) (lf 136354476007638)) (node (lf 2105583) (lf 8560235114981610897478) (lf 2105583) (lf 2105583))) (node (node (lf 14161240211) (lf 1008906383028650038) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 131955220676686) (lf 136352328261814) (lf 136352328261814)) (node (lf 9445746397716005191840) (lf 81372987424776) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3490073)) (node (node (lf 1946329101) (lf 9663873040) (lf 1946329101) (lf 1946329101)) (node (lf 98531217821735768159698950) (lf 1135009369000935482) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 8117459182130410602508) (lf 7315742795) (lf 7315742795)) (lf 3391829))) (node (node (node (lf 11074084997) (lf 981891930814890000) (lf 11074084997) (lf 11074084997)) (node (lf 819750800901554310) (lf 131948912214040) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1974497) (lf 9932627988) (lf 1974497) (lf 1974497)) (node (lf 141303956185273) (lf 101167015591986) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1155205) (lf 13422362659) (lf 1155205) (lf 1155205)) (node (lf 3825639445) (lf 109963242962996) (lf 3825639445) (lf 3825639445)) (node (lf 138003407855771) (lf 13289119814) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067553) (lf 1044953874899468370) (lf 8658067553) (lf 8658067553))) (node (node (lf 98966046916740) (lf 1116999922454822970) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389140539) (lf 136354475212896) (lf 8389140539) (lf 8389140539)) (node (lf 1990819) (lf 972885280778911752) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 270359) (lf 117657408552976) (lf 270359) (lf 270359)) (node (lf 1477237857281687620) (lf 1008919572671791182) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7584211047) (lf 93468420816916) (lf 7584211047) (lf 7584211047)) (lf 3440993))) (node (node (node (lf 11208302727) (lf 109964249595928) (lf 11208302727) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 136349911810076) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 14966620196) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255266875) (lf 8560181064089500958776) (lf 8255266875) (lf 8255266875))) (node (node (lf 7600842263877932630150) (lf 16107044899) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730988573316399126) (lf 131953610063926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057693) (lf 120960776134748) (lf 68725987057693) (lf 68725987057693)) (lf 17248821441)) (node (node (lf 13745439023113) (lf 1117002671837872200) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564855) (lf 837768492375031860) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 8560235080896750436360) (lf 7047274535) (lf 7047274535)) (lf 3277113)) (node (node (lf 1826971) (lf 1116971880478834704) (lf 1826971) (lf 1826971)) (node (lf 15638143177) (lf 860264503768612872) (lf 15638143177) (lf 15638143177)) (node (lf 1657395039200723052) (lf 8117513229723985657876) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3244397)))) (node (node (node (node (lf 286731) (lf 3441021) (lf 286731) (lf 286731)) (node (lf 12953329809) (lf 14630469656) (lf 12953329809) (lf 12953329809)) (node (lf 1663117) (lf 860280996711710732) (lf 1663117) (lf 1663117)) (node (lf 8121147495) (lf 972886382169604132) (lf 8121147495) (lf 8121147495))) (node (node (lf 1138699) (lf 927848736091652124) (lf 1138699) (lf 1138699)) (node (lf 1974465) (lf 9298059818845317169180) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 990896933328093234) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754468946140) (lf 1044953873959944260) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 5570224147) (lf 864790095440904244) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023605) (lf 136352327729216) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827031) (lf 7231754255613330292744) (lf 1827031) (lf 1827031)) (lf 3375377)) (node (node (lf 12550643867) (lf 1008926174237950042) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565910645915652) (lf 9298140896832749518900) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803303) (lf 972868788372684812) (lf 136905372803303) (lf 136905372803303)) (lf 3375433))) (node (node (node (lf 872488965) (lf 10939924496) (lf 872488965) (lf 872488965)) (node (lf 1315106069256880132) (lf 864793387331960856) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092016033906830) (lf 14966423564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2039929) (lf 107763280150566) (lf 2039929) (lf 2039929))) (node (node (lf 9887580933094851559428) (lf 12214255651) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6863008549520194945170) (lf 109962840309806) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 1044942878508122180) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 8560280150977884684358) (lf 2056431) (lf 2056431))) (node (node (lf 29139004497941) (lf 1116999922186387510) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959775259) (lf 14630469716) (lf 3959775259) (lf 3959775259)) (node (lf 1892581) (lf 8117306057544056471560) (lf 1892581) (lf 1892581)) (lf 3408159)) (node (node (lf 85837127537679366701088780) (lf 6641530507245635469328) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023109831) (lf 963875879145603136) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 115458116829196) (lf 16040943787) (lf 16040943787)) (lf 3424599))) (node (node (node (lf 13221601413) (lf 1116999919636250640) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 95667980976156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16175079569) (lf 860280998322323492) (lf 16175079569) (lf 16175079569)) (node (lf 1153058410315186360) (lf 115460666966066) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1140973575) (lf 13826023502) (lf 1140973575) (lf 1140973575)) (node (lf 99517816152213) (lf 123157382692916) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675162) (lf 990902981514461258) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034753) (lf 127557442535506) (lf 8658034753) (lf 8658034753))) (node (node (lf 1677910035) (lf 963875884313002048) (lf 1677910035) (lf 1677910035)) (node (lf 4362510365) (lf 138555109113976) (lf 4362510365) (lf 4362510365)) (node (lf 7047258181) (lf 107761266884616) (lf 7047258181) (lf 7047258181)) (lf 3162411)) (node (node (lf 516123) (lf 136349106503696) (lf 516123) (lf 516123)) (node (lf 119310502125765) (lf 1135026961187029076) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194319) (lf 7748515297854340235284) (lf 16175194319) (lf 16175194319)) (lf 3539297))) (node (node (node (lf 11208417415) (lf 117660831105048) (lf 11208417415) (lf 11208417415)) (node (lf 11409850508) (lf 7084360458003596869660) (lf 11409850508) (lf 11409850508)) (node (lf 51132995624981) (lf 14966636582) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599003) (lf 118759604715576) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035172900632860393480) (lf 16643981347) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107859607) (lf 109963645616186) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 1827032) (lf 139103322218715) (lf 139103322218715)) (lf 3195139)) (node (node (lf 10330320810210796666888) (lf 981897981551394894) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953526433) (lf 7379562419573154644020) (lf 12953526433) (lf 12953526433)) (node (lf 15638257863) (lf 118756383490056) (lf 15638257863) (lf 15638257863)) (lf 3375425)) (node (node (lf 1564815) (lf 9298167898639304491024) (lf 1564815) (lf 1564815)) (node (lf 8560262138234951729288) (lf 860285394489851912) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175194345) (lf 14496727060) (lf 16175194345) (lf 16175194345)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 16912449560) (lf 1335331) (lf 1335331)) (node (lf 1810573) (lf 860288693293219852) (lf 1810573) (lf 1810573)) (node (lf 7986896951) (lf 108862657576996) (lf 7986896951) (lf 7986896951))) (node (node (lf 2885804043) (lf 981891931620196380) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 1116978477548601372) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 11945893938) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056887) (lf 1044942872938086468) (lf 1056887) (lf 1056887))) (node (node (lf 82814444134824463330082835) (lf 878304194132918326) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115288719541) (lf 117661166649416) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457348640) (lf 8559919828922833928200) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522833)) (node (node (lf 12550627467) (lf 1080987068958376032) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 8855301946572114755638) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 972878683977482252) (lf 136905372803273) (lf 136905372803273)) (lf 3244363))) (node (node (node (lf 1409392645) (lf 878301992559493136) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 1080969471201902616) (lf 15369412773) (lf 15369412773)) (node (lf 1695889) (lf 1004410478975811604) (lf 1695889) (lf 1695889)) (node (lf 1693423836756623416) (lf 120957419880486) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1206980094170578948) (lf 12482723875) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8929061901273685835922) (lf 119858445107246) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 13154115652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 13288439878) (lf 2023647) (lf 2023647))) (node (node (lf 46732801187861) (lf 927848738104918074) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001260109979) (lf 16912449620) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 7231952413996934955016) (lf 1876131) (lf 1876131)) (lf 3522847)) (node (node (lf 121506840682645) (lf 95667175669776) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 9298140903429819285568) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1126030764498567338) (lf 14496661516) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3359067))) (node (node (node (lf 7231862348606289805445) (lf 1335320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736881380117200906) (lf 105563585773596) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 63228026200147) (lf 891802890870972452) (lf 63228026200147) (lf 63228026200147)) (node (lf 1153058409375531192) (lf 11946262578) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 9731956875) (lf 14362001443) (lf 9731956875) (lf 9731956875)) (node (lf 101167217918100) (lf 102266795671606) (lf 101167217918100) (lf 101167217918100)) (node (lf 53332555817045) (lf 13557555274) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050873) (lf 15571026024) (lf 17249050873) (lf 17249050873))) (node (node (lf 3691175955) (lf 1116999922857476160) (lf 3691175955) (lf 3691175955)) (node (lf 1423172670513905692) (lf 7084369478396991160372) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 6778560549) (lf 8117459179931387346952) (lf 6778560549) (lf 6778560549)) (lf 3326251)) (node (node (lf 1319067) (lf 810727103401459728) (lf 1319067) (lf 1319067)) (node (lf 13490512009) (lf 1117024657037197396) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 107762072190996) (lf 16040911023) (lf 16040911023)) (lf 3309923))) (node (node (node (lf 1122313) (lf 131954482479128) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 8264952078723155656732) (lf 11745452199) (lf 11745452199)) (node (lf 12544200348022960848916) (lf 891817740988891178) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16846250203) (lf 12348915768) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224996691971784712) (lf 16912449571) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651925158) (lf 119859250413626) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 14764728412) (lf 139103053766813) (lf 139103053766813)) (lf 3318163)) (node (node (lf 10330428900450345582600) (lf 117660831105108) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 565315) (lf 9150449850652492824628) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 120955406614536) (lf 16577781959) (lf 16577781959)) (lf 3522881)) (node (node (lf 2214830097) (lf 864776894657298456) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 909832137216704520) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974505) (lf 127553281785876) (lf 1974505) (lf 1974505)) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 1335363) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 98961684070424) (lf 417827) (lf 417827)) (node (lf 12322920488879339946054) (lf 945860934504169484) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16712130775) (lf 118758262538276) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476787339) (lf 1116999920441557020) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 9150593952646429409308) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136903762043081) (lf 105015709368376) (lf 136903762043081) (lf 136903762043081)) (node (lf 974959) (lf 8117477228414757322822) (lf 974959) (lf 974959))) (node (node (lf 14161191059) (lf 927848737836482614) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897460) (lf 136352864600136) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305049) (lf 7305577260705321746440) (lf 15101305049) (lf 15101305049)) (lf 3326229)) (node (node (lf 1286173) (lf 1117024662070427760) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848834) (lf 8265006138411358617658) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117020816129425608) (lf 972885281047347212) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440975))) (node (node (node (lf 4630683653) (lf 900827137522073616) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 113255335444504) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16175079631) (lf 1004413777510744084) (lf 16175079631) (lf 16175079631)) (node (lf 136905775456473) (lf 107763548586026) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537279629) (lf 12885426211) (lf 10537279629) (lf 10537279629)) (node (lf 3557187621) (lf 138550143057966) (lf 3557187621) (lf 3557187621)) (node (lf 121510733439131) (lf 990900782491205702) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445859000902036996286) (lf 120959835799626) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 99516339626117) (lf 1008908582051905594) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998078618) (lf 123159932829786) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892515) (lf 8560117987306438590472) (lf 1892515) (lf 1892515)) (lf 3260709)) (node (node (lf 990879889489084564) (lf 105562780467216) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259987013) (lf 927851480038883400) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639378441600868458) (lf 127552744914956) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3342685))) (node (node (node (lf 4764803079) (lf 107214597963800) (lf 4764803079) (lf 4764803079)) (node (lf 12550758539) (lf 117658213859356) (lf 12550758539) (lf 12550758539)) (node (lf 63228026183699) (lf 105014367191076) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389615675) (lf 8560172056890246201400) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222795) (lf 14631067738) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 12214501430) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294557) (lf 122609640243282) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018097) (lf 15570141288) (lf 17249018097) (lf 17249018097))) (node (node (lf 12282159239) (lf 963880284506996808) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 9150404814656219037748) (lf 516151) (lf 516151)) (node (lf 127558718357668) (lf 8117477194329896861704) (lf 127558718357668) (lf 127558718357668)) (lf 3326259)) (node (node (lf 1826977) (lf 8265006115321614434320) (lf 1826977) (lf 1826977)) (node (lf 15638012101) (lf 9298240000213807661152) (lf 15638012101) (lf 15638012101)) (node (lf 62129856946281) (lf 108861583835156) (lf 62129856946281) (lf 62129856946281)) (lf 3228009))) (node (node (node (lf 9740205138888510980100) (lf 10940022812) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 7379535384781250838556) (lf 16040452263) (lf 16040452263)) (node (lf 12617996332616565440534) (lf 105014769844266) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2072701) (lf 8117459212916736180292) (lf 2072701) (lf 2072701))) (node (node (lf 1187981) (lf 878301994572759086) (lf 1187981) (lf 1187981)) (node (lf 1515577) (lf 138550948364346) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 15570821224) (lf 16980353181) (lf 16980353181)) (lf 3211529)) (node (node (lf 6107144219) (lf 123158389325908) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 8855337974269622157364) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 6051198665889813790732) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 4362346521) (lf 12080021528) (lf 4362346521) (lf 4362346521)) (node (lf 14698537163) (lf 105012488142856) (lf 14698537163) (lf 14698537163)) (node (lf 16577880275) (lf 747687705345048612) (lf 16577880275) (lf 16577880275)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 13825064984) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 860268902083624972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1126035163082014898) (lf 972885282657959972) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 109960357789828) (lf 864780749122306076) (lf 109960357789828) (lf 109960357789828)) (node (lf 1433745) (lf 8265006121918684200988) (lf 1433745) (lf 1433745)) (node (lf 119311441748119) (lf 882810542271004722) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754468946140) (lf 972892981386952772) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1812111379) (lf 1008913530592428078) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023607) (lf 119859653066816) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 1826924) (lf 778319) (lf 778319)) (lf 3244301)) (node (node (lf 6107389979) (lf 1008923977362178134) (lf 6107389979) (lf 6107389979)) (node (lf 11953868501719538221060) (lf 1080962874132299828) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282196226605860044900) (lf 7231862344203410636812) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3227975))) (node (node (node (lf 1597587) (lf 734172510832263184) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 864791188308672536) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 105012756578316) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 97867675353126) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 12080930868) (lf 1155085) (lf 1155085)) (node (lf 133603213615283) (lf 100067235512366) (lf 133603213615283) (lf 133603213615283)) (node (lf 136354006221000) (lf 945863686705791044) (lf 136354006221000) (lf 136354006221000)) (node (lf 2105567) (lf 990910678565617734) (lf 2105567) (lf 2105567))) (node (node (lf 14161436819) (lf 1008913531129298998) (lf 14161436819) (lf 14161436819)) (node (lf 136352328261812) (lf 136353267253326) (lf 136352328261812) (lf 136352328261812)) (node (lf 876645) (lf 7231862342004387381256) (lf 876645) (lf 876645)) (lf 3522841)) (node (node (lf 51129237020685) (lf 864770297587499024) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393167559) (lf 9298140900131284402234) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 8560181039900245147660) (lf 7315742763) (lf 7315742763)) (lf 3424597))) (node (node (node (lf 13221568645) (lf 1008913528579162128) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652258) (lf 138546787287064) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1843345) (lf 12819005460) (lf 1843345) (lf 1843345)) (node (lf 141303956054201) (lf 107764085456946) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1286285) (lf 13423108168) (lf 1286285) (lf 1286285)) (node (lf 3557072917) (lf 113261777895476) (lf 3557072917) (lf 3557072917)) (node (lf 138003407790235) (lf 13288333382) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067521) (lf 14497235026) (lf 8658067521) (lf 8658067521))) (node (node (lf 810733704834072708) (lf 1135009371618508858) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959857181) (lf 138553498501216) (lf 3959857181) (lf 3959857181)) (node (lf 8929278100447367282850) (lf 8117450172732132589576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227943)) (node (node (lf 270351) (lf 119856431841296) (lf 270351) (lf 270351)) (node (lf 1477220814650114056) (lf 1117005965339295822) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584211023) (lf 97866467393556) (lf 7584211023) (lf 7584211023)) (lf 3473761))) (node (node (node (lf 13355786375) (lf 113262784528408) (lf 13355786375) (lf 13355786375)) (node (lf 1400997) (lf 138548935098396) (lf 1400997) (lf 1400997)) (node (lf 1089990970752647314) (lf 122606687453222) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255135803) (lf 108863999754296) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187857) (lf 16107462768) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 136351656640566) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556701) (lf 14967046252) (lf 68725718556701) (lf 68725718556701)) (lf 9482761497348356702400)) (node (node (lf 31337759301653) (lf 1135017070347386952) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564847) (lf 7896044232040197341236) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 115457848393736) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 1237135) (lf 1134986279256752144) (lf 1237135) (lf 1237135)) (node (lf 14564270217) (lf 1004384089891045384) (lf 14564270217) (lf 14564270217)) (node (lf 1657395039200723048) (lf 115458653700116) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3342701)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 15033171992) (lf 15100813457) (lf 15100813457)) (node (lf 14832722117) (lf 1004396184787566604) (lf 14832722117) (lf 14832722117)) (node (lf 8121147479) (lf 8117459195324550135844) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812045835) (lf 89620667334684) (lf 1812045835) (lf 1812045835)) (node (lf 1974417) (lf 9298086840443081441308) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061571270) (lf 1044940128856637490) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980590812) (lf 14497120324) (lf 16980590812) (lf 16980590812))) (node (node (lf 3422773267) (lf 1008905283517022260) (lf 3422773267) (lf 3422773267)) (node (lf 66524279119897) (lf 138551351017536) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827023) (lf 7305541231908302716936) (lf 1827023) (lf 1827023)) (lf 3440913)) (node (node (lf 14698127515) (lf 1008926176385433690) (lf 14698127515) (lf 14698127515)) (node (lf 15369576645) (lf 8855446060660679245876) (lf 15369576645) (lf 15369576645)) (node (lf 136904835915977) (lf 93467883945996) (lf 136904835915977) (lf 136904835915977)) (lf 3424585))) (node (node (node (lf 1409359877) (lf 9664225296) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 1135009369000722456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695945) (lf 860280997248581652) (lf 1695945) (lf 1695945)) (node (lf 66528440295481) (lf 972886382303821862) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9887580933094851559428) (lf 12215148598) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061901273753084066) (lf 113261375242286) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398278219) (lf 107764958199876) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 120959567364166) (lf 2056415) (lf 2056415))) (node (node (lf 46731190542357) (lf 1135014320695902262) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124557991190806554) (lf 15033172052) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925349) (lf 8560027915313891016712) (lf 1925349) (lf 1925349)) (lf 3440927)) (node (node (lf 86322065875085) (lf 702640712344371216) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 1008911876090396736) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 990910674673303564) (lf 16846250187) (lf 16846250187)) (lf 3473751))) (node (node (node (lf 11074183301) (lf 1135014318145765392) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 98966515908636) (lf 1400875) (lf 1400875)) (node (lf 1080987069697294480) (lf 860285396368900132) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1153058410315055288) (lf 14496972850) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3154255887) (lf 688163) (lf 3154255887) (lf 3154255887)) (node (lf 101716973625493) (lf 131953475846196) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029609626) (lf 1044946177043005514) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969249) (lf 1044956074325377116) (lf 8657969249) (lf 8657969249))) (node (node (lf 1677910023) (lf 1008911880586788928) (lf 1677910023) (lf 1677910023)) (node (lf 8389140533) (lf 8264952088618760306734) (lf 8389140533) (lf 8389140533)) (node (lf 7047258149) (lf 7453376393276635529224) (lf 7047258149) (lf 7047258149)) (lf 3195179)) (node (node (lf 188431) (lf 138548129792016) (lf 188431) (lf 188431)) (node (lf 128106595147973) (lf 1080987063388209236) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943823) (lf 972885281584218132) (lf 16040943823) (lf 16040943823)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 119859854393368) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 7379508363183486566428) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 860285396771553322) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 14497022008) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035172900632860393480) (lf 16644333688) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669479) (lf 113262180548666) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 1044956072647655516) (lf 123709890977949) (lf 123709890977949)) (lf 3219847)) (node (node (lf 10330428900450345598996) (lf 1008919579315667022) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 17248559289) (lf 864790090139303988) (lf 17248559289) (lf 17248559289)) (node (lf 15638257831) (lf 14496628744) (lf 15638257831) (lf 15638257831)) (lf 3440961)) (node (node (lf 8191210140627507527822) (lf 10469212184) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 882810539452432392) (lf 1663051) (lf 1663051)) (node (lf 1974511) (lf 8560280123490093989908) (lf 1974511) (lf 1974511)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 819754091852234776) (lf 303139) (lf 303139)) (node (lf 120959836651660) (lf 882810539720867852) (lf 120959836651660) (lf 120959836651660)) (node (lf 7986667575) (lf 972888581192892452) (lf 7986667575) (lf 7986667575))) (node (node (lf 2885902347) (lf 1008895937198424092) (lf 2885902347) (lf 2885902347)) (node (lf 63225878470707) (lf 1134992876326518812) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798001593970114710) (lf 12819251250) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 127556503011396) (lf 1056879) (lf 1056879))) (node (node (lf 10134659219) (lf 864791194952532022) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297269) (lf 119860189937736) (lf 136901614297269) (lf 136901614297269)) (node (lf 12987084341976450695200) (lf 76974940848136) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3391763)) (node (node (lf 14698111115) (lf 1117015865977405536) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 9150449851752004452406) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052579048063176) (lf 101164465455116) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293515))) (node (node (node (lf 2483134469) (lf 837759150552727568) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 1116998268757737496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15101190345) (lf 891817739512496148) (lf 15101190345) (lf 15101190345)) (node (lf 1693419988264484920) (lf 97867943788586) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1206980094371930116) (lf 12483584058) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1482805) (lf 123156980039726) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357895706) (lf 14966882372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023615) (lf 1044953874362597450) (lf 2023615) (lf 2023615))) (node (node (lf 83417800140907063963435012) (lf 107214866645050) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138001260044443) (lf 123159664394326) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 7305739390291907379208) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 121506572181645) (lf 98965710602256) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466154191170060422) (lf 8855446067257749012544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930667) (lf 8560280119092047478796) (lf 68727060930667) (lf 68727060930667)) (lf 3391835))) (node (node (node (lf 1105927) (lf 548888) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 109961632350236) (lf 12550791339) (lf 12550791339)) (node (lf 63228026216531) (lf 891817740586237988) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056315) (lf 7305793459875714990136) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 14362632278) (lf 9731956871) (lf 9731956871)) (node (lf 99517749035156) (lf 105565330604086) (lf 99517749035156) (lf 99517749035156)) (node (lf 68725987057755) (lf 13556768842) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050865) (lf 1769580) (lf 17249050865) (lf 17249050865))) (node (node (lf 5838921751) (lf 1135012670153392192) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 819754093865517108) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 891787500258377736) (lf 15638241477) (lf 15638241477)) (lf 3359023)) (node (node (lf 1319063) (lf 8264952072126085890064) (lf 1319063) (lf 1319063)) (node (lf 128107668906183) (lf 1135043453861691476) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040714415) (lf 7748524305053594992660) (lf 16040714415) (lf 16040714415)) (lf 3342691))) (node (node (node (lf 13745036271623) (lf 136352529055768) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745452175) (lf 9297969746852769595420) (lf 11745452175) (lf 11745452175)) (node (lf 1531274456545771540) (lf 909832139498405930) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16846250171) (lf 7453376426261984362564) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224996691971768328) (lf 16912769148) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653869361651925142) (lf 123157785346106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386013) (lf 14967079004) (lf 16980386013) (lf 16980386013)) (lf 3326211)) (node (node (lf 1269787) (lf 119857706909780) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 9298023803242437673012) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 1044909887589253128) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 4362346525) (lf 1008892084880637976) (lf 4362346525) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 122610043125768) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2105585) (lf 9932996628) (lf 2105585) (lf 2105585)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 117660831105059) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 1008905279020367896) (lf 1351843) (lf 1351843)) (node (lf 12322920488879339945998) (lf 122610043158540) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130743) (lf 14496858148) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476885643) (lf 1134996726765027356) (lf 11476885643) (lf 11476885643)) (node (lf 102816619602099) (lf 9298167905236374257692) (lf 102816619602099) (lf 102816619602099)) (node (lf 136904298930377) (lf 12819300408) (lf 136904298930377) (lf 136904298930377)) (node (lf 115457138689183988937637950) (lf 8560199086184591867974) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013723795) (lf 107214598209590) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780468) (lf 138551887888456) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709890961569) (lf 7748299118475156291592) (lf 123709890961569) (lf 123709890961569)) (lf 3375385)) (node (node (lf 1946378253) (lf 1135039060579942512) (lf 1946378253) (lf 1946378253)) (node (lf 98530627489893313900199942) (lf 9298023806540972556346) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621465800) (lf 8560172032700990390284) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3457359))) (node (node (node (lf 4630814725) (lf 927848735286345744) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360903) (lf 117653516222488) (lf 100617059360903) (lf 100617059360903)) (node (lf 1843401) (lf 1004423673115541524) (lf 1843401) (lf 1843401)) (node (lf 136905775456441) (lf 111062083518506) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537279629) (lf 12886237248) (lf 10537279629) (lf 10537279629)) (node (lf 3557187605) (lf 100067638165556) (lf 3557187605) (lf 3557187605)) (node (lf 138003542139035) (lf 1044943978019749958) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105473) (lf 127556905664586) (lf 2105473) (lf 2105473))) (node (node (lf 810733704834072708) (lf 1008913531397734458) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998013082) (lf 131956025983066) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990891) (lf 101164197019656) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 990879889489084556) (lf 109960827043856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 40136939708425) (lf 8043708267617806041160) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441399517284) (lf 9396125708) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 107214866432024) (lf 4765048839) (lf 4765048839)) (node (lf 15772115115) (lf 119857237147676) (lf 15772115115) (lf 15772115115)) (node (lf 133605361377491) (lf 122606553235492) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332443) (lf 107764488110136) (lf 8255332443) (lf 8255332443))) (node (node (lf 13892706443) (lf 14631329882) (lf 13892706443) (lf 13892706443)) (node (lf 93694038668630720082395158) (lf 117659958689846) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605853) (lf 14094426194) (lf 68725718605853) (lf 68725718605853)) (lf 17249018081)) (node (node (lf 14429642887) (lf 981894683016511560) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 7084387492795500675124) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 8560199052099731406856) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 1269911) (lf 900799095949033488) (lf 1269911) (lf 1269911)) (node (lf 13490495625) (lf 9298276029010826690656) (lf 13490495625) (lf 13490495625)) (node (lf 70926084186217) (lf 972888580119150612) (lf 70926084186217) (lf 70926084186217)) (lf 3309929))) (node (node (node (lf 9740205143286557491204) (lf 10469531676) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040452239) (lf 8264979100320919928860) (lf 16040452239) (lf 16040452239)) (node (lf 12618104422856248672278) (lf 12819185706) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732019293) (lf 8560181070686570725444) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1187977) (lf 927848737299611694) (lf 1187977) (lf 1187977)) (node (lf 35737953558581) (lf 109964048269376) (lf 35737953558581) (lf 35737953558581)) (node (lf 1135030266232520860) (lf 15570108511) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3227913)) (node (node (lf 3959644179) (lf 131954482479188) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 9298059832039456702516) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 972858892767887372) (lf 66528037642343) (lf 66528037642343)) (lf 3293509)) (node (node (lf 6509830169) (lf 12214255640) (lf 6509830169) (lf 6509830169)) (node (lf 15772278987) (lf 122604674187272) (lf 15772278987) (lf 15772278987)) (node (lf 16577880243) (lf 97867541135396) (lf 16577880243) (lf 16577880243)) (lf 3506553))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 12953329821) (lf 688152) (lf 12953329821) (lf 12953329821)) (node (lf 1663173) (lf 1004384090159480844) (lf 1663173) (lf 1663173)) (node (lf 2023543) (lf 8560172045895129923620) (lf 2023543) (lf 2023543))) (node (node (lf 109960827576454) (lf 900827138327379996) (lf 109960827576454) (lf 109960827576454)) (node (lf 1974447) (lf 9150449837458353291292) (lf 1974447) (lf 1974447)) (node (lf 135804250415303) (lf 891817741525762098) (lf 135804250415303) (lf 135804250415303)) (node (lf 17181942010) (lf 115461874925636) (lf 17181942010) (lf 17181942010))) (node (node (lf 3422724115) (lf 1080971124630487086) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 123158187999296) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 5460866824533992112136) (lf 1843423) (lf 1843423)) (lf 3293453)) (node (node (lf 10537361555) (lf 1080981571400237142) (lf 10537361555) (lf 10537361555)) (node (lf 11953940559313576148996) (lf 1135006070466052148) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960349040712) (lf 7305649320498383061004) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 878287698908119056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1315079680977813508) (lf 1080963973643681816) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 13893165199) (lf 12818939916) (lf 13893165199) (lf 13893165199)) (node (lf 16577650871) (lf 972878685722312742) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944059559947) (lf 12080144436) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816619585683) (lf 102266258800686) (lf 102816619585683) (lf 102816619585683)) (node (lf 1117015867454570696) (lf 122610043617348) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105535) (lf 1044953874094161990) (lf 2105535) (lf 2105535))) (node (node (lf 1220629) (lf 1080963977066709046) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 138552290541646) (lf 1531963) (lf 1531963)) (node (lf 942115) (lf 7305649318299359805448) (lf 942115) (lf 942115)) (lf 3391773)) (node (node (lf 6241361941) (lf 1008885487810838544) (lf 6241361941) (lf 6241361941)) (node (lf 127008023060679) (lf 9298167921729048674362) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 108861046964236) (lf 7181262891) (lf 7181262891)) (lf 3359063))) (node (node (node (lf 10000375941) (lf 1080953530431176720) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1008926169741606936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1974417) (lf 9932890132) (lf 1974417) (lf 1974417)) (node (lf 136904835801273) (lf 108863597101106) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1171471) (lf 13422362691) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 12080283700) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675210) (lf 14966898758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034801) (lf 8560280157574954451026) (lf 8658034801) (lf 8658034801))) (node (node (lf 98966516703364) (lf 927847087293972544) (lf 98966516703364) (lf 98966516703364)) (node (lf 8389091381) (lf 136355548954736) (lf 8389091381) (lf 8389091381)) (node (lf 1876069) (lf 8560172030501967134728) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 221207) (lf 123154966773776) (lf 221207) (lf 221207)) (node (lf 1477237857281687560) (lf 1008923970718318676) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7584210991) (lf 101165002326036) (lf 7584210991) (lf 7584210991)) (lf 3490145))) (node (node (node (lf 11208351879) (lf 13086916632) (lf 11208351879) (lf 11208351879)) (node (lf 1400973) (lf 6641611578635998052380) (lf 1400973) (lf 1400973)) (node (lf 8929206034056095482002) (lf 12819152934) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 115461069619256) (lf 16980599027) (lf 16980599027))) (node (node (lf 9346855575561) (lf 16107044931) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957911) (lf 138550679928886) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492374438441861148) (lf 1769663) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3162371)) (node (node (lf 31337759301641) (lf 113262784577614) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581121) (lf 8264979113515059462196) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 990910674404868104) (lf 16040927463) (lf 16040927463)) (lf 3244349)) (node (node (lf 1564823) (lf 8265123208911926280208) (lf 1564823) (lf 1564823)) (node (lf 15638012041) (lf 860277697908342792) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200706664) (lf 990910675210174484) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 15101075617) (lf 16107044888) (lf 15101075617) (lf 15101075617)) (node (lf 1810629) (lf 860285394758287372) (lf 1810629) (lf 1810629)) (node (lf 8121147447) (lf 8560181053094384680996) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885787659) (lf 107212853379100) (lf 2885787659) (lf 2885787659)) (node (lf 16174817425) (lf 981870486714220572) (lf 16174817425) (lf 16174817425)) (node (lf 8191327264458147414166) (lf 105015306715186) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17181941980) (lf 8560280149878373056580) (lf 17181941980) (lf 17181941980))) (node (node (lf 5570256915) (lf 1008913530995081268) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023577) (lf 113263120072776) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843297) (lf 972854494452875272) (lf 1843297) (lf 1843297)) (lf 3457297)) (node (node (lf 12550627475) (lf 1080983770423492698) (lf 12550627475) (lf 12550627475)) (node (lf 15369543813) (lf 9298167918430513791028) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803301) (lf 7231925394598193938444) (lf 136905372803301) (lf 136905372803301)) (lf 3162443))) (node (node (node (lf 2483101701) (lf 13087408144) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 105558753935384) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1843407) (lf 1004396185324437524) (lf 1843407) (lf 1843407)) (node (lf 1693423836756623464) (lf 972888581327110182) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1206973497100812292) (lf 12214362166) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8929043885775664726162) (lf 11677630510) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398212635) (lf 122608700719172) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056383) (lf 1044943972449714246) (lf 2056383) (lf 2056383))) (node (node (lf 46730922074117) (lf 864793393975787578) (lf 46730922074117) (lf 46730922074117)) (node (lf 102816351084699) (lf 16107044948) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 90169080578056) (lf 1990885) (lf 1990885)) (lf 3473695)) (node (node (lf 121506572230805) (lf 8264843985735028801552) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489772093634) (lf 1135012667535818816) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 1044953870201847820) (lf 16846250155) (lf 16846250155)) (lf 3490135))) (node (node (node (lf 13221666949) (lf 107212852920344) (lf 13221666949) (lf 13221666949)) (node (lf 10994736881380318601250) (lf 100066027552796) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1728595) (lf 860288694903832612) (lf 1728595) (lf 1728595)) (node (lf 1121531562716496056) (lf 120958225186866) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5301739535) (lf 688195) (lf 5301739535) (lf 5301739535)) (node (lf 828761849185206420) (lf 136351522422836) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956382669815962) (lf 111063493083210) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 14765719644) (lf 8657969217) (lf 8657969217))) (node (node (lf 3691192343) (lf 1080969474624847936) (lf 3691192343) (lf 3691192343)) (node (lf 8389140509) (lf 8855247898978539700270) (lf 8389140509) (lf 8389140509)) (node (lf 7315693637) (lf 7748524298456525225992) (lf 7315693637) (lf 7315693637)) (lf 3244331)) (node (node (lf 778263) (lf 6641611572038928285712) (lf 778263) (lf 778263)) (node (lf 14564270279) (lf 1117015860944044116) (lf 14564270279) (lf 14564270279)) (node (lf 16040943791) (lf 8560172037099036901396) (lf 16040943791) (lf 16040943791)) (lf 3195235))) (node (node (node (lf 13356032135) (lf 123158389325848) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 810733700471226396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 860288695306485802) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 120958627840056) (lf 16846315739) (lf 16846315739))) (node (node (lf 1224988445433233416) (lf 16643981379) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 100617327796375) (lf 12482936890) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 120959097733212) (lf 16980353243) (lf 16980353243)) (lf 3227907)) (node (node (lf 10330428896601853558792) (lf 1080977173353726030) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1153027620231119008) (lf 8265006135112823734324) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 8560280116893024223240) (lf 16040911047) (lf 16040911047)) (lf 3473729)) (node (node (lf 1318945) (lf 810733698323546136) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 1004410478170505224) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248952553) (lf 990873289130475540) (lf 17248952553) (lf 17248952553)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 837768490630152216) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 891817738975625228) (lf 1695823) (lf 1695823)) (node (lf 16712130803) (lf 115459727441956) (lf 16712130803) (lf 16712130803))) (node (node (lf 5033385995) (lf 1008913529384468508) (lf 5033385995) (lf 5033385995)) (node (lf 63225610002451) (lf 8265123215508996046876) (lf 63225610002451) (lf 63225610002451)) (node (lf 123709622509769) (lf 11946156082) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007735) (lf 13154222148) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 878307492667850806) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 123158724870216) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450695200) (lf 6051198663690790535176) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227925)) (node (node (lf 14698373275) (lf 1135030264486920288) (lf 14698373275) (lf 14698373275)) (node (lf 56630687948871) (lf 1008906378532257846) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621465828) (lf 7305793435686459179020) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342667))) (node (node (node (lf 4630618117) (lf 878304191582781456) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 1135012667535654936) (lf 1368103) (lf 1368103)) (node (lf 16174932169) (lf 1004411578487455764) (lf 16174932169) (lf 16174932169)) (node (lf 13872528070710259417144) (lf 972878685990748202) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537246859) (lf 12482797626) (lf 10537246859) (lf 10537246859)) (node (lf 3825639475) (lf 131953073193006) (lf 3825639475) (lf 3825639475)) (node (lf 121510733439179) (lf 909835989198389318) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 118760812675146) (lf 1958111) (lf 1958111))) (node (node (lf 83418980840616371454885892) (lf 963877535123947578) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855786745484361882) (lf 131955757547606) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990887) (lf 7748461248061741924360) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 720662262378037388) (lf 100065222246416) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489704943750) (lf 9298167925027583557696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 990868891083964428) (lf 68727060930661) (lf 68727060930661)) (lf 3490139))) (node (node (node (lf 1543577607) (lf 1597464) (lf 1543577607) (lf 1543577607)) (node (lf 11745452171) (lf 113260167282716) (lf 11745452171) (lf 11745452171)) (node (lf 50033618214931) (lf 122610043355172) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615731) (lf 7748515317645549535288) (lf 8389615731) (lf 8389615731))) (node (node (lf 11745239183) (lf 14362001475) (lf 11745239183) (lf 11745239183)) (node (lf 101167217803412) (lf 109963377180726) (lf 101167217803412) (lf 101167217803412)) (node (lf 53332555816989) (lf 14966931530) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050849) (lf 127558113624156) (lf 17249050849) (lf 17249050849))) (node (node (lf 12282159251) (lf 927851487487967304) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 8264961099116549947444) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 108860778528776) (lf 15638241445) (lf 15638241445)) (lf 3457327)) (node (node (lf 1319055) (lf 8855247882485865283600) (lf 1319055) (lf 1319055)) (node (lf 119310502125705) (lf 9298167939321234718810) (lf 119310502125705) (lf 119310502125705)) (node (lf 8855513644349823500462) (lf 8117459186528457113620) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178857))) (node (node (node (lf 13745036271621) (lf 138551552344088) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040452267) (lf 9297978754052024352796) (lf 16040452267) (lf 16040452267)) (node (lf 1531274456545656852) (lf 990896932791222314) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 16846119099) (lf 7748524331441874059332) (lf 16846119099) (lf 16846119099))) (node (node (lf 1187983) (lf 16912449603) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651826838) (lf 131953878499386) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 127556167499880) (lf 15101304989) (lf 15101304989)) (lf 3350935)) (node (node (lf 1946378259) (lf 119859854393428) (lf 1946378259) (lf 1946378259)) (node (lf 614467) (lf 900818887158333492) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 127552476479496) (lf 15503777959) (lf 15503777959)) (lf 3178821)) (node (node (lf 6509830173) (lf 1116978477548142616) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 990896930509520904) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1990771) (lf 7453232293481722200100) (lf 1990771) (lf 1990771)) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 119859854393379) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 1080962874132037656) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339913230) (lf 990896930777956364) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880279) (lf 8560280132286187012132) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624369291) (lf 1134992876326379548) (lf 13624369291) (lf 13624369291)) (node (lf 100617462112403) (lf 9298239962830412316700) (lf 100617462112403) (lf 100617462112403)) (node (lf 1117015867454570696) (lf 14966784056) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105595) (lf 111063962566726) (lf 2105595) (lf 2105595))) (node (node (lf 14161207443) (lf 963877534855512118) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780468) (lf 13825114190) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17248821465) (lf 8117233999950018412552) (lf 17248821465) (lf 17248821465)) (lf 3424537)) (node (node (lf 51129237069837) (lf 1135043458626453624) (lf 51129237069837) (lf 51129237069837)) (node (lf 98531217785703672605851654) (lf 9298059835337991585850) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621449416) (lf 107761535320076) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3490127))) (node (node (node (lf 9463472261) (lf 107212048072720) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 119852807913496) (lf 127005875364007) (lf 127005875364007)) (node (lf 1974473) (lf 105013293449236) (lf 1974473) (lf 1974473)) (node (lf 136905775325369) (lf 14496907306) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187981) (lf 12885450816) (lf 1187981) (lf 1187981)) (node (lf 29140480991253) (lf 102266661453876) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407855819) (lf 108864469827654) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067577) (lf 13556875338) (lf 8658067577) (lf 8658067577))) (node (node (lf 85771907383428) (lf 1080966176089964602) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362559541) (lf 136354072559706) (lf 4362559541) (lf 4362559541)) (node (lf 1925315) (lf 7453367386077380771848) (lf 1925315) (lf 1925315)) (lf 3326245)) (node (node (lf 990878240020267148) (lf 113259361976336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259986953) (lf 8265069196502723313736) (lf 57729259986953) (lf 57729259986953)) (node (lf 1639378441600868452) (lf 90169885884436) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3375457))) (node (node (node (lf 9597689991) (lf 105564055535640) (lf 9597689991) (lf 9597689991)) (node (lf 102816082649227) (lf 123155772080156) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970954113218) (lf 12819136548) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332411) (lf 7748524324844804292664) (lf 8255332411) (lf 8255332411))) (node (node (lf 11745222791) (lf 15033720928) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 119858981978166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057749) (lf 14093639762) (lf 68725987057749) (lf 68725987057749)) (lf 17249018049)) (node (node (lf 14429905047) (lf 1008916280780783688) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 7379535397975390371892) (lf 1581247) (lf 1581247)) (node (lf 7986815079) (lf 111059801817096) (lf 7986815079) (lf 7986815079)) (lf 3424567)) (node (node (lf 1269903) (lf 981863889644453904) (lf 1269903) (lf 1269903)) (node (lf 128107668906181) (lf 9298276037806919712880) (lf 128107668906181) (lf 128107668906181)) (node (lf 13577380161132323242088) (lf 111060607123476) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342697))) (node (node (node (lf 79174032212100) (lf 13087506460) (lf 79174032212100) (lf 79174032212100)) (node (lf 96218744414351) (lf 9297996768450533867548) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248573974) (lf 11409285162) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615725) (lf 891820485607211076) (lf 8389615725) (lf 8389615725))) (node (node (lf 1319057) (lf 107214061338670) (lf 1319057) (lf 1319057)) (node (lf 31339772813337) (lf 113262583201856) (lf 31339772813337) (lf 31339772813337)) (node (lf 794719) (lf 15571083368) (lf 794719) (lf 794719)) (lf 3293449)) (node (node (lf 6107127827) (lf 136352529055828) (lf 6107127827) (lf 6107127827)) (node (lf 1663171) (lf 9298086853637220974644) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 666609717912698892) (lf 66528037642341) (lf 66528037642341)) (lf 3342661)) (node (node (lf 4362346513) (lf 12482723864) (lf 4362346513) (lf 4362346513)) (node (lf 13893197963) (lf 12818907144) (lf 13893197963) (lf 13893197963)) (node (lf 16846315731) (lf 972878685588095012) (lf 16846315731) (lf 16846315731)) (lf 3539321))))) (node (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 14362001432) (lf 15100813469) (lf 15100813469)) (node (lf 1810635) (lf 860277698176778252) (lf 1810635) (lf 1810635)) (node (lf 8121147507) (lf 107763145932836) (lf 8121147507) (lf 8121147507))) (node (node (lf 109960827576452) (lf 927831143905607708) (lf 109960827576452) (lf 109960827576452)) (node (lf 1581201) (lf 9298023790048298139676) (lf 1581201) (lf 1581201)) (node (lf 119311441649815) (lf 909832140035276850) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754468946140) (lf 990910678431400004) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 5570207763) (lf 1116999921649516590) (lf 5570207763) (lf 5570207763)) (node (lf 35737953542169) (lf 131954281152576) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827035) (lf 6051162634893771505672) (lf 1827035) (lf 1827035)) (lf 3326221)) (node (node (lf 10537361547) (lf 1117010368419266646) (lf 10537361547) (lf 10537361547)) (node (lf 97926681115941660810297348) (lf 8265123228703135580212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004680) (lf 972867688861040652) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342663))) (node (node (node (lf 1089541) (lf 9663963152) (lf 1089541) (lf 1089541)) (node (lf 1315106070263537698) (lf 1116992771199516696) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 16040714383) (lf 9396019212) (lf 16040714383) (lf 16040714383)) (node (lf 9150697582724241866934) (lf 972885282792177702) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15944059559941) (lf 13087703092) (lf 15944059559941) (lf 15944059559941)) (node (lf 133602945163411) (lf 105564793733166) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354476007624) (lf 990899682979577924) (lf 136354476007624) (lf 136354476007624)) (node (lf 2056439) (lf 14497136710) (lf 2056439) (lf 2056439))) (node (node (lf 46730922074131) (lf 1080971125167358006) (lf 46730922074131) (lf 46730922074131)) (node (lf 3959840811) (lf 14362001492) (lf 3959840811) (lf 3959840811)) (node (lf 106994141370981130044981282) (lf 972867688592605192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 6241361933) (lf 85771570872336) (lf 6241361933) (lf 6241361933)) (node (lf 118210990497927) (lf 9298059838636526469184) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 111060070252556) (lf 16040943819) (lf 16040943819)) (lf 3408215))) (node (node (node (lf 11074117765) (lf 1080971122617221136) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 1135030259721961496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16175079625) (lf 14966489108) (lf 16175079625) (lf 16175079625)) (node (lf 1153058410315186392) (lf 111062620389426) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1140973579) (lf 13423370312) (lf 1140973579) (lf 1140973579)) (node (lf 101716973740181) (lf 117659824472116) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191345281055680184474) (lf 118760813355082) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034785) (lf 120960372670546) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237015) (lf 105564055699520) (lf 1237015) (lf 1237015)) (node (lf 8389091357) (lf 138554572243056) (lf 8389091357) (lf 8389091357)) (node (lf 7315726437) (lf 882780301003620360) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 221199) (lf 131951059927056) (lf 221199) (lf 221199)) (node (lf 13490512069) (lf 1008926169741606996) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 7305793440084505690132) (lf 7449731119) (lf 7449731119)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 117658683621400) (lf 13355835527) (lf 13355835527)) (node (lf 1351821) (lf 6862999529118679597084) (lf 1351821) (lf 1351821)) (node (lf 51132995625029) (lf 11140849702) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599019) (lf 1044953873154637880) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143082815497) (lf 16107724912) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669491) (lf 105565599039546) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305051) (lf 1769567) (lf 15101305051) (lf 15101305051)) (lf 3187075)) (node (node (lf 31337759285257) (lf 963883583041880142) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705568800) (lf 9297996781644673400884) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 1044953869933412360) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 1826967) (lf 9298140877041540218896) (lf 1826967) (lf 1826967)) (node (lf 128107668906121) (lf 860280996443275272) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175194345) (lf 118757188796436) (lf 16175194345) (lf 16175194345)) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 1008911880453062800) (lf 16643981336) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1613965) (lf 1004400582834143244) (lf 1613965) (lf 1613965)) (node (lf 7986896983) (lf 891802893421166628) (lf 7986896983) (lf 7986896983))) (node (node (lf 5033271307) (lf 981874339434151964) (lf 5033271307) (lf 5033271307)) (node (lf 131954281660560) (lf 1008892084881096732) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061571222) (lf 122607492759602) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056891) (lf 120959433146436) (lf 1056891) (lf 1056891))) (node (node (lf 5570453523) (lf 1080962877555081268) (lf 5570453523) (lf 5570453523)) (node (lf 11511308765289750364184) (lf 13422461000) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1585337444088922204) (lf 8117197971152999383048) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3490065)) (node (node (lf 14698111123) (lf 1117012567442522202) (lf 14698111123) (lf 14698111123)) (node (lf 1026930679425286276) (lf 9298239976024551850036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 97865930522636) (lf 136904835899593) (lf 136904835899593)) (lf 3195211))) (node (node (node (lf 4630585349) (lf 878297594512916496) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 1008911876090232856) (lf 12148056197) (lf 12148056197)) (node (lf 1974479) (lf 860285395295158292) (lf 1974479) (lf 1974479)) (node (lf 13872528070710259417144) (lf 115459861659686) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1206980094371930122) (lf 13087719478) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8929061900174174208146) (lf 117659421818926) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 50033349713947) (lf 13154902084) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023663) (lf 127556637229126) (lf 2023663) (lf 2023663))) (node (node (lf 46732801155093) (lf 900827140340645946) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001260109995) (lf 16643981396) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 97865662087176) (lf 1876163) (lf 1876163)) (lf 3490079)) (node (node (lf 88521223348365) (lf 9297861653864642740240) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 8265123235300205346880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 118756651925516) (lf 15772246187) (lf 15772246187)) (lf 3539287))) (node (node (node (lf 13221798021) (lf 286744) (lf 13221798021) (lf 13221798021)) (node (lf 10994736874783047434250) (lf 102265050841116) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033618231379) (lf 882810541331480612) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445854497302006923448) (lf 127555295051826) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5301985295) (lf 1597524) (lf 5301985295) (lf 5301985295)) (node (lf 101167217918116) (lf 138550545711156) (lf 101167217918116) (lf 101167217918116)) (node (lf 1810525) (lf 122609103372362) (lf 1810525) (lf 1810525)) (node (lf 8657838145) (lf 127557845221480) (lf 8657838145) (lf 8657838145))) (node (node (lf 5838675991) (lf 1116998271643877440) (lf 5838675991) (lf 5838675991)) (node (lf 8389042205) (lf 9297996778346138517550) (lf 8389042205) (lf 8389042205)) (node (lf 7315693605) (lf 972886380290555912) (lf 7315693605) (lf 7315693605)) (lf 3309867)) (node (node (lf 86441664369572614215221262) (lf 6862999522521609830416) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638012103) (lf 1135030259721961556) (lf 15638012103) (lf 15638012103)) (node (lf 16040911055) (lf 882786898073387028) (lf 16040911055) (lf 16040911055)) (lf 3228003))) (node (node (node (lf 7305658333200028598407) (lf 131952334995480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 8043591149838238384156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1531274456545771588) (lf 882810541734133802) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 16846315707) (lf 127555697705016) (lf 16846315707) (lf 16846315707))) (node (node (lf 1224996691971784716) (lf 16644595832) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 7010591510958326464662) (lf 117660227125306) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 14765514844) (lf 14832853149) (lf 14832853149)) (lf 3293443)) (node (node (lf 10330428900450345598984) (lf 1117005970372755534) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1597507) (lf 8855301945472603127860) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 990866692060708872) (lf 16040911015) (lf 16040911015)) (lf 3506497)) (node (node (lf 2214830105) (lf 837755296490422296) (lf 2214830105) (lf 2214830105)) (node (lf 50033081278475) (lf 891817738707189768) (lf 50033081278475) (lf 50033081278475)) (node (lf 17248952553) (lf 120956211920916) (lf 17248952553) (lf 17248952553)) (lf 3506545)))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 864790088797028376) (lf 352291) (lf 352291)) (node (lf 61028197556295) (lf 909832137485139980) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130791) (lf 1044953871812460580) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033517067) (lf 1080953531236483100) (lf 5033517067) (lf 5033517067)) (node (lf 63225878437907) (lf 9298140883638609985564) (lf 63225878437907) (lf 63225878437907)) (node (lf 136904298930391) (lf 14966734898) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007727) (lf 972888583474593862) (lf 1007727) (lf 1007727))) (node (node (lf 12013707411) (lf 900827140072210486) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184565) (lf 131954818023496) (lf 136902151184565) (lf 136902151184565)) (node (lf 1585337444088922144) (lf 7231790284410349322248) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3293461)) (node (node (lf 8043618171440365453450) (lf 1117024659922944112) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834057990151) (lf 864793388674187322) (lf 47834057990151) (lf 47834057990151)) (node (lf 1080992019110461640) (lf 7748515293456293724172) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359055))) (node (node (node (lf 2483200005) (lf 864780748316999696) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 109956800512024) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893181585) (lf 909832138022010900) (lf 13893181585) (lf 13893181585)) (node (lf 1693423836756508728) (lf 101166478721066) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 10537246859) (lf 13087752250) (lf 10537246859) (lf 10537246859)) (node (lf 31339638579237) (lf 136351119769646) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139091) (lf 122610043633734) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958079) (lf 14497169482) (lf 1958079) (lf 1958079))) (node (node (lf 99516339626131) (lf 981891933633462330) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126004372998078634) (lf 138552827412566) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892547) (lf 972878683709046792) (lf 1892547) (lf 1892547)) (lf 3227941)) (node (node (lf 8117288054694580748428) (lf 102264245534736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1646665) (lf 9298239982621621616704) (lf 1646665) (lf 1646665)) (node (lf 1639371844329750628) (lf 120955675049996) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3539291))) (node (node (node (lf 2617319431) (lf 107214061027352) (lf 2617319431) (lf 2617319431)) (node (lf 15772016811) (lf 10469670940) (lf 15772016811) (lf 15772016811)) (node (lf 63227757748243) (lf 1044940127917113380) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389615707) (lf 972885284000137272) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892722831) (lf 14362894422) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 113261912113206) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 115461539594322) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050817) (lf 14764834908) (lf 17249050817) (lf 17249050817))) (node (node (lf 14429642899) (lf 109964249694280) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 8855256909476329340980) (lf 516155) (lf 516155)) (node (lf 15369543845) (lf 972888579313844232) (lf 15369543845) (lf 15369543845)) (lf 3506479)) (node (node (lf 1564833) (lf 9297969740255699828752) (lf 1564833) (lf 1564833)) (node (lf 14564270277) (lf 9150666047623862812768) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 8560181044298291658772) (lf 1974385) (lf 1974385)) (lf 3211625))) (node (node (node (lf 40133852274697) (lf 10469269532) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419407) (lf 7084387479601361141788) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 1044940128319766570) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 972886384317087812) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731940489) (lf 16913031292) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 136351925076026) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218653) (lf 15570108479) (lf 139103322218653) (lf 139103322218653)) (lf 3178761)) (node (node (lf 3959660571) (lf 123156241842260) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 8265042163909842763828) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 9127690248) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195205)) (node (node (lf 2214797329) (lf 11677319192) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 1044940126038065160) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7718199347) (lf 972868789983297572) (lf 7718199347) (lf 7718199347)) (lf 3424633)))) (node (node (node (node (lf 1597579) (lf 136352529055779) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 1116991671687872536) (lf 1400995) (lf 1400995)) (node (lf 13893198023) (lf 1004423672578670604) (lf 13893198023) (lf 13893198023)) (node (lf 16577880247) (lf 120957285662756) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624500363) (lf 11678277678) (lf 13624500363) (lf 13624500363)) (node (lf 133602945179827) (lf 9298275991627431346204) (lf 133602945179827) (lf 133602945179827)) (node (lf 123159866687688) (lf 891820491177246788) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105591) (lf 8117513257211776352326) (lf 2105591) (lf 2105591))) (node (node (lf 12013756563) (lf 981891933365026870) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475188) (lf 123159127523406) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101272225) (lf 8559955857719852957704) (lf 15101272225) (lf 15101272225)) (lf 3473689)) (node (node (lf 51129505521677) (lf 702640708586242064) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821732469624815622) (lf 1008908577555513402) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8255283307) (lf 972886380558991372) (lf 8255283307) (lf 8255283307)) (lf 3539279))) (node (node (node (lf 10000343173) (lf 963877532305375248) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298439) (lf 123151745450008) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646737) (lf 122605479493652) (lf 1646737) (lf 1646737)) (node (lf 141303956185305) (lf 120957688315946) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537246853) (lf 13087801408) (lf 10537246853) (lf 10537246853)) (node (lf 3825639461) (lf 105565196386356) (lf 3825639461) (lf 3825639461)) (node (lf 120410684874907) (lf 122608834936902) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067569) (lf 990910679370924114) (lf 8658067569) (lf 8658067569))) (node (node (lf 98966516703378) (lf 1080971125435793466) (lf 98966516703378) (lf 98966516703378)) (node (lf 4362559517) (lf 131956428636256) (lf 4362559517) (lf 4362559517)) (node (lf 1990851) (lf 7748515291257270468616) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 990879889489035404) (lf 9664364560) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57729259970569) (lf 9298086864632337252424) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 91269397528596) (lf 1957999) (lf 1957999)) (lf 3408225))) (node (node (node (lf 10134560903) (lf 107215269134360) (lf 10134560903) (lf 10134560903)) (node (lf 129205167022219) (lf 131951865233436) (lf 129205167022219) (lf 129205167022219)) (node (lf 981902380672499858) (lf 11006631972) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255266907) (lf 972886383511781432) (lf 8255266907) (lf 8255266907))) (node (node (lf 13892968591) (lf 15033983072) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 123157516910646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555767837) (lf 14966997074) (lf 53332555767837) (lf 53332555767837)) (lf 17248952513)) (node (node (lf 963870385950048390) (lf 1080973874818842696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564859) (lf 7600896326860307644468) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 8117513223126915891208) (lf 7047274567) (lf 7047274567)) (lf 3522871)) (node (node (lf 1564827) (lf 1008885487811330064) (lf 1564827) (lf 1564827)) (node (lf 128106595131529) (lf 107764958093380) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657386792662171752) (lf 972892978165727252) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3178861))) (node (node (node (lf 900799099506311300) (lf 837759151358033948) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8781505959233624260750) (lf 7379562406379015110684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 14966669354) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389501021) (lf 108864805060676) (lf 8389501021) (lf 8389501021))) (node (node (lf 1204243) (lf 963877534318641198) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 12885590080) (lf 66524279136309) (lf 66524279136309)) (node (lf 778331) (lf 1564780) (lf 778331) (lf 778331)) (lf 3326217)) (node (node (lf 3959644171) (lf 138551552344148) (lf 3959644171) (lf 3959644171)) (node (lf 1728707) (lf 981883680853753908) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 81373255860236) (lf 66528037642313) (lf 66528037642313)) (lf 3162439)) (node (node (lf 6509830161) (lf 12885426200) (lf 6509830161) (lf 6509830161)) (node (lf 15772377291) (lf 9127583752) (lf 15772377291) (lf 15772377291)) (node (lf 16846315699) (lf 101166076067876) (lf 16846315699) (lf 16846315699)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p27255 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd7c19a4247843a091a121c21d0485092610e82489467087c51942a984420aa2156c221055911961bf846488bf0dfc22f4241843a09021d9c37b0765124e284849289231424248448f8a12123a177c36105dd0bce1b082f28563088415842ab84420aaa157c221055d098610f8260876b0dec1da43b186f60ec21d6c37b07590ebe1bd83ae88c70dfc231448b8a12122a246c509091914862828520899b141c26644c98a0e1322263c507098d132e28384ca9f670dec7d94f6584363d9278cc5091e3106fe11081be9e470d8479145b9843a16e27ddc16b1f731f0438ec7f90e391ca639481ce870f04d47b083868f5b1f1c3d6475d8ff21d727dbc25306693ed60c481b49f6701b42ba83b481b3037406c8024870f0dc41c34fb18a6e006c1224faf89fa1b3c2894fad95f628041808ad488c30dfc2304fab8d8e14047d4844f0f621ecc40788070f7a1e9c28981c108f53ea60c18663089e12c27d3c66b066d145e27e8516871f010c1c74fa58f821fde3fc87f69f4713f40fa84df0a253e867d089ff060627ea7d0c30d060a2b4a7cfc855061a22fa7cec0b9037934167ce81a5034e34127cecd1d0342343a7cdc56b0b293e66030803f00f93e5e6f78e8f08d63b1a7cac69f0d4e1a0a230c60108c13e267c48a0e9f271b4c34243a58a1218841d284909f2336fc717846b1c513e3e6238cdf08d632ca230c12308c13e361f4841f07690ce61af83389f170104030807c8ea31d9c3a84f8996120c045714f878232118a7c2c015003601f27c1c03f027a3e0600c807c9eff142428284a084bb0ac4012825d1efb064419d4f7b8ae615bc35c4f7986fe04642304f778cd60ce21b6c6d706d93dd61bf84609ee7157c02c858700f63dc63ed86fd8f761bf27b7c03f01053a9610e856b048539de065826e96e3080c27c8b5886770d7c19d4b59831206ea5a8c5490b0d145628a8a0a8ba317442e6854287070dc41c14a23842e02341284a1f943e3a241de8e76943f0efc1dd8ea4884310842014a139446284c50f8b51061a2d6250fc301060a2dc2509ca23143e284c1818a168277012c09d4f6d8d4e1a743274f6b806a3d9a7b4c217012e09427b3c54d07111d262a685a306e2085c046803504a21d241c4477b8f761dea7b2c557009e08ca38bc7bb0e2d3d8e2f785e90d713d863be87198ece1c627afcd7108d2358a5c9c5330a6a19da504c57517251d361ae86e1041a0db228ac28113ee0a1c4d08289141a0d74429884f09fa1b2c0ff870d0a2a1d340c4819513d61354504474d89fa0a1c4d081ff05122834365884f10a60d7414089f70e1a14543a684cf067609943a98a1109c227ac10281ba8ea71b5c344474d8cd619d450884d314111c360ff86cb09fa17141ad80cb064a1ef43e1880f0fda1c9c3a9880d0e1a1fac7ae826f01de03c42f085e30496158402b808d0052168c2a382510e9e1d343dd87f30dde1f3c3a1800b0a4e08e40a88611039e1a6c0b9865306753d762e2835b019609b27adc4fd0d9614527acc54f0b46085c0468f2f049e1f5c3994f579e8e1b4435c4f558c76190435c4f53812e093a7a8c21b0596012c1194f4f8246119216ec35905b9194632887769e7f0d5479f4f4d805e0e12153c0251dce0a9c1794f4b901e1d4a7a4c4fd0a2a06a43df8725900e1c927a3c6670cca150a122c21d04892e4e10e8b929e8b0d741b64f438b8a178a7a0c76f0f8b1f1c3e24f3f84020d9a79ec50706be19d435c41bf8c02048c15641bd837a07440df4f318a4e3cc42dd422b8a9608aa79dc56300b60e7a79ccedb100301e437cc7350ca3200437c464d8ca21a7c3264f378fc21cda79ac6e70ee93cce2938f318fbe1ffc3e542278426089a797c213006608b2796c5a30b6d3cae07d807c9e5303dc03e4f27870a16ec78fc7790fc31fcc3f047499e3e1d22378c77b0de23c9639d8eda9e3700f478d4f238c4a0574179408181f60202790c7331db51e363c68f1f8ffe1dd278ec78d0ffe1cca114c035042e15441144f1b81ee01fa78cc62502ba123a78bc1f5039e144c393880f0f790f9e31a81458e421f1c3fd413f87ce0212043c145002204fa042c087001a021278ac3e10b2616f631c863f0d7116e62b582e900d2091a291c5bd0a4616e2789c74702753c462d085ba9e1f0de41ee838e9e0f19cc19b4747822a044c0f5473f8b0e3c1c39f468d8a16174c214468b8d161a7434646f58dea1d1a786c7450f0b1eec3c24efb9df61d22785c69b0bc6203440787e68eff1ffc3c646e78dce1dfa784c11702813c1e3ff87d48faf1ffc3a44003800600042d1824e8dd71bac3eb4f05823204f2781c01d02791e0637587809e030de41c74eff879e165a77ec78d1df71ffc3ef4ef98d7e178a3a0c8010e813bde2f885968f271bc43c94ef58d8a18c2779c379079a0e3a778c7ff0e7d3bbe3f9874c9ddb1f0c775c7ed0e193ba60ab815b00493b9e0ac815500493b96334818b09913b8e06580f0972701b41234a33813209cc1304a27858e045c1564a23944e28cc18582ff144528ce5138b9305fa28ca513c30905f60c1c5134ee183a6076c0dd4edf83aa07740dd4edd88ce39926a7c3b9077e353a76dc213045135e66bc82b5057e37ea6bccdff0572390268ac045028500de01b8d15005200b46bc4d15806e34540198d04806f00ac01880371a0d) (q (ReplayFast.packedGroup 6 0x7fc06690790a2d42d60fd816b0e3a1f0428b50b3832a19d426440d181a2034c01250b18db642aa7f1cfe306cd42be31182f6a15b1b042698fbea157081c29050a983fe413a853c1ff0a2d42960a7860b08f5428e2708b308ebf1d7c3e450a19dce009414e82f2a13f170c2f042df860a053430682dea13b15fc59f4d7b834a069c6bd509b82ba124a84cc60b0c61425e0c281b4823b048408e81eaa12b0f6c0218082a01707ec805509389b60fda848c35f031207aa847c189067542360c583ff0995411e03b9046a117061c7f2c0db1fc9422615990731af1421e02681409fe7198c7f9508583123dda2cec76906cd166e2cd85290b39420e77680eea103094c19d5043a08603ba801c1ff200603c27b9c4fd029e3dcc28b507ba0f6063c154507f80ae08e283ec07702dd41ee0df907b05553c5e0fa8f16a0f717fc2645079883641de3cd87c2a0eb030c5ac5073822e0aa2838c15d092106761bf837d098d03ae775819d01d5404e0988dee8f33404c3cc479f8e4e1e7a837c1530c263d22836c2af05e541ae7e180f0a0d31c7438950678dd61f2a832c0ad20c71c1c3be506184a2015c377874ea0bf1bac3bb505d8ce6096c19d503186be40c27b3cf6700f9416e067824b205d416638e876b06cd40fe0fa812b207e3e8a82bc18b09d606ea82ac1950671414e09581a8a0a31ecc3df504f819a03ba826c5d7051d412e0258232a09306140c38024a08f05340b75045831606ea821ceeb0e55410611a82f4a07f3ee40b8503d8e0e1f8a81dc26104d140e636a866b0d1140de08c8140a06b187435c50338b8e106a818c66f067217ee2fd86b8a05f171c136502d840a2d62815c58720531bac39a50278ede1f1428b5025806a02c2811c5ad04c14086339833aa03f1a9c247501d8cd213a434443c58f821e2c1e2501b819603ba80cc6af04fd405e3608fbea02b19ac36a84f30d11404e3d4847ca02301dc078500f824a05a27e8cfd10bc140360ff80772017145c7dc816ea0131c7438550078e7a1df2802c07701e6400e7768516a0033d2c3844fff84ae16c27fecee705e93fee067841c9ff319d42664ff78c26054c23e4fdd8b863f727fac0cd083a0ef42f14ff3830612ca7f8c56b04893fbe0c584ca9fdb15d41d94feb8cae12ca7f4c54f1e763f9e79b85ba9fcb0ff405047b787f21c8e0ca867509951a4e35784908bcb05a439187b68bbf179434985de9fc71c3c3b74fe1808208ca7efc7c50ead3f76066841a9fb73bac0784fd98fd6178a7ebc5c3072610723f8c7710fe13f5637287749fa701047c44fd19f8a145a7e7c7210edd3f361c983c49f9705e432b8fc9889e12c27e3cfbf1f8b1f143f74f439e861c440784fc38f2e1c227e0c0fb01093ede2e3826e9f57195c2584fa99f7a3e7e77680f09f1b012c7c4c55504653dce37987bc9ecf017402f81ea9ea71bbc3964f4d839603c27a4c1cf0fa11c4638887f09e73005c03e4f27819a03c278bc6c11dc713847df4e778246180415748ef801a00640a1470d86be1c3212ec22104b9205e1be8f8c88430df421042a786c20a9a40ac4fd1e2d204e1b88f269023182c7d5480f877a3dca406c1f51e91201e0168f388a271b1c289480586be3eda3ffc4ff1f511fe67cf88ee8fe70d6c73b47ed9f423e223e3c3711ecd1eee1b88f4c8f6b16947a9422b842608aa112c21304490d9e1aa836684db0d6c136424d842e0932128c21704a1093e10b824e8ee707f4771439986e60e621cfc373073d0b7e1ac82de8473085411c4237842a08da137c35b04dd0fd61ba83f485c30d6417042db86b20b6a116c21304590a6610c8298870b0dc41c2438986e20e221cdc37307350e761b9839c87430dcc1d044b389fe12ca20dc50308351c9e3b987268ee31dcc3b8475f8ee61d7a391c7730e451c463b98710839f1f1c0e7479d8f8e1e723b3c7c70f691c3e3e3870e8e431f1c390400b8ece002a39ec7670e791c1e3b387068dff1d9c37f47598ece1d62377c7bb0ddd1c163dd87048fd71fb43f5479b8fda1e6a3aac7ed0ea91e8e3fc87a28f531fe43d4478b8ff21e2a088c80702211f9640388048f67201c3d947a1900e1e823e6c80f0f991bce40786f28f63203c3d847a5901e1e923cbc80f0f2d1d8e40787628eb7203c3ad47618fca1d823c8c7f30f211d963f987648e071fcc38147318ffe1cc2372c7ff0dc91a6e40b869a8fa7204434d47d1902a1a6a3e7c8130d351f36406869a8a4f1f3c29347cb8f9a149a398c7cb0a4d1cbe3e985268e5b1f4429341cf8e5e073a395c72d039d1c9e39881ce8e271cac0e746f38e4e073a088c7130221002e379800a8ddf1bbc00546ed8dda002a374c6e900151b96372800a86570d5c19544b189fe12c223dc50108f511e6280847888fb140423e44198a06106220ec50308390fce1ba83f287ef0dd41fb43f186ea0fc27dfc4fd0a25143e27e850e8a2313f42884faf84023eba7d3c35f1f4d0e3e1bc838e86db0d741b64f7786be3dda5b8c0bb16e13e1e1bf8f869f7b07fc7ad4f3f8d9e3cfa7b4c5a51ed13d3e3008f4e9e77153c7974f0f86e63cea783c5531e1d3b961af8f0689e313c4772427f86c609fa119c21b046510a62858428898b141c262440386fa100a513c221144d0bc61b082f085eb0d8417a42f786c20bda22ec37f08b90cde1af8336866b) (ReplayFast.packedGroup 6 0x443c632410b8216103c1a9810b17d60a4c5f3854b18ca43bc202840d1db61ebc399873b0e6e305465a8cb90efe1c143f08bee97c30fdc05884db1e211ebe63290bb06a62fac1498be70a963b6c3d78be10e6e1f8439d87050e661dfc085840d080a2fac1498be70a962fd45f88bef9e22168484947af85262fac5f3854b1db61cd437587370fc21ccc373855f021610342028353077a01642c3839f0c5211dc3d78ce1198e2f7e33f8f108f5f042c1eb84a286a72fac1498be70a963194877836306ba32f42af90bb17f20ef402c90c51db5042e6018beb05262f9c2a5821318ca43bc1a98bef00e23b6c399873b0e6a1b9c37e877b0dd62f945ef8c9f18260a5c61783730abe4454897839f00f2161c0fb814f0dca0394085810f0e4e1ebc8524bef97d60a4c5f3854b180e2fac1498be70a963194877873b0ef62fbc8818c6498072fac6328c03220602565f38c6521de327c2af8bdf01460a4c2a58353077a016476d87330e761b9c3bf86fd073e0e7488a807903ee053c0668409082232ac6508ca720861684256809507ed300e5f5829317ce152c6018c07857208b2601c29317ce152c63290ef0e761dec5f7d10107092fae63290bb052600b4019803b17d6103c5f04be7a1da33e25f2c293005a44d41c24a758a9e00b476d429398ca42ec1498bfd005230941339123052644cc2078c4e8b03157c2c2429797d6016464f429386be0d8c6328361048614cc120801704c216041498c4900a643b462b90ef18a6313c85d8be5077a103c603808d221e312c10c83730ab631642a385a3052e175c21e85b718562fba14bc21906c60d741479139087e1c0414b8bee85272f9c133835f06c631941b082430a66090400b826118de0d7c1b18c6506c2090c2998241002e0984604910f18d608648778c7106e643b463b855b0d5a1a940eb81df18f2151c206840518ea1a240dd8c73034e19fc2d08a7d14ea0a4c7984be798ca42ec8778c0317ce3084617cbeb077a327a610cc65076e0d8c1b082430a5209040068f008e9f435c3a7870521b1300e632910f04ce308421e8c03064e2fba615c2970fbd300e35686a503ae077c6014c2198ca443c35686a503ae077c1b1835d051e10fc5f783271807320c6068c8d081a1a240dd8c8917ef069c33f8a88852f1b9414b873097df0d7c5744be7a1da32a48948c65221e43b46458cf521ae1d3c382840d21b2069c6754581a1da319487783812176160465d8c5717ee0eec89387bb04c6443c133877518ee322c67a8c210fae435a2c0cc65217643bc1af836106c60d742a48bef0482090c02980170a5214cc2ad8261217e099c2c085d7051e038c5f3836304ce0e143be870706ba175c14780e3220a30925f3c549070a1df43838c0917ce02cc89b81a118da3d44615458198ca0d8c1b0824106be090c299801704c231ec1b18c6506c2090c2ad90ef21762fbc2a483850eee1bac2c08629225631941b18361048614a4133910f070a1dd43eb913b180630bc7a88c8121ae3262617cc3d21ae30ba601cc031ea2304289dc21718ca0d8c1b0824100a6443c1c2877d0e0e0dc489d810500160234608836106ba0c8289dcc0d0342436285fc35f06c631941b082430a66090400b82610ab6152487790bb17de0e143bb86eb0efa1c1c62491390bae160431490bea2730d8c1ae828f01c602f48828c06a26f1ddc375877d0dfe0d841ae912d00f62d441868ad2a26b43b463290ef077e0eec65d5133807600bc5f251318a760982897c08d011e31bc87d8ca0a25b00bc3be87770dfe1bac03d830516a144ae1b0835d1f412fbe1dc83bf17dd44a61338c20a24f449c654854d19e9449e2a3854919551eae3ae87128f371e6c3d5512585aa44841675123a1763192890c35f06c2447e08b82b0a23b03dc88dc03f07c601fa88cc14f2132445e0a2816aa17f0d841ae87ed0642313255dd0bf1575445602c807aa2270034888c01902812fa685d8be887bf0d841ae83dea18b1cec39a86fd0dd601e48628584a21f0d7c1b0836304820064158910d8a6a090a885d0ef06c20d8c6418c851896090401d806117d2442687e8edaa20f0d7c1b0836305560aa429a8019049144061dc83bf2201441604680aca20742ec5f55101a1762fba87fc0f9051d43f61de873b0ef61eea87dc35f06c643e62d7809f04c1419e8338586a1ef168c39850eda1da319287ac36106ba1fb2879c5a507e930ce60a8c33034632e2815c54b205608aa37cc6f91db51ba63c086e8a1e31bbc39d50ef86c20d8c2ba806d049143b61b083631d4943ae2c88646a127023c84980b0a1d3023c39d870501610e662af8398a1cf025c2d283f6a1cb023c05850e38a32127a870c35f06c2437e091860105613c1e0268f06a1bb435405650db86c60d748604b67867e2d9a86cc08d0161435e1938a238b46288a86ac7030e6d34560d98d1494cf29a4533834114e5434e1de90d18abe01641cf50cf8772157c5a850cd88fe3de2865c47f07a643262b483b2a18f13e434450bd86be0d8415582a90a5a004411943dfa17a0c6a1c7c3df071d4316071904c871f154c1c750c386c60d7407d90c18be20a3a85fc9f906022afa85ec6a506c21acc1ae83190c9142ee1b0836300c2090285cc5c50bc142de1ab86590f992d765358b7b068e2d722fdc5ff0bf540ce0679032a0f3))) (q (q (ReplayFast.packedGroup 6 0x3ec01f8f8102812fa61df87ba828733546708c3902861684047840d19662fa467e85470a0a141c67a8c5b8efa1de438387e1016216ec5fdc19919192fa601a840d1965050e6678cbf028600d40198cad1eca316a0a1cc6f17f6318c6678cbf011e0dd467e8be90eea1df4383873d19b2316c0258c8f028606640584c8f81fe045c3728219191d2fa66378bfb199e32fc67e8cdb17d2316a66dc04b19b52fa62a58be91e41336e1198f650a8a33d46564be998c6023c1ba82130a961b9407f8141009a2fa46564c6f98de333a66cc54b1db531be01f8cbf222231ba65fc08f06ea31ac66c8cfd056640bc16582c718b6323c109803319b6043c39986e500a6318c6378bfa98c71424285805900ae32fc7d98c62a05f1a8c35886491efe338a797c3bf225933d635185050a121ac4797838519ea191a797c3851e5e33a261fc2010d9e0d9c7a08fae9873338461c902f081a30c401a8cfd0a920ee41c28c3f011e1de43f085050a0e426c0cc84fb0cf23c4284dcc31006a33f42a483b921270e14839c77d0e0e02c2817cce120e640ba22cc6e508b21cc2839cce1187230d467e80a30a0a07640f085070a9200d48318385187e41cc33c81b509f541ce3bc87e10a923c42831c5090a160edc1df83af00c62f8a817c40d18613fb62828509093d33866708cb9997233a27ecc3e31f811e7e3cf841a974715245d14c83819a400a0cfc19f01ce320c0554fd18a6a0eb2634c5090a1631a47d98cc49e9f045c1574f2f8a0a14241db84a499eb0edc24f4ced8d963f42675cfc50bc13386051841299b7152c7974c038aa2300a66bd0d920c61f1a666c62d19931fdc3e74c83990601e2663caff06022b62660c7c90a2132ee02d8563073932e6282850907ae127a65ac1fb0d8e3efc7d2863499573eec7df4ca98d8e2052653c3d71e01328e29d8464979314142838a93179213545e74ca18a0e142c64fc09f0b5e100a646c67909f5315e284850718ad0a4e01d82929917033c8174c8983ea321e63b8fbe99071c0c37d4c818d9a170c0fe8c7398e60d9a63cc6cb1f7a31de7e285e298eb1c0c3764c739fb21db2638c0e3089531be01f8f2a98db0b8c18c4c6b8a12141c62c4c65822e04ea62cc11908bd315e1bf8f4e98a71b5427b90aa951b134c5464c4f8cea065419d4c4b80da3fb2624c4fd09ba144c621cfa50c6130f636c864e986f417c2c24c2f80b608da2ccc6450b312fbe0478bee8e2f010c2268c2f0e2e10347af4c338ad20ec238bc04f008634b46178107004e1c5c6bb4c2f809a010c6904c2b8cd2131238bc2c30e2d043604780ac81170ddc086808b0dc9308e2538619093d0fd604783f49843157c1de805907390fd62d083f4983b19ac3424c198ac241fa60bc55f077a161a60ac5191dad1c5e79d873b0e2e068409a4c138d4e1a7c3424c078c4a426a601c03b04592fe6019802d1a112fd612c819106692fae01d855107112f962b48be4861f0b641874ba3877e161a3fec5a30b751d663b887fc8e5f2e8c5d284d514f90a6614c87590e5d2f9e364836697cb107c1d64be187c60212085c10b18ba099c612410b821615442a78caa8217042c5f090db19f12f8607c8c24852f168c2dd83471ed108ae145859682170a4404a835f06c21584657803b052e41cc159822b0e661cec778877b184a2f845fe8057077e08e4085823697c30e141dc8cc119ca018c88e4297852e310a2d2c06300fd0d4e2358388852f32bc01d90e119b611ac149cedb0e761dec1c4422986c60d74147410b8e6a1bac39d86fd00f201ec2c380cb03ee0534182860d01de0b743ae870a812b31941498be70a960d4c01685a50452042c88382b304561cec3bd8be5012a304a085c5a502160a4c5f3854b0446442c63242298b4a0d4c085829317ce152c63290ef17d62fd487d8297190a320c63590fd04510a5e5f58bf521f616941498353005a01c45f3854b0426319487790e1220e0acc11587330e761b9c3bd8be5193e0a5c617912f1956328c63783730abe0e7c37785a317c12fd62d2829306a600b40858be70a9631946508c87077e1eec883877d05661cf41154beb8b4a0a4c1a9802d02162f9c2a58c6521de023c5f58c852212320a5f5c3750b4a0a4c1a9802d00e22f9c2a5821318ca43bc8709107056608ac399873b0dce1dec5f28c9f052e30bc6558ca30abe0e7c37285a117c3115c39845a585260d4c016810b17ce152c2078405081a16946468c0d190e32242d0808f1db61ccc39d87370efe1c143f08be08b4b1034202840f05260d4c0168be704263194877835f06c20d8c8709107056608ac399873b0efe1c142d29121056203fc00e8019049214cc1308bf517d60dd404786ef016201646194beb8526103c202840d21c20d4c0168be718ca441c159822b0e661dfc1af83610b4a0ac400e836300320924299826117ea448439d870518e633245f58c368b4b0a4c1a9802d17ce319488382b304561ccc3bf90e1081a1014207835f06c20d8c29a85f50a76092400b826117ea16945fc8cd08b4b335c6668ced18f2023c2d28bee97f30a4c39b87e10e761c14399877f06a600b45f3854b0426319487783750b42023c1fb85bb0e6202c426d855f19712fd66118c19182e307460485a1012e2fbe25583f697d7068c86c4be9877e0e123d7c3b907090d4e632810b17d2) (ReplayFast.packedGroup 6 0x3aaa8eac57f1ada474e75483bb1d1910862108412a3a33f146a051cf93e604c450d4f7785363ddc8e6c1db05e5472e1df8d0ca3830c148e051b7a36e1c6a8e4c179039d471e26a81791029471687e8632a387053c305830b2321470635e81ef0256445a881c12b15892456151910290bf217c1828914a37f0b743ad90ee99571b0465551bb872646ec28b51bd8aca165a8ddd0771ff546e622d8602a36f05e437951b58a6a14ec2ea5117829a183488b51b3860e2b3282ac2a320a944e617982f102b20912389d1390e2546c61e68492a35f05347dd51ad8a7a17528d5c219053132ae0fd812f09ba32aa8d4cfb91f7d469e1d1848a989307ec62451a583120a6c19c51a3843a088417851a19f4a18ca8cfc4730f421e9a3e9c7b30fa546762b28594a33739ac28c8e6ca33300b440090568b97173c2e5519785460ce28cac4df025614448c9cfb902d146460979116a31f13ec209518d808a04f28c5c48f0916056c1d8518986fe0dec245518784420dfc3008542a30b0a7c1794fbb83f604ac7dd8fa2a30701ac17b51818cc6060c25846919c1a0eec70246379dd21242319c6370d2218ca74dcd4b1d360efc739517f8316118a8adc49122b6122a8bec12f14ad1e660fd814d22e9054e06781530726184c3cc517b8a32191a8bcc18b09de132a63acc750161445e88b8630a2ef007400c80e0a2eb3eec288517385363c8a8b8c15d05ed45be35086af062e19228b6c14d029e2b6a8b5c3150c9145a60fd81f71389459e3638b44980b01648698c0500f144062bf9100a2cb1e1461751638d8213747df516185360b4a3ccc7990839457e227847a81af080c06b515d892a41c22eec6c50bb9456e0ab8462a2ab053c8aa515985363dda8abc14d05b9063e26584c5031e3dd28aac39308fb182c23e51538d96145a8a8c14d02d53506365850e943f287c6a0514f877e0ef4700514d8e8e057a8a5c6b70d6a1abc17b832d03d5452630683050c69451e834816aa0171b3c80551458cfe39b28a1c195031a118a8a0c02d20ae0ef402c8800828b05bc0a28630a27f057417a4ead803201fa748cd731d220eec75646f180761bc2001c7df0fc61f5c39e80031db530be2b18c2e8de31bc45a8513d806632b4000513b8c8a156278ec6450b35070678e83f682e31aa4350868482db05c40e0816ca2731d7416e513780d2091a89aca0d160e0c04570513389da1a0a897c06d04890f9e30683e7208d310e62185169a9f18346244d419ace353c6a04d559aaa35d41dc8d48a25b01ac24383b2a2571af431851298c1a05347a4512780c2017c17b51238d8e44760fd85168f0b1d143c28f0e9f9b34b41dd8e108f130e4c7e6847d0f4a1e22880c6c5220144461c9847ca21f04bc0b54e7d822e0ab2059c3bd077e39f2057c11d08c900060598001015d442e16381b4a20f00bc883510987ca0212883c0790ca319443dd510383120ce2664ccc90c69440630685dd8bba18d487ec7f70fd143ee10181b4a1ef053c8054c37986e0e12877c7f50c610a661bb82989ee707ec7b9500583ee4012210c5a708410a9e29f82a698d71344635435380720d4a624c6bd189143b62a690fca08f07dc823501389c6404a66ac1ff19a943860198edaa18b00d41c4508d8a9a3c4280dc1fd20353f2e26c8fca8a2713f42894b518aa22d4282bc02d19b12fe601d8bf892a713bc8464943840e415a3dac2170f69226e092852689e3141c278487f92a621fc4a1833f113521fe1a0834d10fd254e4968953068e220a5f4c54917d142fe04685a3049d3ebe2688fae9edf00fc0a043d580c60f547b750718c4a41c285dc5650ace1ae2187c2b7061d0b7630682dca157094c627509b9f7e41dc20e4ec19d663b2c2558ec0a0e714dc2978592a0c715fc471505f80d60eba817c5a708053fd627784629ed715b41d84f2980ce07aa792c2c703713bce2fd82ae81af142c06b81ea9bc307e40b54869843a0dec2ba8f4690cf219c4348542945b37847798b6b025228b2779c1310256285a6f0c9f114d204bc5404cf5889e13646f04ce1867a0cfc5384cdb8b8603343b7876d0e1e1e743f58ff501e1172e2e5854299ab032c8418fbc999f03342e1841c997f08343708520994f1b443234ca1840a3d12647c5c318f131ae3ff90510a21316e365900298771a1427d4c358aae013c6534c2d8aae013c7794c1f878e112a607c0fb1f15302e030803d1e51301637f878696a300ec1c245278a4e10440a18c2890271b9c787472f842e151c87b45278d561a8c34485271a0619fc67945278a4e050c02586ab0a0a07640f0850704ce098c60f833b181606ec3978327181e17de08b82c9055e14b411945278286099c6024299821e17dc14c4143828633f46818527102632846168547081630c401a8c3516a20e12409ccfd1a06149c0a18ca1185a30ec65f85a30a8e00d461a867f1025149e647852718c12f1e26d84e1178d149e6818143080e149a5a8c5a3011a00d462d4749a0be2d42293c527194231fa293c405196633f46358ccf0a8e33cc29385f519be119c2fb8749192e0c9408b82c9055d333e67e8c698ac2157c6344527806a0dc42d182170a4e1cc479887030eea43642718f6a997f10146184c35a0c60ee461a4cad8e0a3c92647c1431942088c637c0a304d1318e839838898b714142838c5a9873)) (q (ReplayFast.packedGroup 6 0x12dc22e4e659cca371297dd1dd180d4be61638322a5ef113c852529383f24a4a8a6d14d03d54bd610f821b04d14bce8ee82cea1ab15342a48ed8815300cc11690d501514bc6299852b0b294bbe29c85310b294bb6299852b0b2549de10f9276a5d741c4974d12f227d4b9e30d82f2a5cb41240da52e38062068405852e18ac2161296fc35f06c20b1c15449a583f207f44d241538b8e054a96ec217011a1b9293dc04f24f5016e10a805aa0cb41943dd52db9b8611ac72450298a96415c8148c169e834a3c7a091f09f5f13447d790510ffd4b660c5820709d606e296bc07702d14b560659042a5a7186424551b7a36e05aa968c203017206ea967c56907594b360948b80a5970c5465052c986221d32963c1950cea0ce2962c1ad02794b0e18283e69ff306547fc46718cda19c42a152c1809a3c0295fc73d24bd4af6009802102793c0e0078f02a57709c489752b9850644ba1f9c03507e61e341c24f0985923c2295bc6190c8d4ad600c813ca56711fc22e43f38a0613fc1f952b180323dd2957c50309fe16841f843998a0614041cc43f3811e0fca901c3790716480a956c6e721a54aae39e9056a5531f5c049825102f61b928a7c5a107ed3cbe2b080570eea3cbc389cef120fd040e2e184df191104060818101020a1c4a695c3610c361ae22c6c06d1a5516262c685890a85349630c86488d2334948a78690a54f26cc03b89f89a5715d41d84d259a56348c1dc8d24a54b188424852a38bf60aaa2fcc5fd0bf21ae2950c61d0d7217f424946818cae135c340529f826e04e406c4fb7819e3eda813c6cf204d4a763669026a537185c30a8542a5330d9c0e5876b0e3a41f282cc1fd0602416482352978dba0c5c6504fe383fa3f8a87ed0fd242d4a5617c84cf187d3f8e7f180f0a527182c36483670ed61fdc318447d829e11f283ec1f720f93f3e7e791f0a51b162c94652918d4e1264653528f8d96429a946c58f1e8d1a0e3688682a5170f442d252898d8a429c3e087c30fee1fac31692878d32178a942c30d1e7d4a0e30c849080930124940c5531e01462e294852d2316456c2318019076149ae9358b0ea4ff0eb48f2927d8ae21ae28fbc529046547d674591f51ad5398e8fb8e62a4f7155c78052798afe2b2a93bc21d04fd47162bf91c5242d406680c82f6a4eb019c1d752738b8a485a938c34506962e5a937cebb1daa12ac76452178d8a485a92bd2571d2549b60ee81b8a4d72cbc2bf8b2ca4331b1490c52698d92409e1009026a1e316342c48f46844b43c41124c898d963222933c341149d49965288b0b24c70d1c5734bb78d961b045db526196722d0c26d8a5c94b7137c52d481189a220427bec2591ef92ece3628bb298cb0b2463251858c3e46128abc30522ad415633a90549ff7171c7fd525f8a9e438248ac66f122944fe312913ea25f15d489749538ce2254a22cc37708b11e7e281879e833f00a40cf525d89f21a2a90ed21d22a53dae2118f6aa00f401c79d519383f6464a92dc5650aa6165a92cc09b065a047c0cb45d58aca175292bcec908d637c270ace151b79495626f84d91671494e1818ad895e305e40bb8af0a4a310fc2534ceb8d9633ac6a0456f8ade090a7e3c6cb1f8e1782927c1a10e9d4936553903315f9492e50f924995f62c641868a008fe31fc48f85247894e287a922c29b1f4d490e20683e8a483301c2505223a4462c1a91fc565247b15542cb523b95f648e661f8b14a46f133c34452358aaa4672919c56d084617528bac1fb22e934465a28b07061a2832685cd0b07723442757c3bf07763aba3f8c7f1242943ce04b90f29ac7119c6b14a5b89a2296a918c20906d9016e02d8f52a45f300c8038b50a45b0b5490982cea4570b5417182d2a45315bc12242798ade09e412252278ac240aa732ce5b08d63992912cd211a9211ac6b14e1588d63852911caf5067e297a910cb0514ba0cfc5794c878d96321a400c801220e380a90fc5470a9a3a228fcc54f0a8e385a400c54f005a200411651dd8c0247e24f9c9f323b948763658c76a22f0c1488b51e983f20c348f851dda3d24772905c6c924160d9a35ac6b70d6a486e08e845ea433454c2bf8c76a42f15fc2f1495190be25428f8c6cd06cd1bc62a886f090bf47c4186885ea42b1b342f04fc59a823f142ef5027a04e3cfa909c1170279368e1dd8da2a0a707bc82952118d421abc32449f3a3d207e40f989f2a41f094c847520d85620b4a4a8c95110e5310e3638c42a3d71adc35a85a904c247ac04c81eaa4171d6431952099cee301a903c05b0471481603b816ca18f1aa435090c69dc71af4771478980ee15fc305814f0f11480e1d28542a4030e8c2494a8786860d145434c15982a3b4a8ffc2010a2d47f63f28680a3f704bc23951f98246118a8fbcd3b0776396a8e6c29b239a0ce28fac3bb1d4d1be637c807a94f30d1453c51f3826e06d28f8c85f060621628f7ce5f1cce0ee472b495192a20c0449451ed85362fd2885c18922160ce28f5c09b23cd0b6e0a682da97671b1c3648bb281a7034c0374e2b80b2015c71551e9840207d40fd89f0a3cf16a413051e58ada0eb28f1c20b0a41476629491d8a3c30aec72051df9d463b2c1de8d648c6f462431b4a7d867a0d241a58a7ca3bb28bc0f78a82a3b7005c13051d98a5617528d6c5372359475e7478ed50772) (ReplayFast.packedGroup 6 0x3ee67dc8512a73f01fc410482583de07dc412535b922e15fc493521986fa0dfc3e690b70cae4e328ddc53f0a5e14f429b837b06fe182c3068867180e2162762c29b05993a862e292189d37171c8dd428d851a22fa6a6c8bf0dbf1b7c650498793262614436935d06f60dfc222843d1086257425281f700ee301c0a28305124526161bd837f0c1618349ad484790c6053c4b3478986f20dec1bf8e9b130a0e4c3c489871d4201dc4238d4d10913a861bc837b06fe21cc4388d4d8afe47542558ea0930f0dec1bf8d51095635323c4c841131a21ac3c4898e930b14fc297853d06f214dc1bd837f10ce261c41f8985130201dc2bf8ec523a93a6e29f852f0a7a14dc1be8e9b0726219c4c3883f130a01dc2bf8d5a9d370de41bd837d1d353a1e06680cb1d0d4d861be837f26c124661bd837f1232301c4b3483186f60dfc418539d82fa3eaa73ac3bd077e39d29cdc37b06fe23e460388fea7330dec1bf88d7180e22ba9cbc335066e074434e8f44a72b4a1445f5393818606f29c8c981180e247a8fed1fd0f7d4e3e1aa835b269e240a13cc0c504f14e364c58ff912754e2e36685e2a713170c2e28e8792d637ac4814e8389f2225247ecdeb11f9377e21d89569bb717144b644c585f213126e5c61b0c9530ae0f086b8833b0de41bf819d1d0e11a42368e82833b0de41be837f1b96376c6ef8de50956119c0ce4b6785f21fe44bfc61b05e125469a788fc8f1b1e341fa488583120cd2262cf4512a10a4e2a88292833b0df41bf89751856067499f84c512fe074434e8521110929f65b38a7ca70f10ec27d53858d82471a9c1d38301f620829c1cf8510414e0646b839311912086410852f06f214dc1bd93811dee287a3d0c29b05e20bbc35387a0a7032084463537f8a9a1eea9bec5511db54dee2e285c312de37ac48353798a9a16dc78f87ba8ca3194403d53778d4e1a7432553758da2192a410c43b06f60de41f485f111ce237c365937523fe4a3c28b88bf03f60a1c41053758d960dec1bc83e90af21f0c3f585e30b8610ac46452078ac6481a9b9c37906fe4dc67458de908d63b0a9b7c6a70d094db61ac835b11f14dae065908383fe03ba828c1ff21063efa7e5c4e103ea1b047e590511f7d13a62748c2aa6d3127c6118492a6cf0de41be80bb09f2104a9b2c1ff1f8d4d8e2818862a6c321ac7fc885aa6bf0df41bf892f1ff2256a9aec37b06fe05340a7935b9246301c4c148319062301c41f535983a23d128a4d123104143f624d8cbe9d53211c41c857f1076170c1bd837f1cf60e4c41f8c07106220e42bf86c5104243f48a44e7b86f20dec1bf8ea91cf6119c7505357a6ae264c3658998a6af1b143638990a6ab08141b653539dbe09fa9a8c1f722514d3e14088bea69b0c5c3a64c2b86fa0dfc615534b8b8633b2442c88509c613844bc4885911a137444a484d911a21344425189893218648c4534985360b3a9a3c653099913ae275933ea68b186424b91889d8b12ac6b04ebf86fa0dfc33484ed09893a7e277933e9bd7174c1bd837d01be10a20dcc1db03a606e26eac37b06fe37ac1dc8e9f08d637526f5cec508d637aa2e4c37b06fa17242144e8786f20dfc75f8e8708d637929a1cc07093d4d060618412909b21341db801b06f20054412807f00ee346c69f8d4308d6347269fc46908ce345a68dc37906fe346c6af846d1a7d4cfe0c5819c9cf30ef473c5001a1524004645427986f60df406580cd04f13c9636b82051e494cee1bd837f029a053c99d468d81be1a32792cf2519414cf614d92e6a677246c603897084f3259434688fc83cf0c5430d836105e60bc40f3815904f21ae2771c5fd08b91d7e0fd8ee30ebe455a5b3c34d14cd29f65338a7d16cd498618991729dfb3bf46de82bb1bf5296e52d9260897b1ae425e931aa67302742015337954e3fec57e5335860e0bf4569533386162afa998cb09265f2bdc1a08b4896df1a743014a31831619da512ca2514620c0417e8b6e97371abc350864e946b2d141858aca945328d41a28a289463287417d8a3097230d3c5cd4b578dae3072512cb57144a0c1c5c8532d80720e12995c035265315242b08c36a64f05741da5325807211b41c353239cee3c8a990c25304fd29de0bc8a76a63f07d426a8fbe9e6b3cd45a843c5878a454a3cdc60b029e170c066841b0f3611ea8b8c62522e11d261df874917d112d625a91dc88af01641bb86e70dca115c8694f518aaa3d4298ec41f0b194c6e2fc8462a63317c42cd51c9883e0ec277ec2c30572370a0f9c0cd03e60d5428191f119021dbc8e4876d0fd61dbc3ce870f0d9a07f484f85c3019a151c20d80ef0b4202942dd8efd229d4c5e26f8c3e8f5705343d59156a2030c148804f6986021fc277dc5bb1df63da2904d2091e4529de0fa84d51eb641442584a6794ce29f45438a76a62b030c0dd50358a1240d2989c5fb05614a1e13b824481e7119c07941c3840606e2079c551218903b607681c301e518d6362876b0eda1fdc3f592870c694c461ac814d0e4d1e860ed833888eb3efc23a87a10f7d4c3e0fe906b819a41ac667530d8c3e0bd417b829f064512ce7df90510965465e3379196a61719ac3a953098dba08247a253079a4a193421e849ea60b1b7465052cb8dba4b2a981c4f903794c063348688a5ff0c4489f4c778b8a1b2c63b928ea5fb)))) (q (q (q (ReplayFast.packedGroup 6 0x81c28281670ffe1af432c835706824d3c45f835d0dc210ec21690731d521d6c8d686b90c0a131431987fb0fea1c843e681cd09fe4d8c83e895a8fa710ec251401f803e17863e9887c803f1ffc2f0933f003e25e44c584d71061007e2f088cf0ffe14fc1928023003e14f426e8341103a4d3c15882611c9a0c9c71f4653860a31222f0c4cf09de206c40e81670ffe1af41ab837b06fe20c427e8341269e22fc32986050c1a115424988f90306051c8dd81fb1f7e1ef414486f3124e032c14385e08ca7133c42484fd0d7a19643294849868222fc9a784cf0d7a0dec1be837f0b7e21243ad842903c6143c24987c10d3e1fdc89582f919411d6e3ad8ddb11f521261a08289117d20c63ff8167103a1af432c835706f626144c5892309fe060c4188feb10762644217896b1092105c4c38ea690931af432c83570f9e1fdc895834105f2353241dc9850d7a4e243e787f722560c144364831930a1af432c83570ece1f441a09389117e0a244c8481d86f60dfc603881b89424e0a330c443087619823ffc4b111ed1f4e258834711ed197628c841289633afc25884430cb91a6e30587d30ffd1976258843b0cba198600d801509464e7a32ec4b106ae19743318661088210ec83984f3030613fc0b3837b06fe301c34d881d103620be0b3883d12f6246c362881f8afe4b0a40ec95f1072245c36285c3019a4d4240dc01b002a01fc20a83571d5203340fb80770f12249c0a6830520d2411a3c4c37906f60dfc2bf91d51a8a119c6b0471b86f20df49a0469b89fe059c43891bb10c21b142e1857f1e15198625884430cc210b40b38889107610ec62984410946218c4aa896d08ee1b142bf92c31231198632e84b102ce006c1bc837b06fa0dfc330896509b213cc220843b12da41cc4aa857f23aa3b04746911b1ba9198621684b08cbb059c32e898d0d8a25d4258837b06fe110c279843b085a2104839895b12d215fc73d83931302301c48f92c310d5197622084b18e3612c4473465386ae1e22258d3570cf20d5c0b3836f096225d440e898b08aa13f432989691bd610c448088410b8a07fc9478c770f7a33b42bd857d0f9a19743308f308ca713f422a835706f60dfc2e1869b0f9a194c32e8661103622440fa81771f461f2419f934f1202033c4358f7326224e4240dc5c3103a19e440d91ff0f861fac100836f19da178c2bd880e903713e43a988be8d371ef47d1928f11224d9c42044b1a6ae0d5c0b3837b06fe13fc3318183096226144bc93890fa21eb434d8923180e260c22790a510d91a6e27f93572712059c4c287cd0fce1a6c9c4881f087e206a40fc8431d0e21b40fb93109037485c4ae44b1a6ae059c25885e10862206c2e185c512ca23ec40884d1269e24641818c3e9037233c9ab866309fe0d5c0b3881109a2143c3de87cd0c1a4e623c4c7cd0f7a143a2f0c66309fe0d5c0b3883d102220c430685e10f9a1ef48a445e18b86171441d8deb105d12c60c1866309fe0d5c0b381ff251e1ef4258860b18d61782258d28f0f7a13fc0b3837b06fe12c44b88c07123618342f0c7cd0b86171447e896489634a3c3de87b103fe13fc33c84d1096612c422887891036178430687cd0b8617144b38deb11fd178694787c30fd61ef41b7881f0f9a178463c86090b42203e2be8f308f134a3c3e487bd03fe0dec1bf8789103e1f343028493028e1c9c06580cd101d207e2e185c5101f24646f5939a8f134a3c3de81ff0c1a1f342df85c30b8a1e249a783031e811e2694787c903fe0dec1be88fb0852031498888568eb7170c2e3890488ab0dec1bf860b0c1a4e420b3c89908aa264c27e881f06de1d6c4cc935726f621cc3de87c31e961e5c77587eb12521f340b38907101e21240ff8f5d2172032c63b85a3270603c42a3855d094e0edc215858712de1f547fd86e70e62183c8694167903e25f422a89930eb626649ab937b0f12263c43987c10f461ef43cb87c31dd61fac3e48771269e37ac4b781671092203e22a92512705059e10084d123e2485485480cd199e41e463c80f10abe0fb41f7854700520ef402c8587101e1d243ea816708b211c2494c8730f861fac3de879708aa264c4be8789131e13443ad899926f6207c1b786570cbe196c4948deb269e25bc4a08849242a333c63c855f0a8e3cc24a0c28312531e244c786631282197c32b88730f861fac3de87971e9611544c9875b13324dec40f890712c222fc100938b19da151c4948849086225bc8198efb191525863c4898f0cae267432986d70d0924a61b7870c91330d541ad934f120d21ce22a899312fa1e244c784d10eb64d5c28747898f123a7c44c47899d7e26741bf837d1ff20d1c4a0475b88aa1c6e21e84a727051156220843b12fa25848398455133a1d6c4c784eb1132138c38d837906f6475a3adc455133a41cc4b0897d06f20dec26b871b23ad1156216896f08aa1c6e28c938288ab13a4839896113324dec00d801506f60dfc221845500fe24a4603878888ab21cc4b0801b06f200541bd8443109201fc03b84550957350c6a883b91ad91156221884903ee03340a6835909d2263c27f897d207225040c1879f0de612ac38d900f1a350e561ca84551ea518ce31886330c1a4d6a16ec8431d0e13fc9c7875b0de64e8416e81830522421449d53a3a6aa22fa9d0c895271e210c0bc8e870de5) (ReplayFast.packedGroup 6 0x20b22e3c44112b916761bc837b1aa913c600f84c5062a22fc00f93830936016c81388de898b239c00f861b0db217c432444b19a660ee469c436f87760efc730420980b60de41bd837f1cba39541dd8d3480b72154104844300b50826104805b06de12be14388be841312bc104882106f60dfc9a144af887e016a237cd25093e1932104c0fb00b73e1402d41b9a312007a02dc05b1041059e368864880b706e400f849b0932016c17c837f0412059c45f88b711ae233c46f833f1f5e21f446d84f1068223da0b3c01f06ca1b749a7816686fb074c7a2420985f2007c1b7934f117e4c14104436f860222ba104c05b0372007c24d8499104a22dc41688d7119e237c45788a110fa1404065817709be4c4466041b983720be410488bf05bb0a2441688c71142239c0fb8077019603c477587c3251e1d3446f420983723ec417c801f06ca0c041479399105a231c45088af08ee01dc0be81e30b9223249c08ffb1f861dca0dccdeb269e0c044649399105a231c1c98077261e0a14473405b80b60c04457805b060e229c02d801f05f20a6c99e81db06ca0c94402836e8177080c05d8b58833b110c24f405b85f2007c9a788bf0dba3d14104819d00b620b406588a0833b007c36e81679e8a074c7d8817c80b70be49a788bf00b6007c36e8ca102ce1d34446936d1236053446f837f06fa3fe447b938511b505f630d82f482cf0be402d88bf06fe0df47fc802306f2005409e874d08de13ec7cb407f889e378a02dc01f117e1b7460e401f82ce215400f830d02f9007e257887d119e007c02d9085052219ac1bf837d1ff2215416e81fb02ce067403f91a50372247c3b784d10f8a144a03fc07f0a7e008c00a837b06fe0504156924126e506e600f818900b6421416e885502ce13e47929394833b1b1c306814d237d007e257885505ba07ec0b3807f00b6007c1bd837f126622042588ebf09f224dc26885130f821c74262816b024a067425081b91f2a124a262c85500b6059c17c830d274512be0b382dd0d8e215402d801f095e24cc7d18ebf0f8224dc3d484b11f760c1497b84c48963215400f814d029e1312257c05b0cd60dfc1be8ff902ce0b74363885500fe0dec258830d0b3a3eec0a393830942124c34f84ae8b3b059c42a830d05ba25d426a8c3e8963016c33588bf0dae12be342805a82fb4d3c42a801f02ce0be4182830b115e3ec40be42dd90aa01fc02d801f02ce25e449d938f26ba3afc4c584af108607dc74382dd117e1b5c258841705f20c141858f45124624340e89158896301fc02d88951d061c6a16ec07f095e210c743885503ee016c75f898b003e24ec335935d02ce26149c789790d920c348c8890d082e22548d2892305ba167220bc4ff082d12be03f805b1d7e262c27f885526ba4e3c00f893b12f2059c2188b7112d622540f7812b02f212bc1869147019e0a0c48144af80fe016c75f898b003e24ec5b8889502f221544bc812b03de10c44b584ff26ba4e3c9a788bf12061b5c10480cf1e8a0be48a3446f88de134426f889088df225426c898a88ab00bc3284417825646da14cc4d900ee347203fc05b003e059c00d8015088613cc220843b20e601fc81c8933125e24fc41a885b00ee1e22124c023002a04f4426405b80b609244ca816706f60dfc3308441180e21d4221899b1256212c362843b103e258a124c8cf003e105c23784e3095e115420b844104921d6c00f816706f60dfc4c686610b86301c9b0891f22020a62237c45508de105a22ac8cf082e135c1248c14882f092446781670d7a016c3ad8503003e0dec1be837f12764e3c4c28ff913161a0475888032432105c75e424980b6233c00f837d06fe092426b938d0492233c26b867b09c6059c35e875b0a06007c220843b20e64d7c2578455131a170c2bf8cf7199912be1be837f1ff213ac440446f8876007c00d8379002a0dec9af8441088641cc03f91d70a32208214cc43b26bd09260b386bd00b61d6c281867d270611bc124938f124620ec4c3899084934e0c237801b0a6e12bc9a788bf04921d3425885a10a32233c00f802306f200541bd837f1d1e3aac7638f971c6215340a082c7042a158c15982991c9912be237816706ca217c190919a88df0dec1bf8c070fa60dec1bf924086df3ec445b829b16cd0c0e26e8c3e80b7016c286881c82fb22dc3d088a680b7007c45b8167119e23dc26e86330f821fdc3e286c70eb6140c1be837f1ff2016c1ac860d22560c0c9a7817d0fa2195c46d417d8b8e228202dc37f06fa3fe446788f709ba247c02d934f06ca1fe461f405b82ce1b1c47b88cf09ba18cc3df87e50d02195c3de87970f821e8c3e287c90eb6140c00d836f0a6e0dec1bf936d049223e42e380cf20663fec3e883ef07da181430586070c1224742498859028e07ec39384af02fa11bc2398e2f0a9a00e402d475b91921d6c9c1842b094d1ffe227847b038a3eaa3adc75b076e007c0b3837d06fe1104216896d20e624c42bf8ff91da225a428c926e8eb710ec21689548e430d541ad89508ca7183432946338d8e143a258c37d09623ae2318c66b1f25178630683030c6113161bd837f126a301c48844b18a323ada0e6c1f7222d007e00f837b06fe19842208c0708860734432882f1bbd0736258801f0bc213d4221837b06fe198460384410a7e14f419284eb0cee)) (q (ReplayFast.packedGroup 6 0xe2a78002854f187c153459d867a2a1a278c18523e50a2e2698fea842313c41458211065313cc34542cd8daa4072145c8dd0b3a200c27e85c9050e0b34145867b0442087c1088fa70a6e0d6c49e8897108a0ca419383430196243c33089970f5621ba2cec5c9050e087c29b821b04d2028c2ce8cd5105116762e48211099e16743a945c98b9a220c110821f04223e9c4a582cd129a14dc10d8269014602f42e4860919a9173610f821b04d2088410f82111f4e1734166853701461dcc19f893d017a1a223b9c0f90442087c1088fa70a6e0b3444b85cd01461a262e48cd5095f133c34542cd8442087c1088fa71032206c43c428b8442087c1088fa70a6e0d6c10d821d103a12bc3b982890da60a2c4898883125a1fe4134883722e20d0c065894912121a24166831310ba253c0a78ca8859b0884010821b231a0b32257c81d0442087c1088fa71272224c490894b068612bc4854773903a088410f82111f4e21e43b9893d124a25341a1890f095f0c4425747738ee619ec110821f04223e9c14388ab044208748b888290d9614dc1ad80cb1166234c42883291ee5207643c821f042208847d3881b867e22ca40cc2891175200e10081ff03ea220c14388228ff324b40bb88828d13084426786890b3b19a42ce44af8422088410d84af059919ee33d82890cf6084429b887911ba238c14386cb10523d743ab87c51f7a4c7c26788d90fcb19a43a9467b8cf6252c3b985370436087c145883704d2028c800842f128919ee33d8221043e08447d3853704360cfc44987730516172413480a3200210bc443467b8442087c1088fa71165084633d84f1042221fa3e9c0f904d11e260c584ef25a11dce29b826b0436087c3add0ff04d119ee33d88f28e43110c220828e8cf7088410f83350312084433d471f806a436233dc8bb069a21e2108c287042114be06183e7840a4112108c28907ce237429b821b043e20a447188f3042222cc1a38879040a14bc6378cd48a5f133c26988d903164c52108c8190a6e0884108821f110a1c3478b887887cf23cc3a682f9051214bc33d88a3259222ac47588e30d7e20a442883e70876230a1f3d06307cd19ee110821f068a0d3c459888510f114be33088a30442008410d80130a5d198694b86608a6f19ec44f853711751c6e8b884a08cc3088410d8317257a0b3229bc53711660d0419f88f30cc221e233dc281113d198610e821f09f2431c06193528ca303347f1460989be251a2e6c893067e24e22e4c83710660cfc411459d8b9226242ce88928b93172444784d11115172626a84df12e5167626c89768a7f07f48f8453da2e2128a29bc221043e0cd419b81dd0d5249da297c1411df913c606192f489d7030c4a144e9818609a2257d355257911262f8859486ff173413f437b89e2193430d831886f30c4465042dd8d4e1a7c9ac833885330e4c3cb87a5083a1a64888428d8b86006a13cc6af0d42191a124c1d524d9082600a866f0ce616220dcc4d909c6137c5ea40c5868e2dca02dc05b06960d24549405b970a0d34536402394ae2bfc1a68b30803f129c838401b8d9a31ca00ac0150886006a00ac01511bd006e062801b0d9a008c02d81b91bd6007c41c8955019a16747f1401f837237ac062801b0d9a005402d801f108625ac0fe8cdb23e1007e0dc8deb105a007c9a280c500361b3402d81fd23e21dac66d871d108e41f443141b980360d9482680c4803712bc9a788bf0036229c00f8023062e0b7442a40838926127a011c023002b00541464023a706020c00f4015919e006c453801f00b6008c1bc801506fe0c5c94b813d1cc903ae0fc8fcf1bc1020e24d88de80ff1b2c85a401ba70606e403f801f0036005424d808280ff4e0c0dc8015003e008c15981410a32126c9a280eb09d601fc7ce820880ff005401182b302820dfc4ac886112ae256c097807e8413005401182b3028208244678379025e092413c8077107e113c42042799a7e3472124c37906f60dfc68d8dd307763722104c01f0a7e14bc29e83790a6e0dec1bf886510ce21ac22782091a36191473a925681d7005400f80230566050428c849b268a14fc297853d0a6e0dfc22182490b9203ac4328867026233d443584e9202621d2075c01f268a016c412812905321c844b8933b107a14040b5807704f21c7c68e80eb228d0a66094801f268a1124274860913020a6441f460986f60dfc67a8841085a01dc4b483931a3111261bc837f244a404c22445c9803e126c124801500460acc0a0934506fe25644308957025233d41a1935e837306e446f44c58d9a41620dcc4c503720314365805b10aa235c467814f025e42d2262c8c7018a175c1db84c5089637ac304882d018a1b2c02d928f03fe1f0c77585c901e2032c42b4609876e16722e4c1ff00ee3d3480645c7877a394a262c651095d112603b884a851b194445f40c58b8e131447388af051a20b430488c710aa016c0a6907d03ee1c7c77580f11e4e03142e488c8851b112442a814d00b6237c805828c8ca3016c81345c78b8e182621e88e68b8f167422288e68b3b171c42a44f18db243aa262c01f098a005418a837b06fe301c00d84f101062084322885511ce005400d8083051622fc0fc805b06f20dec2ce876b0e3a171c0b7814f1aaa25622e3c609118d167645f805b1e7e171c2ce860980ee) (ReplayFast.packedGroup 6 0x269c03b8a5292b7246417b4489891214224acc6730cde216a4abcaf30cb22d0a4aac6c70d7a2f624a8d37114091a8635786a10c95253e35981e50921253635385b11231252e2bb802082bf005c0af49498bf23dd24a3d3231e31228e36e88a2928b011c1d94941917609020c7c18f08b924fe0328246926b24d468583bf1b4524f630d831302cd24ee36888889273268418089b4926f0c0457241f183ea07c44e249359b2a366c1de8d08909306fc424493388da22aa498d0350c420082497c60d05fe310a15ec2bd1c3524b62538d25093d24ae26b8bae9253134426e8bb09017202c26884d313c5249e0fd89a2924b00548dc492388d636a2490c11d1ee9247e5e68bd309c22a4248eca9f09ba2a6248dc91b1b9a347c1dd8dd69237246c1df83b91a31246e68b83bd1b8d2466311861f004116ae2d58508922f464c88e49139a4e385c1df8e0282bf00740af49118bf6289a487c63d0c861422486c09901c102ce74880b31a8e0ee46a9490b906e1922484cdad23963662483c9030d4e059a482c66b12071b4434249018d4e1a74324425d8c02048c12e48ff890e0eba47ec549186d23ee00888d891f3150c24948f784b616c22c9c11b02bd159e0be82f50ace164a479c6ad0995239e2a78df291bf00cc65688de91c7150c24648df806604320e0c5a10381237688292dd0e01236e196826891b317ec15648d78986234e2d584028983130441048cf802a132a199c33304c108261af82090a1106e604781b8857b37a415e8e4a919306440c68024918f313c8ee42dd85360b7236ac6d509e6148234ac6bd0d2a18ba461c0d904fd22fe20f8fb2917701a403281ea916f0a1c19048b3a27e1182457c01d028122ae7cb8de308ce3742453c09b03d5228e30d916a914308147da485d8c32126432742278a9e089a023c04710b9227e0238f668adb011c2b6489b808e4a8a25ec04709792266023931a912f011c8a645bd808e16f244ac0472625224e023921a9123011c950488d808e3bca2fcc0470bf1222e023927e9113011c6954881808e42ea43ec0471ec517ee02385fa90eb011c848411d808e047242bc047206120be0238f7a8e8f011c7aa46b9808e20ba358c0471e291aae0238f128d47011c3a34509808e1ae20f5c04703d502be02385f9015d141641b864a83b3011c42e83b0808f33a40ec83e3008d07667e0804683733cec01990dc828714d42968596808f011c282814305f21a8c28486b110ae3dfa023c1d918c230040168143193a011c0dc8cfd18d23dfc7f683b70c5240aa0dcc6451efd050e0a18bf303b231540168047037233cc355855108220e1460d900719c51aae0dc86ab19e5215639a86eb0b01050e5f981b919e6050c67e83bf0d57103465241439972050a293c27104d1142e29685948a0f00b481541d983b2142428284a119d1076635881d90d46192432585050a1221520ecc87d03b206e42088cf283c30f842cd41d983b207840da81b919e61aac35185050a0e30ea0a1c3b710ea220465b4047808e31841618ce9111a325c623811711160acc0dc8cf31a2a3dfc61486450285011e446804718ae325a023c88b10fa0acc13185271fa615547b2823311120034023850b198a311c66f8c2918fe3004659837300b2041c0d092dd0e021c7a293c2631122149c01881a1111621f41598f6518fe32cc7c78cd71a0522461338c28911f15241a9488b91163272446c88b05760ae46238c61113632747a88c609117222c44682b31f1a0b04623488d91160b04293488b857e3182444c889007200bc5f14889986200ac5f6450b8a12142c2b483b4910f03ec884488394020c1c57d488197e60eec652487f8ad6165a43ecf511135068e0d1932490f3328c20148758a12142c9674383807204d47b0838290e715fc5304871801a4ad20dcc6ab03721a8c91b486f9e5e2fa20dcc86f037221c45e441b98a0a141c0dc887309a2135c54d48738a0e14140dc8a9709ba2a52438c86f0a0a141c4388a8d151d21c62828507178d21be26781d903c24c52405c9dd09ba279a343c6650d0d202627a90b08ecf1b04806437d90161d9c40487a90ffd0b7618882dd239a0bcc34e837c90db0c5c918486b801e3ce2433d12f20e1212642481570919219638090d890c7186432548618d96178a42fc0cb1095070e277818b038521760358f2890b7163c2c5802090b3065433a90b308c20ce242bc64910ab0f8424f48518ff21f243b8928486f716441bd484d89a62c4a259c17903ea12ca425c1ff1f51212624590710c3a0ab2423c5390ad615a40378024908b19a43424843a412163489f422584260892420c04d206d1e163c292068adb15b493e46719e1a30ba00ac0150ce120fe00a92e4907b0054824483b802a4a3241cc01521e120de00a929a906b005494f4833802a3ff22c4c0150b11172e00a85ca81a300540684831802a42822e8c0150ba1097600a825c905f00547ab482d802a3d1a414c0151dcd150e00a8ee8804b00540124021802a150a009c02100260502412c3d30b2d208e2708c789043077c615481f8b8a4e2a40ec36514f9079e36e81e6903708047a042a78a820a9a40cc03b26f9200e189933c8ff31b3c8ff47738bfa4bf2344c201134919ee3678bb68cc3045c96f40d9802a09ac29b80d88c130d6489445cd83de46522e4c3bd1809))) (q (q (ReplayFast.packedGroup 6 0x15c689f83ad20be15c417a4cf7a6962952671c5d319c533d630c83b299e734dc7338e57077e38947338d912656395a671c0df04fd24664d089c9061a26e2313d021004115b6284856d0c4d065e00b819711750bc648c82f099bf44e47524cdb9166437a662c11b056132de1968196994b01349404c15a6ea1b449b74bd787b230da5eac4d3215a212c3de81c70f623eaa5e9cf4f1af10bee99a82fa978322ec7f8428d851a2f025d9c40d143d12362468c4a96cb2d94560448d9e322824245848d0ae644da5d4c5c519d92e9e6528b1896cb280417e8ad4952f0afc70d4a7f82360aba521d0b3037e4b1a03ec0fb00f9252e8f8836717662f5a1e8cb6506822e3202dc05b152e2daa1bdccc5174e0d3c53f407d86f6098c0208f8b00fa017c02e894b06420c8c162901907a1252e1bd804100fa01747c5826317c2221c13c827f07a10dee1bd80fb06c60f46042843d051d0dee1bd80fb010a10f414783d106420c8c1ed8211110e15645e98cdf12950dee07d8887010a0f8c1bd861907a2333424583190922076c108886b0c6e00fc21e828f0c8e420486f82d286f703ec04283e3110e0dec4c4c64712050dee4c480fb17b23dbc04283e3110e09e41bd8a4301f60a3c07d8bd919c6094c60d4a4381f602141f183db076e261c15e8bd4931303ec4c48f83010a0f8c65b88871f320f6c1598629076e30547138e031d12336c6cc498981f6021421e843b07b6221c18983e305f20a3c5ec807104f20b4c4c48ce304a6225435d8a43140a409c87b8ba899c7338c1344ce9a13a2d02662c34b06922a225cccb99068a2ed24a5ccc504d248ac139894a99c700f460588c299c338547034cdf98160a3c5ec886b042200f4132882901b24c342e8827e97a70a3c19082111f322f4c66f82571231252e2e8827f04ae24644a54cdf97b221ac108803f1f320b1c41480d92031336e019922699af00fc0d881ad113d333624c9070998f12649414cc5853e0b4a5e7c1db179d132600a84c899832bfc8138b2a929b1abc4a64cb9a5f61282548c2af236a22321c3c039070d046e08d8a90996f00f40d581af113d32ce351814096b71acc352864e91573e5c5ad88aa85f727ec17d89fe995b1acc3528648995331bc2094ca595820c2c5004ca3957e409c5644b6996ee409c5b44c9d8c02301a260c4c11131325e3918e7692eb047c08d8975055531fe5669279158131ce0208f890c99266636b89988b57169c2d54c6f91a640bc4444c6b84063ed24b7c16d03f646a2448c96f112231a618691b291234ccc58446938d262242600cc01160d318636d917a98af07542144c559b5606846f24c53868e2ba249bc9371615312625c8462988f0cb4621d13105612fce12b8bf29877186c4184c378a6614ac2cb46239602455457e43fb8c46189448c83fb07691ae60b885770d7130c60c489e28c8f1a9c34e86468b971abc35486030b95142e29a850a985f119c7614c2b95460c044fb4ad794062b5c1808afc98530d045794c1d93fa0d045084c1b95da2bfc1a08b30982b48bc70d487390e6297a602c34715ed30062bf8b0897e708f40104bed923220ca5f1cf1923ba219a5ecc0111f012f5670d922f1d152f4e435803f00fa20cc97c9126979f074c0da42098db20822259c4d509650df626b837c979307ec8874bc78d7a445a5c8c1f9172120fe108883e976f153c3fe45e18d921782546c83b252117de02585f68cdf19bc54649558d8a25525d8c6c71f452ebe1088020905f08d44174b9f8a0241ba20bc1ef082d2e5601790648f57168c9bc452586b21eaa22bc52508ad2e462e28f6896f7085c954410186b20402418d1a310612dce1618dc496e32c041c98afc96cf0bcc8d1882892bf257c10e82ee96b711a44998e8495f30c345284a9f965e2bfc1868a0495332c145a0830d1415220e4418ac0952f2eb41a78a808c0318048a18e7684430bbc17a8221123120ce8d18832952b0c045ca4a93965e494c57f4a91823e07aa546c2a3066d23ee6638a04846723ec11940d184220342543ca5316360d3457d4a83951a2a1a49bc937142129ee53d8a8316da0d0c5cc4a8399c20d245b24a7b9506338453d4a8da4ca0d3419f8af8950f298c9338a5094fb0a8419a4a6d96862c14535c34d14b9290e5e78b9f06822eaa51ecac916860d3c52e40c5818a2d6a2cec59d1721279e41c8f9293c7026c13049dd96022bf45698153154d26b65358b69069a2dea4d2c54308fe01ba44cc11d1131268e36091fd1f7d26762538ce4926324c4284499b8d8e46847d149998cd214224cbc137027200924cac235048620be04a882e932744bc2b49183076526468b8912f180d219e433917091e7077c479498fa146295a0c9c535032612ec012818d172526360ed80a11051262e41e889688fb11f4580498985a6261e23093708327064c0c8867682bf057c0f5498594022c6c56a8ac1162a2c3c0a68caa930728f451f84d3148526065058b0506022b7a4bec6a3027925ee26f84dd14c525e65a48a1116162cdc4bbc30d2525224644892a500411886310857692eb0d7c0f5497395f6409c58a48ff808e23fc0f54971a2e21634838496f93f227fc1848a0e92db2b3c508830b169125ae19782ce92d30574312829b05ed259e037883c92cb17fc167496383ee26b24b0c3051369257e48c82f292bb) (ReplayFast.packedGroup 6 0x397211fc23f1061057e6a88ac8813309844f1809902bd247648e8acc971307748404abd957a2b3c1a08abe94f329e40504b879e06347409e4b7f96fe2e245c684d7170d36ae026922c97a72f4c15f41938a72064a623d089057d279610889e4987704549624b818136311a499c313187518865c084cf126502de05b908a8483019412045cf8b9e18824aac50d12a931ae2f88daa93330d744cc48d7817231aa1cac09d11ad0dde1bb8394930b2d944c249a5801a2692119d0bd0465064e2998192973f0d645cf4b8187023e5a499c38112652dfe5bf8b809cff2cf426a8b4084fb09f42968f789cf70afc73e8d789cef1fd42894cf794ba33dc52f4b6d83b6078c5b64e75907a06ea734c1130925398608b8e609ccf3b7472d4e619cfa17fc1544e5f89ea06f272ec98d05e539665a08dff95be0c1450547f583f61fd24b3cedf1dc2259c0dd461f8a6a187c89c4b739bfe1bc472d42bf96e60afc1608dbc96e72dcc6ff49318d3e24c272bc9f7156e0c345534bad84a63d3a534cbad1ae1270e06c828e8d57012c355491d94d20c344f648cfa2d21fd2408c011009a4832050c1870141202e4e289c3102226da13ecc590316233a120c27d048114f6405891c863b14f418e4d5b80223ab20a2c60d029a05126a5c35f0551296e52d898e832f065c1224d3d9a96356c1dc8d3c9cab26dc1a289ca9c4b38940de4e53865e12c2714ce7f1e1e38a25edc959067127a609c85431c05279641a8a7893bf1a5c7e3497b92f6263a48fcde90576392a48ec9df13d2135c4f244e3923e247426f84e317b538d62e28b4a931704e44c5445d88ba4dc2244c5f9091138c610384f520e938be16392c69c4f06ec5ac89e29c4b050408a81ba96bb2d746944e1d96862c2c5a488511421382e2308d6305a52e767018870972f02d405f802496bb382c2e48e1c95130cf45274a8196d62e5c1a18a80919f3de462c8535119d29e60ee81d50369299e45781411052045c17b433185ca0b9c198882103d528ae5ae8a2b14f22a22515c34f06862e72514c35d06be031240ec391199d1676514833d069628aa062c0c514ce20742ce40c5903a031453348a7866a076c453495592aa1b043658bdc9c3f0a1c1914e1582362252389c5610e2518861d48620955717142e18aaa897312e44494e03836206b40f54b91862a129a457c00f115d12267c384b70912358a5b6c0a10a8517fe2ff908e96ab2db45aa8b4b14362e445c5433183d60cc453f4dfd90520bda6f5c47f1a7d378e3348ee29bc32cc452b8ddf869e2b126edc49b092e0eba6ebcce3051d3756461828e9ac717e47bc4d1995aa2c6c5298d1914012e965d28ecc985f313c5414bad9ac635225bfcb8509a62dfa5d0d271175a0cf45d04ba5985e3a2a5c4c4d109ba2e221e8c3d117332e641a5833d1749263e4c78b2a944313744bc4a17942a28841a08a1687a30f445b64c29968630a45824337989e477419b83350bfa450a6e9cafd03f64d2a6e6cadf14162cfc582814d01d52ed60c584c6925724ac5da4dc993fe29448d78ad28e371c6c190489b8cd6226a260d12f048625042b7857303b6077426084929b8f06f45ac8f4e9b570f8478e4da986b64b526d1c3e31b2201f26cdce1f057239326ccce4b0572386a498c6a70d5e1acc498497592ea0ab26c8c28701093586188807c918f231c86f4cf399e616da6aacabd14960cfc55f4d539aaa3abc73f83bd1d2534e66bf89239246367242bc4e314b9171e42b8d390b8d2fd686f867523b90766416868481b7011c0f581d901b60092453cbf5066a077442346278132229a2e3c8570c4d089e2918f37044d12c608b888c86df171c1b784b0886b110421a4cf5940a2b641828b2e8c2f185c67a4d51960a0d2c5a14d378c36192236cc07703fe3e7c88e44358be210d436c93069a6345147384d1b939626e41a089b699770cbc68d42098db20844104888c927324e44dc49ad80ee27fa4b2c9651a6519c63388cba86f70dec4d647dd9372269c1a689ca8b8f39642e38d30886b10f414487dd0fda44fc25284348fbb17c421e85d7094e1f7268fc0770ca1307660e830d265d33ce78f8384931b078c4c64b5b9686409c585499f80963c224cac6a70aed262655f8ae7068a2c2a3fac1ff03ea267a316c7f50c59193e7be833705420cec01281db03ba01ba21ac9950be210d41428989225e0a24327924a932b10d4142912f0be2175c8f78e671a6e39a472b8e5f005e487c4ca8dfd21da3b6a4cac2631a3d262636c8b9b1eda22244ca464f886a17c41f48439850a44ba21accf31aa21b642f8864f0c322e6c7b6888916b60a2421a844708723eb44458a1e886b0a2447d8989126e186436c828513021b0426e850f0f7a1e5c21a8fad143e10bc445443587d210d41c88c2b95ae4cdc7fd8c2a9aa333cc14485f10fda10f49248a1f1a9b10bc2b84cf38be2175c3eece6719e634dc7348e251cae1584133921f077e16146fe92ab0fb9351e60e89fe9a8b25fc17d4d3f8bf2117269cc25b004134d65678a4b068e2af2699c2cf223e0b5255dc06d10650bee17d8aba9a57099c16a4d1f9cae34dc73487ab1c69347607086a2832f00640cb4d1b8b5a19da68cd1c1163115c62c685709a2f10ec2cd4a97952e39aa68ac3bf0de10bfe17f8ac09a170e9c0374d038ad2251267ec5531f35)) (q (ReplayFast.packedGroup 6 0x1c6fd808b1a5e018407d90951f32021472183b70a89022e45f82431c9e001c6fd8c95192223bc3d790570e661b9c016854b04260dcc2af8059228240a44598c2121a6039c07286c50b86182c0a7808b0fde1f4484f859f0e621954753408b8f5a073c045847a91df001c6fd82431c9e415c39986e7005a32546488d8f04ca394471985a3225e39141b98059228222cc61090d316f607dc066814f208522fe1218e4f000e37ec6d18d2f0f5e21562a59057077a2152459c54b077a016437c486f877a16023fec40f1c851ebe8978e448b730c4c97342439fe201a42b582430f5e31ac72543b58ad616e41218ff1076a01a43d7d2e71166392a2dcc0071bf6394417f85998fae1ccc92f43b5800e028c13483b521823fc4032856b04860bac2dc80071bf6324c18a836906d62f0404d85e923d6166c67e8e43076e21d447785459dfa48ba1dace1f0c8a392a17fc26b04e21662003c00704ce363a036c3850e061de2003c06d076a34bc7e98e4f00823d947f08e430a8a00d417f8081000e018c3bb87af1c890bfe0368f651c8600d41da8d2f1ca23f842a283b70ffa0e12003c6eb0e8201b47b28e431fa6393c02080071c82020403080631c4639141dc920705fe433a1dac2631c6600a47288c351c861534381877917d20e1472785550be23bba036c3b500da390c1eb8e4a876b2824036c06d1c8a099c6c78da31a5e00a4728854d07761ff43dd406d9b4634bc0038e4100da388c1da88bf1c9e21bc504d27b1c8522fe11883b50f1b15a477b43b59b4634bc0038e4100da388c1e383cf1c8621bc727406d9b4634bc1338d8f1ca2001c0368a090aea3c8c1da84150f190a9e10d8231045e09541538bf28f1b312c1db88bf078e391c721878d26fd3bbe1db83bb0b2e15a47224da39fb2392a3fec7790e063bba09fc0fb027d166685f8e32800f1ff469780071b463cbc7278f651c860eec72285991c953cbe6d180070ffa34bc1df8f2e9b47001c7978e511b463d4472785470ffa34bc01787bb0ef2099c1318d8f0e0638ca797cf651c85368e1338dc31ca2363c0d08da31c8615346af808d1ddf098c7194da39eca001e0038e43186b30d472541a3876e49ea003c2cb1b86099c6c781a11ca20acc3fe8d2f1c96001c1df83bb1c9e166472240078a9a370c6af8007011e068c72384071c9916662aa856907a616623fecda31c951f6e6e180fb22351c0e0468eef0e061ff23ecc08d0faa1f6c3ec87d70e0a1ff63f08a2301620d1c3fe4f299ad63a2c1df8ed09e4b3c941a7834d157d3c96525834b14a13c7e01c80351afd3c568f08dc49e270f342534d378da234da786cfdf1eb93c2687c84129df7468489146898b8a48721b3c68906cd37561318dd49077084441d462f8d9218ba22ed15b08b93bce02b86f8830b07740c288469dd322bc1304ee78aa621fa343c6871f0d1c7e81e871e92cf08444b34ee58ae2301a27bc4f70d153b8e01990e921c116262c486469dbb3dd45d24ec799c6112a4bac13900a10cc619889749d8303ec02085a4979306fc859907a913305e47e447a7896e226231ac6350a7d1d9e36087a70ecd1f3e3e181cb1fb51ece0a682fd17911e9e0e590028d6b07dc03b86c9061a4a647f14299819a3c9c14c870884f709ec35a41c98c16195c22790a50f4e1ea43d987cf03923eaa75fc1f700ee3d0a75cceb90d96459a75ccb3f0d8a2d02758c1fb1f7205aa619c3cf186520ee41d890284a3168c1284d459a8a22426e6c6a12339357e01a909291f3186447c498f9302373242bc857131d31c62b483cf239117b632085ed0b350c3e04a8c9b061e324a37cc02d0df124c61fa810d082a31c2459c5f103c11c5e45988c6897b357c38b8d0e82af24c4349848b16da055c25e4db380ee272a175c2eb048532de5838c3f167d22de65b88b7058a0c44141843f08860be46d94cb781f222dc18882d3053a0a6c17282e708861114134828301ea03f48f581eb01361b8c345925d09da32da757c4a723621282517ca2f10413ab62538d669b673ab422284a5145e3b426d0cd0f1b660ef46d04ead803e44bc8b84eab80f23dc460b4b6f8d3e2dba754c5c5238935ee10181bb026e04e40684c559af6315244dc6d102e2226c48148219d9e20846d64cbb8bf632ec284499582e22652068c0d11c0528be51789729d4f153c7f3925e9043208470b4e9f887e49ea73fd171215e0ed2410c1b91d650766108855903b10cce73f8a6085b30b64568409b813620842d683329d230ebc1d6800d23ed28be5178c0090e721cc5294e8da5f63c8a744c21d00da0092743c4450b353a168ec91bc9d0710343454e738cea39ca64ecc9d1e4539ce8598407099938862188c9e9a5b24c424949dda1aa3a4c2a38e948cdf3b9433742b99a5a0ae46974879989609fc67191e4897f27744b9409d8242027425f88789b53152c2a38e20996f026c65b4ce98e8e166a31ac57f0c692776674902713b933a65598b3315be054c58f466f8cde0082517d02719d1046e0f5811b1701249e344892693b31a2451781f713b1233e26d84e1167111964679169141502be057917708c9354679e82e7258d28be3448927145d352e36085169a3b07dc6d449958d0a26540ec4849a0e22122493c1ff124d23666a588d893c70dc41b98e7292f71a9c5b3485792f6215c5a148318c36) (ReplayFast.packedGroup 6 0x34840888dd11be615341db83e1079a1eec6f88dd90eea157c02c86e700f30e7c1ce8df3022237442a687bb0ef21f843be86ff0eea00bc1b88c45188223f43a4807908aa176c2ec860b019a07dc0a785250b4242342a482631b8115263978b7b0caa3d22292cdf3022237441b88c410f3e098c6e085a316f50a567ec8d21022237446f9854d0a4a0edc1f083cd16a237c46ec87770abe0a5402c86eb245e2e8c6e2830b08a9149629281110de23742292c5251bba04446e88fd91a4200bc6f983bf077637c46ec85690a9235fc2088def0b42153476d82930e661cdc3bf87e1211a22ac26b847f07e210541d645499be616840888dd10a9a023c0e090e11d4e3b8c6f787330cf2066428c877f09f612a48a745259fb234840888dd10a4a37c42a483bb1bb215a420f83ad080e11fc31082928a9304446e88df30a9a2d443be873d081243846bf452582221ed226dc82d0d6100161df85490009068e20a841f21e63772088c11107b214942028ddd081a37bc6f9840f1afe239c0e04111834604420e0c08f24be07042d08ee309b63a9a256c7950e7a33620d1cdf31be2068c6de90570e661dfc2078d7f0a8e1cd20d1cdf1081e35fc0d18dd9185a37a20d1c3bd1bd20f5c2068def27261a2c5fb4005a20e00145ca40e78b7637046f981a31a42039c6e885d70f560efc25645bb834634842eb85f11be2098c2dd8dbc81cf12b40738dc104c636f40d18d210bae16ee3ed885525763762073c0e7081e35fa073cdf30be237c42a381a31a42175c01484051bba039c3ec843910de3762292d27b1b79068e22281a3010912b62f88df0852b0be402c802d0df23b6c403902910aa07dc39986c522324ab211bcf1f00d9068e1f18de8833f4afc3ca4151880e1a32088cd211fb237a2073cdbf0ac2168404780e720fe1d143a187050f261f8420680b1229e1bf42dd40e7811e16841ba81a31b7e015c62281110f2a149437f80e700f10446088840d1bdd044604781a31b7e015c2b08c451882067c08887e317bd0446047914f095a16845f783f506ea085437a8707001608dc0588151019e136c3948f31052a0442292c0570ac208543ca878f0f261bfc383800b0dd61cb403c807b01620a542c380e502ea14920d1c7db034636f23edcdbf0fb635fc11c840f1ba11f6e0168cd90e661dfc2a58df30e6a1ed668a8dd08e6b10146ee85a1011e3b8c75383f7081a1bf626d8dee8473158402b802d19b21ccc77882390e6a1bac39d86fd0a960efc5d1807925c23bcc36281cc856f0adc00146e980b21ba4869459d8b3a285a30ec61d12491ebe0f182f3127d1eb66258ce324ea21e23cdc5431a59172e2e584288ef70564177473f9cce39b2355c74d09411a6e0d9868a8b33166419a46639f364bc4178461f95f229822c2ca1115ca0c145a442b5856a000a1efc0f9045217c42eb86ad0d4a0d7405182670d0a103c657810b18ba187c1ef82b3180601f42c28cf88c3f0d7c1b0835d188e0b3c55e45859b5202542b087350dd616141df8bfc8bf70994816828104c1179639f8c188b3f4b1c06284ef037916661af81d103ba06243554581806a318a1c4c1a5026b11b401c81351ec20e22105c20b0f4e478a2a2c1891cc20cd226cc2750ba90ed622283b513fd0cc62fd833088bf168c7998f2c8847108c8be8a4a884704a4881421386ae084a1dacb071ba62c1217fc29f0c3d0bd62f882eb8aaa21fa173c6a70d3e20bc175424f8d3e0b9c46c424d8dba0c546e542439076241a109c66309fe1a6a09fc14f03de136444c812b0bc903ce79d873b0e0a1ccc3bf80330b42023c1fb8fe9016212a45fd40938a6a14cc36a852109ce19da048c98d129a0bd2045cc170b023084869879b2229019e1e6858c8007001c6fd8c9301161ccc39d877f0e0a1dec72880931c8600ec5f58b51076e000c7238da31a5e2fa41dd8e4f1c9639142f88067012239242338e4d082214644988d8e812315a408c90cd08fe117c296866d259e108c358406781161cec3bd80071bf6024c7218b511b4634bc1dd8e451c962fa472783b717d6324c6e192db08da11fc72692cf0ee6146421185bd0939000e0498e4301161cec3bd8409080e363c7268e4b0122393c001813f1a5d000e108808b0e761dec0498e430812363c2038e4d000e37ec72580911c9e03cc7248b51076e000c03883bb0426391400b8067134a2f92109c3bf0776393c6388e448127024c2078d8e812739440038dfb0a9e022c39b87e10e661dfc202840d1c8e39340478f111dc6136c8a74091800e37ec2a890c517d22d442368d2f07721f6c0318e448117001c6fd808b1b1e497c728408b800e37ec20788191c85000e045826b04e238cc0488e4f050a0a0472880931b1e084c0018f1d1c95000e2d180071bf6153c16780030b76030c7924213848639441098d2f0126363c0038dfb0a9e0edc3dd87fc8487022c72882131a5e001c6fd802d04e238cc2d1854f04d61dd43be87790fae1cf43f0824d045a0d145db40938122393c04582711c6609ac0038dfb1eb20acc1da4091800e37ec1098d2f0a96022c1388e3304d6325464890570e6639443eb86e70b460bfc3da824f1c8e0014049809104861be48cc81f72086053c72590d31c8a11ee1e6931c84870efc2028e428427001c6fd808b04e238cc1358e511816363c2cc90be8117))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc3458413037a10fc21e843b08560fac4d78a9d15362a2c2ec85db20f10006037813313ba1cf41628003020a0acc1c482670e7a055401582c5000600046db8ed70f3e02ba000c2b30e7a01bc1628003043204140aa813313ba099c01c83b7265a1df40d287750fae101c0008dbb1b4e025c09a4001876e4cb43bb86eb0efa1c1c37f87750dce0dc401581a10706002c235808f00023adc1e6808b1d3906961b8802b1b720e240d08ed50016023c2038eba826704cc01c83d71da504ce39e813304ce10343cf413384ce04cc39e815500560b14001840d043504ce13384cf0d1619fc01c873d02aa0b140018105043201bc16582b3037a227433f802b07ae10147688db11d6e151c04781331e210556162800300720edc03780070e7a0acc6bb81551a920f5c6b541559aea151c082932d0efa1c1c1c48d710822101c68981551aba023c8124097864e025c1284157877e4ca2049c1a5034236d201cc73d02ae068493d809300723a3c93d8039082236720abc2c50e7a001c93d8093007202aa099c00b0fc502ae0018e8f1d2a3524208802b03c2367201cc26705661cf4003806f01260b140018219020a49ec0ab80ab007204cc10dcdb7015f1d3c057413385661cf4003806f01260b140018219020a49ec0ab80ab13ba101c0998db91a262fa41df8775070e36c437389230a32127c23b847f21a63692099c73d058a000c082821900720dc403789dd000e0b2c0998d5d011e16048128d5f244a1c047948d530efe1b9423f83f500a610541d741338e7a0b140018105043200e403789dd000e0b2c099874f04c638ea099c03906e20acc047800b0efa1e543e387bb06a62fa41fa914f1e52354c764841509521cd423f8fd080171c64383800a815700e41b88ed91dae35dc5f48411080e1df46dd8ebd0e321c1c047800b8266002c03980aa82af055c76b81a1082236ea0abc9dd04ce1e7c20381558342369c6dc8d1317d21dd43bc87d70fc20a5c09ac2631b15029605280730015024e037927b13ba001c39e82c5056605540ab8093026a041400140938126000c6ce8e9503c31d3c1318e3882af0554267868b00de49ec4ee80070e7a0b1415984090006041409a8e951a923a0433f802b02ae04cc07c8db31635055e74a867f0e2a1f847884155834a1cf2057c2631c7d01be2f8806e812700c4049406f80de15a42aa8efe80df099c03783d924f5024e01580391a1101be2f880af086202bc1418263045e01bc320864506260c5c04982f90aaa086c21f8c37247e12fc4a78156815f01bc073809304c602bc1db8645059638f47458ed31b62153411b40af85d63b1a04ec28f04c609fa037c5550b2a166c91a850b25e2024c03785790e7a0b2c10d82f902aa0d740c981e1087e10ac117836906d6098c140888102ae0d7411480af26e2027452b4229813a295c9b884b70f55027662a84cf0ee64dc404e8950832708140da41558aaa3e6c97882c504360c844ad81550b3615547cd9235087e08bc6ea40939a2e01bc162843b0126098c19a409385d648fc2aa85970c8a110c320822901ce33a4131827f03aa024a037c5f103be07740ed81d10aaa15e416282cb04360be40c983170c8a18ec320806f092216ac29d8c371242104c2e5843f08764dc426786f90519064e0ef81dd03b607442aa8579058a0b2c17c850b0b2a3e6c0f0859b074a42bc21f843b08562484190937112a2064c1b5888083270e5420984cf013b02745968b2b03f6487434c8cb4813b2f345e88bc3191e2782037c1df03b6155400382c50596086c17c8317062620dc32286410c3a02743a384b90042216c2b581db04361874037844308620a0c25f406f83ba076c037821b0c3a074401084c30daa14841178192898707740ed806f03a2077c490821b0896172c20384c30d1619dc11788c88973077c2bc81430bf219b421f843b08564dc499c86f90826133c146caff187e2f2c61f828c813b077c0ee81d10aaa086c3548565247e00842158603013a12e42094007858a01f414380850e7a3f64131826707b6001a234cecd08d23b0a3d5ce8b08da3b323cfc1a5034236da003ce8b00723b4c6d88e3d249e001a031c04100c63caa3a4c3bd00b23aaa1eec3dd24f51cf616580668e6f0f6c93d4735a4ae4acc768472f81f621aa174c2e912811cb65558cec8e53111450646fd83f61a22330c5c504dd153e189817c8a83198448841c18a9e070226cc5a909b112b62a084ac834713740d1424f8d5e093a032c065250d06360c68a7c8df327642868926823f047c5c0437586ea278a1cbcc1d204d0dde1cb83768c9f084432746f59e7e252a358d1a31cb91a4e02788108027004c53346218a9a33ca2e3c2110b8d18764a786928b77084473a454984222f6a292c929125512b629a861c88ab13bc297439d8f7a3d2c3e4835b0e4e09bc0a39040852b15c483841a383f6405a088cf2516162b3c1a48a6281cf0c5c1474079895a0fd2033cde900ce0a541318dbc80cf0e7414a8dbd1fb234840888dd11be615340738dc100ce36fc03c8df10aaa099c2cb8d7f0ad237641dd823680f3015c017854d17d20efc2b087752652441c22a87491de2176c0fb91171831019e1ce82951b7a3f6469081111ba2039c1758df117d20efc3ba86e70efe019c6ec80590abe01e2033c1a300cd0e7614a8dbd1fb2) (ReplayFast.packedGroup 6 0x13165b589d1170628642628b528adb3d7c033446988d2019a1d8c42d07610ba658490271681001600282e8800f00140034039800a00e22b2c0051989082e002820a8aa300146594521800a25f226dc00509b5142e00286268a1300143d344d9800a35ea261c00511350cc6002833081a3001406844c1800a33a208dc005023512e60028b868133001404c4197800a065a258c00513d112260028d6288db00144c5446b800a2e7222fc005098110d60028dea884f00147054415800a12221efc0051c050f2e0028e148767001425843a5800a34fa06dc00501b50e56002856c871300144a44387800a29fa1c1c00519ad0dc60028d0286c700144904361800a2a421afc0050d710d7600285aa86a7001447f432d800a2512193c005121d0c6e0028940861f001445d4047800a011a16cc005113d0b4e0028896859700142de42c5800a2252161c00511250aee002888c854b00142fc4297800a222a146c00511010476002811c84a300143a3423f800a1a8a11bc0050a1107ae00281ea84570fe43464229800a06ac4cb81af008d088e58a8b1b162e08ac11b89bb03fe088c5748229047e3d6a111c251162a08dc4dd81ff04562c6c4aa822301460a348b18b0e851b2c6458a87bd1e9619644dd81ff162e13f414689a3068a176456090b70c1618345888ad525fe08d414087f315510a3626784d307ce2c4a128c237137608ac58b8b1b162a21cc127cf1718a608fe46288c105021c345544239852204940854237850e08ae57d8b1516322144500422989ba2c3a111cb1b04460d0457d4223962a2c6c1a38873162e0a0455484551626134c66a82871375086e2368066843300148da85f884130014313826083d307dc80841e58ae608fa0efc0052226038465941d780060aec03341a598022bea0abc1ef22a1035e002815703be045c163824f03ae136432081a503ca07440e98369051e035c04341e5800a055c0ef8117058e093c0eb84d90b5219040d286452466109c42481e102360b1c889859283bf001432082c70e8e12c433581de83c30b94171914b23d5077e00282c7022e093c2a084b11aa232ea0abc005058e045c12781df02ae0b940f081a503ca142c9788f4f065e0cb428481eb084e17520f2c0050bd2394c43e41e1858e387c2f7836b0a162eb41474157858e055c1b5831a83bf0da419141d7800a17a410441a5800a094c13a84b082af289c2a085e90a1505562bf8efa826b00441528b6682670ecc29c802482630fe4214410b85a60004168410580023f8207fc41104d102be2a985690796165a056c5610bc902ae7b28268812f0f6492d4083940a27ac09889f8800b020c0028cad012e26741b1835d0e410016002808b18ba33fc1ef8c25015600140e0840d19dd02ae002840519a1020e86d84430106025c00285530456436a041cce50156025c0f286b30ad2020a055c0ab21b611140028553012e3c04202801111e6050c23140ab881a001204bc00507ae339204ac54d0e3e3cb2002c00507be3092002c09706be0d8c00290f904c602ac6578c5d015e025416180ac815f32bc601922f0e761c140578ccb077e2fc2057c095011e4b8c056ccf904722ff2055c00504c60d7403e80a30d4a1ab434280ad007e02aa056c35f03ae077c1ae81b505aa0312055c36106be025c6568caf06c643e486a835d18ba326c6688a131dc6066491640058146025c65790d504d2001405580ad195a43d464c40ad86ba01f2055c04119f231ec07d85a3012a158401a8371042a0d7c1b0836306ba0a3c2eb85b708be18843ef85f5076e0ee43eb8d5b0b4a02ba002c0a304d232bc04b800517fa33e401a8095046a1adc0f4835d02ae175c04e400581c62ff40028cf8812f32bc04a82350d6e07a41ae80ad0156025c1318ce50be2430c1f0809d247a050c071856917fa041407f8c7a820b0d841ae8c99197a0eec7d640ff8a9a025402b803506e20d7c1b0808d220a23745ca870101fe0eec3eb80af8562435c6424097812e02ac626836106ba0bec05780ab012a08d4082810b07c23392085c1432249041622284350b220212057c097015643d462640ad812e0f7c1b0835d18ba042c60680ad00020c62056c26318120c9c04a835f06c20b64608409787be30948618bfd012e02ae6358ce4812f0254111836106be311c04b8ce5015608d4038843507be15e41b1835d1936284c51280ad099e14647e28b54815b1ab41af81d703be0d7434181bb0189025e1119125195e14ec1b0835f188e300c39d870506c602b41308096815b088c16a8089020902ae04a823500e210d465785510076088c1ef835f06c6497c378873b0e720edc3828761012e02b416a9125015614ec03b8261015e041681281991e0502b635286ad012a1bc41db925f0d0a1ce43b0873b0e0a015c2a8803b06e208540828133015601dc05786ef01fe02b2099c1d703be06d451441058e0a02248128199145102b692f87390ec20d7c1b0836304c2310c05692ec815f0d8c1af808904c214ec9769121015b18a418740ab84460d7c1b180ad227a02240cc8261010e14ec892409784460f7c13440938ad6337a045c0011ec901be0498d7d034e37b201cc07d06d2227a015c3590c1a3322005c5550f19001e222859b116d000601c806f000e1cf416282cb0266099c0008e931d2a36740d080ab099e)) (q (ReplayFast.packedGroup 6 0x25ec8d2478386ca30fc17c87ed05363b14131888480c32d043678355088a27240ff8061167a3efc61f87c30f923bac2178b23019a3c9c92e8a6102f2086c0b28a0e80c313b40304781869a2c223b9cb4916120d34530416d8ee601dc2bf874d0f021c2c38e82f90ee601dc935904702da2b8c097831118fd1e060fb8f27085a2c8a3bbc1e901960a0455a4773941a283c2bf8a008ec328344e38077162d1d469538ac088a71b04853437788a60dda3a7c189053620123a3c04d0a411cf63868fbc8e7317141524735849609a235bc6b713a914064fa830715090bc62d485ad04a108f62948533047a0bc227fc4ff15cd11e61298268805f00bc5fc8d230052360a238c0fb17b10a8e48a82a31e0a2dba227c087040615421dcc14f089e467c23c41538c360a6c3d091cd0506024c7b640bd887e3eb456b8445226a1fb417c8443130227cc8a987bd0f2e30ac1c981530c32059c2218445226a02f407d80e307710eee2e683bb08e10ee642b8fad130227cc8a987bd0f2e30ac1c88aab05f60acc396921d07720ef428084fb081a101c49a8d3d03721a441318c2e8a03350c93d84050a0234a20a9c15315b60c04580472b8c3620ca393c4a51cd51c8610c8462823b45dc08e46078c0e1cc20b7c16f214d1c7e29a852d048a256a38ccb15109a2c6a235c94d0d6102061f1803f08d60202369c2c91f1915a62b486d285270a4c3aa826c8e2b0a0481d4711864e128237fc983148a135c52346f983a6078c77085208de7389404346218196053431046f1894e39aa371c087145a019a36ac70d251d0aee34f86a70d5e423c15d42a784760a9a160c2c100cd181e30386550d7a069c877422b8456112a369c3d322591b2620283e88d73125c40446b783fe2e3c5bc8b4d143a352c0658eed03d11ace5bb89d316962e345c58a1b01963be438881e88d5b47ac04d46a597260a32351c6c90d862f722ffc445015d0486090917e85530aa42ff82ac80f30acc03c82be8c830dac371460998ae112a2fac0011f11054e5018a0113ee281c0a989fa8917123c245815b186517ae8c3895e8acb0acc0438066826315a4412403b8ad20a340988b92805f00d4017803b1a0d097e29d81db03c6150c2b2825f06751746483821113cd158e0a7915e8533053c0fb8077053106060c081ce8a9b20e416545378af203ec1b74503957e30fc56444c5898a2dd2280cd591ade06e4687446b80ba017c235415182a2112a27fc9fd06022b4227ed1d110c1139621884e48907120c24f44e5888a0a0c7424423802e2aea041c423010511be2f885f3088211ba244c5eb046d121602280c3242512066868d571a4e35a40e08d64886f355421b8a5106862b9a21bc3491511011e07d83e901fa03d421b8047264e07aa1cac4850729119e4fa89f1061227b220fc82f04890fd6776928e87e709ac29b85d0873b030c981400b80160e72015c00b0055072600581c887e3002c68e43c78016451a1d0c00b1e150e6e00593108203002c080439980161822152c00b216d0a4e005872a839f002c0e7424780161bca10dc00b0e4d085600587d0834f002c3e6419f861e091a07bce8b0f56086c6f2407986623bf2030c6d32601014e20f8412807b0e0c7c14033854a12247c38481096e08da005cd01007a002c1e68ce6801700f40198cd3083e002c28184ff09fa2eec5de82cd080e2efc33f8cf08067002c0198c5f00a632c42a683f304ce309a029c03d0066317c1e3927a801700f40198c5f076e002c67d83b70066317c0308bff077e014a030c3b7007a00cc7608c5e807b00cc62f8cc3007a0edc0308cfb0772014a030ccc3007a0edc0198c5f110e2ffc1dd8053a4f632c201ec03318be01e45ff80530dce1dd4030838f196203dc6138035007901860198c5f00f22ffc029806118ce158c67d8547033e006410a87870ea21e041b985010f0a0b5c1338263184e31f486b85a31446000c3e583250bea0ac20cfc03318be01e45ff8041033d01860198c5f00f22ffc0208061033f02041f18ce680a70104281850107360e640298cfb07ca020207bc03304ce317a03cc5030a0201641cd87830f2201e407b8c2680f3140c280805907361b9c3ba87830f2200a41fa8cd3007a1014658403d8a9a0e12019c033007a32c403c8cc307763cd40d34079807a32c4378819f184e140c149807919a50a4e019803d19620efc67d856919ce0edc20f8407075a33c423f829308ce33720cfc19f0e661dfc07bd2af01ed069e281850100b20eec1cd419f94ea00ca01ec03d081e309a03cc19f07e900ce5ff8033110e33ea01ec40d080a33c40e08cd2806700f461380330a06069c678840700f2334a0d3c03d184e13fc27e867f034e139495f87b8807b00f42078cb0807b00f407bc40919a500f601e80f70a0613fc28085a107e21e3c3bf87810eea2d441db928b1e36330c02980610742158c633462782160b5418985648c4301dc0f4900902d1187617d92e71121180612d82688b7b13bc2de45f990ea0e1a2f7cfcd1c0d17a65d08b6b16c20d045c241b584ca30c40da45d58baa0eb414b8189172517961a28aec8bb71d3414745d5808e0eba0b7c07703ee1f043e1871d1dd605bc2e5c1cb03d116f6746849e8b6f28fc9668a8e8b570a0c55645a58ede16563e287f88b2708ec68545818c0207aa2b9ca95147d) (ReplayFast.packedGroup 6 0x4060528a0d165a0254570814d00162b2c17e8cab167e04a452f8615138e07dc0978bc7260a05b204ac095014a002c56580e9869e0d1452f8e3115e902560528b2d00162b2c506812f0c2a271c0fb8b3f0346137436087c10f461fdc8fd834b089a2c1c1a78a5f259605b451a912b23863ac43028b35028e3abc78c400b829e297c052861500162c1c1a08af5012a1d3c1474095814a002c5838b2d226a02541818b3e812b02940058b0706822bd40a78e3114bd002e0a78a5f014a18544e38a0d03ee4a5c0b6810115ea0d5c0a2800b15c20534182860d22561fec140879f039d002e0a280a50cb20d5c5068b2d029e297c94b816d0d7a18544e381f706f20c44964869f05022cfc55a81a309ba268c06587c10f7a1f0c00587f70ec6091c7758699028e44ac179816302ca0a4423a80e9012a0caa0a2c14f14be060c22a8b3a82032834596814f14be4a5c0b680a50d7a0d941598615138e07dc47288e1064a0a0416e8351156a2b843b2835b01962f1c0a683050c1a353c0808145024a04b48958b3f00e64b643fd86ed03022cea0a7c0a50c2a271c50681f7165a0d341a38b0715ea04a414082dd167e2ad457081a301961f0c3e4839b1dd6066c16640a5814a2c1c5a3925d14be053c1a48aca829f02945838b4724ba297c5968615029e2cfc19f81c515ea0be42c99134829f02945a3925d202a488a052ca0d165a2d1c92e8a5f025618544e381f702522cfc26f841703a2148c288816d1d72144c05287c10e3a055c570915915ea0d5c0bb8281156a032c40a814f166a189497592ff1e46002c89785bf133232e2288d25d14be2cb40948b3f09be18544e38a0d03ee0c5c1218b170a223bb43bb4523968e49740438a0d165a297c0958066882f2d1c92e8a5f165a04a459f84df0dae28340958f4505f202940b683150f322b82052c2f9168e497452f8b2d02522cfc26f8a0d025618544e381f711ca238436385131d6240fc0d4814d029201d43b08ae1014a0c443be87e3010e148c4cd85e717d2373a166c615138e0a049b58ab4825304a49a68acb06520d3c5a341298c2a271c1408ab501960d6c3a682f902da04a456592c915c228340a68b2d2382105c5a382cd167504a61598a0d159604a40cc85648c2b18541438b068c2b185481383651a221ca42868b3f087e127c2188b210ff21ef47a5836505062ad43ca8fb7204e08d489f91348e530d9439482f9226a186c9ba8b4706ca39ac183913506822b2c0a98af48f3f032c55a479588860be48138b3e8c2b110c59f46038c2a180a3c8c00d002e08ec419478f8b861b2c83c478d88fe4ac486543db8e5623ea042c6dd1a4901b6143808507b60a1c3c780850f1a0f941db826304ce27746d88e3d1d1600d4036478f850e2f823c6cfd91da50aae69982aa875f0acc5e943ad875a0ebc29a92b08f0f149c1474785822e421a0a2c3050289055e18281568f0718648d3411d823a1c823c0c30b02d91dce35a8a0a8c47188c4ff475586d601f239cc7f320c209b239ac5cd0396212a0fac1f50d823efc3e0871d200a053c03b81a102d11bd63aa87351eb91ba63f683211cd5035e06b8e608d47098c16a469d8562042a339d0991f4a144a337c7390f7909f613e8bb48bcf0f5c6f345398ce623da002c1db000913de34e84f6830b076c0c242c185823c5211ec539047912b636686a2884700342114135803a04d204bc5e7012d0f4e29684ac8067304c0b8868b0066128424983d30d0a156443446638422265225cc8710971135e1b986e8897b4bbc33141c989ae0722021c043097916960ca8e728a1307fc5ea44f78d5214220c2c1870309138e17c8d44854f000415344d989b243ea1b3c2110cdd0cce1598e7a85d328444e58b2505322cda0b6c06116820ba41448b45050e0a044e48ab708762c640658a0f06662d2417480611682175c35f816d1d7d0cce030832916810ba60308b4105d213dc5308b09067e405457b42e980c22d043b98e312661018603082e916922984602806105d22d24530878106662adc030850d05d2138c47688e9050e272439e828916890cce174806105021dca174c06114c214341b386f516120ba48558253066630fc1a48acd248a1fb2174c6f505d2169414746f58b4a27241b3866b05d22d1447688e905022adc3868fbd099e1d4a2d2c28716120ba40308a6103ea14341b387830b4a1bd23c1c28705f222443f6859398263dda1b3c06114c22bdc1b3806114c207d459784df15ee0ba45a2859313923ef43e187eb1dd61ef47a587c90a1a05dc75c8a0f05022adc0658c770cc242e442581e90736151c056459395ee0184530828706cf0cfc58442e980c229841448b09067e18c457b41c58d9e3e8c3e487710a1a0d9a084c15d0b25018647688e924ba2d240308b45038a0a1c14089c9156e07fc1ad80cb0b8a115459e84d3215a33544258c8726ca1ef438680290a8e3d2c3d88af71eba19840c19181011a1c0c02b824702121bb20e2d25d16922c240e2834b1599071603081c5051e2c2492e8b49165e137461f93310e9e1fb20e2cb0924ba1434475820305d20be444887ed072e235c0c487a123da0c3c4cb406185122c2492e8b490a1a2cbc26e806083531f043df871d0e4a05ac0e281a880c301845a4836516820d2c1a69331159a29843c18139187e0be43f6829b23da))) (q (q (ReplayFast.packedGroup 6 0x157c1b985470e6201641b9877f0dca115c9ce914e82631114005412f937226b457d41239fba41dc7de409794220d2c4fc40458c9a163c2c586a126e2025c02281be812f39ac04b88631e461b7417d40979cd61934091809705f5048e07b93710c9a162c9bb86a103ce186c49d92e712fe1ebc0e982c30822167a06bc12f00cd011607b9371130e05744a385eb096a14e201fcac5140a0c1c57f403b807e21c4795401985020a2406b86dd1e8a074c01d817d0ad6091400c912f25ce025c0ea81ed26121d340228579028621fc175800d05aa0afc157844b02461adc90e85bf111205141974123971638d4359403b81ae0a2404b874d2612112c61b8fc10dba3d140ea81d303a201141088579036a00ec16a82d11a56155491e822f1fca1414423812303e100ee2bc804501ae4c2404b82890e9a06d42258c370dba3d140ea82110432155491e923f0a0a04c41198429272e101c01d4219808a035c9848289057e14020dac2890e9a1a8c13182bf08cd025e06b80970dba3d140e88549008a0b040858243260a34d204bc21901ae16449848045012e06d486f824d0932118210cc0d70b1e162c36e8f4503a24c2402280970422256419d821904b6461a10cc591036b0f8408040d7850e035c21581b5056209a42fa801101ae011404b83150c8a0c5c1408591071e133c2bc8219055a247c4d9800b1586323c21d8ac88563025c022864501ae1644208838e84331b7410c8100836b025c06b859104220bc442d80450c8a0a0441d8317062a0da41c781b505610e3e07b81dc856307749b89387037e4b1c22d809882034dc40ee40d7850e0c5c18a8645008a025c06b81bf26e20a240ee40d7850e3f0418b8645008a247c3a88d6a808b0e3c0228645062a0c5c443808701ae0a1c0808d6b1b321d42080c045062e021c18a80d7018622bc1c7828104d20bc41308c310a9101161c786dd260a3d1404381d1059e045c02283e10b16163c12686a10b8e0b12022c38f260a021c1678117261217c40ee874d012e1b740a18045049a1a8443180690562305421385a509f5011608082cb0be2050c982838f010e48b402282cf022e1b747a281d310e20a047f8817d05620cbe197826882031d3424f86390be24c242259305071e021c16786dd1e8a074c0f68871024a15e42df85d31ed648a4249817d19b6040428a921d1566271458a862115bd00ee345803a871f15547a885f104c61b747a281d3260a4c243a6804b012e084478281dd03e24ddc3508505174a0a3620385b083e30f84098849f186e34b2055c2c308d1025e143838f0156103404b808b1eca013c1448263015e0b441ee8281049a4ddc752864f21be07c204bc289012d07c623481dc812f02bc20680ab0dba0a1c2a983d9081e101404b859704d206f4146868b03e21d343048f4483e330dc3228317197e112c21481e314664a0c3db832f1dfa07c456040ab881a144c18b82ab0155144e78386dd0aa608441448bd70a0902ae18b80ab05e20a041b48e27010d14462d7837e88cf119c0804501801615e43a6846685fb021c17e4467954226cc63b8ac886172474233830b0a01134e4fb8c77134113168e7812b025e29c223ac9f300162aac42b8c871302006c582441b8c5e1d645f3441783ee413a08cc001064503fe2e186c50bc501a676e8ba5023203da006c68b0aaa03fc20b855500d249747f8800d2459105e034841b0d16105c2aa852b0be203fc7f891db0eb501a66098171082e1554296852b00d211d47f880170be209843ad40ff84e203fa23ac55504e209a40cbc4110d1501a62b5925d050226647f88ea5032e0064034836920d9106e14083111d49105e33589030c62166c3458b570aaa104421f8786838b0a0c0e244098a360b32056c0ad0fe5077620b8475062e131400586dd140a0f1c20d89bf03ba0a0455641dd83ba032c9478c770f8615e4775885d081113164df841b00160a045568a5701960d6c3658a05119a232c593928f1ee605dc3868aec88eb0f1c595841b14ae26fc005847505022ab4562834315da2334465930b099e1cf223acddf1661106e4df800b082e4a5c1408aad158a106c92e8b308837232c46684551652134c39e85e4882f2cac1e3c3c7252e10ec0b189bf05022ab41068a0503ee032c0788aad00161c247a58f5d049613d406193931c4a012c134440982c603c21e3d34d065237821d6d38721f90de60ff911d0f9e245a105c4e501ea16ac57f85f10af20de451b8a411472207c06787ef0f8a1e743fc8fd7147e082c51d4379961e17c40058aff03f216ac2bc881f0b8a1fbc3f3801b243a1e747a582f906022c74067841b083a3f5c6458fb70722481c3a2879321ce110c25485731d1a2f12105c6db0c32125c245820b046d0d460fd921c86671a3c34b85e286570b1c1d9432588fe0eb2181c6430c810bf6041806685b3269c4e284e113950b361b4820e8557030c04341f5a58206f20f8c9b3158e27e45258acf119e07d456441dd83e21fd44b141c5a4ba240c345866b09e64ddc0a182810822054420681310ad21e342aa826904e205f44b282ab0666021c2718e65098906061298ce282c72c3c4df80771409053e0ee81d505b1051620484288253122c04c40e98512002a052c14d078d0256102907480172cb450680a500162b2c04a8ae1029a0bf465580e9167d) (ReplayFast.packedGroup 6 0x98c05c804f01ea0a1c10184f105060664159844301c602ac1ef89731226287c484806b0152022409940ab8172080c05d402d80f202e41018283000e02ec07d807901a210fc055925d000e277409282110172013c07a82870406110c1ef81ad01aa09644cb882900d6287c01640d5899e098c143828301aa0c6c17682ce81ab051c1598007088603ec22280e3001630a46a3867b0a1e07ec3e084310e3a417c3968169143e38ac40040d1887e01e4055925d000e03ec4ee8263024a084405c80f5050e080c14181990886111407192eb01760f7c258814704b230a46a3867b216a3eb4489913d121102ee5ac8f08815703ec10880070172013c07a820309e20a0c009887501a23c2203cc43f024a084407d80070172013c07a8287040613c4141844300fe497403c84a70026127c26c887501a220f405582c9125a16e435d80d5000e110c222800b131e306c6a380bb20ee447206ac187042223e44b3910d024102ee1c883ab08fe104c555873f07d6106456b40ab850e11143ad407f800209a203cc43f050e0a0c222875b01f60a1c00380010c9a39ac794924880df11140058aab09f9013e1178974808710fc143802108862a0c141804324c2127a021c4430862111400580bd004629b494e867b1b9100b67d689728043008449e802d10da05c4003844501fa0a0c4838211000244ec31e832706be1d6c333866b0412121c04c40218da2191407e80f507c2110c010849e805b00b40b8821d088a15ac00684da805b00b424c893d120e03f407c817100020c9c333866b05060264134402d81fa24f43688443093e0a0c22f402182e2304c11b866b0cd24974010913f25723a32010c965079608bc29082d0802704e4221849f0a8605740ed812501fa03e400981bb24ba133c2038b6d04b20be40a382870886111465b898f00fe351a009c4430272127c25380fd01ea08fc07c80fb00261394165863f0042057437c8965080e25ac5b6402182721114164923d04c649743c488a70d49004e221849f027203e400986f9080e098c5b640138886129c24f815d03b6240400980fd0636067c1388535211e34ca009c443094e2404016892d1846059c24f815d090e04e40a3812501fa03e4143800701f611142bb898f0df20b3c267825f0ab200841518d4722ea354c7d64007888610fc218840f081a004c003804d2582129c2ab849f01ea03f43a380bb24ba1be422785310a5a14ac22281eb0316061c090867711f216342a78d3305064764193402d89ca4842003ce9f05060a1c01682b30026103c07a80fd0086001c18c86431dfa09a40f0807880870afc01640378ae2057464e81ea805b00b4207840d050603f407a81bd050e087c07d8037002601bc2028431087e110c22280e30d1604445438a830d46042c8b0872304b20be478e9259023612fc1a984830a8611dc42b84751b42010c5ae85c903723a62016c40f04d1004e218843f009e0a1c00984e5194a17fc74382510c7600b4245907106322fd4085402d887e013c1438443002607d44f985ed2502004465284e50af20be42068445071211a42d5800b0b8a006c90e8baa802710fc027828701560c64009804d000e18a493d820b057a00b4171810c815f3c644b8815d0b0102ae009804d081e10fc93d804f081a06f408580070626191c3418011001e10141348283023e310c26591970432118c2344007887e0a1c0034013815610fc2188405081a013c78082330c8e004c159927b00de103c07180ae802714b429482870632186c126818f08d2444c009844f01aa0912126cf1912e2325c8c540ab809e10fc93d828705f2103c2028443088a038c05583228467013c14382f90886330210cc28700450436027828706320b5c03791f9081a103c20280fb01c6120401482191c26385c6fb856120fe1d14382810c8433497c46f87331d661c4c716402d80de47e421f804f050e10342078405086203ec0718d0d1b0e36b40168749049a16346c4856106320b5c83f8ef11e41082e027828705f2110c65140af9d6e386c0dc8db081570acc517404f9cd61034055828704b601349c982830862111402780af0179013e0558287081a03ec3458443087e3eb4141806f081e10142188445009e01349c98481049a0ef423a40ab881a1014218843f088a0a5410c93090466154c773856703b6074c0f193770996096c02680ab0415096e119843f250109366cf8e971d46070470442338c9a0866143843f088a166c21f840f080a11140718d11249222440f682b31d3e2082037c06f0466103c202843f0886038c93d84a71c323b3c75a8daf0a96237a037c21905f201bc119864c80df093410c82f90466110c21f849f12020e342ab852d081a101421880f501fa01bc11f874702823fbc05d84631dca34ca126c43f258201be206840f037a0a1c2188443088a27cc67b840d081e01ba119c43f0af2086417c8443088a002c1438ee70bbe08cc3f7913f0f8a2604365911d0ff227fa119c4450016177c3f787c50fd21e2c218843f0702110c1da87f9162a2c7c5998393078108661438445001610c4221823304320ed43f891f10b861dbc2ca8b1e8467282c94e89fe843307e41da41f58aa610fc206840f03e907c66cc8b6883db15fc0b64007800e0c8a0f3c6430632421c65441d580ee0de20dac13d1e0a39a425041458b42)) (q (ReplayFast.packedGroup 6 0x4940b080bc814b0d64052401d84c20074781869c81eb142c81191eb064d03566d582d481a7240419d40d18b66181a067c65d089500f6003803c818b187c4f54005800a026c0f540bd814603940db8173039d02e61ad8292815f028c37a40ab915e077a049c4ab23a60efc73c405b894239aa007c01d001e095446140458292052c3774043800e0a3a01bc037008a3e44144807d244a175c92b89dd008615842c187d51de2306416b8318808b31ac9b84043851218a41914037851231b403e922505f222ac0eb8445099e140c2238750803f3f6491240138be23c72003c045088610fc2538013087e007c2218037130a011402d80ab01ea004c043800701f21e2402182691c42104c1ef8487050e00dc18c80fd087e10c404980fb1cc502ae143801300b603d407e843f0862024c00f84430156235c1e89027131102ae143801300b603d407e843f0862024c0554037808a016c009828701ea03f421f843101f2007c0038443088a057401b81eb060602bc05c80c5032a0644637918e8173007c02284450886004c07e80f500b610c421f803706060a0c07c88d70386425c1b08721132102be0f588af047e021c1ef818b03cd024e17c803705f5016e21f819d0089011e4ef89a2808b0a0c1438013008a016c05783230632191c30d8093017a076c0ae82e5067202e43e980470a663ba205ec0fd01ea0bdc05e8c6510ea17da049c0b901fa03d414180af000a0a1c00992b901f6001c02d8a1f07d2011407c801f0fa60dec43a83df1e11011e1438013015e0c6402d809301fa001c22180fb008e0cb450f8972817b0a0c07e80f501f2004c0f582f711b61f4c7a7853b041102e600980f500860112057c013050e016c05e409385f21934448405b85060a1c0098445087e166c02d80af05f20bec271861b012502be02d801305060a1c0578867063239aa057c05b088a10fc2cd80fb000e004c0228f8d05060a1c2218e6b063218ec4c991f503e1016e222843f0286004c0228f8d01fa03d407c8e7d070e236c0f582e51cd603f400980451f1a03e4222843f028603d41c388db1cfa07ac0ae8371000e0a1c07d91f51105011605c828301fa03d41438013000e111402d80af1cd602f444882fb008a4bac0a18362815f02e407e80f501f2007c1438013063210fc21880af058611842cf40bd8c9a02ee4488e6a80b703f407c801f050e004c2f48fb500b502e600f82870026001c9b880b911ae17a205cc287000e4dc4009801f00b500860108c3f145902ae221802d204e1b8a037ceaf091d007e037828700260bec609806f05f2004c221801f0da224140b3864b1076127c2188842803f01bc009801e81534dc4322925680df4974009868b099e01bc1438c3f0dc501e6482843680df004c2218061a4ba00b2021c04b089d00b60438067004313142db401f850e2242009c01f01f2004c07e80f5050600041348c130d1605c4222843f0042166c61b84c11e3a0c4c33584f7086204a2010c43f003e03e40098287005a304c00082f90086008465340438566110c22280e3094e28ba016c013080e1a2a00fc43f003e004c918800701f611142cd802d1cd61fb49248a1f086215c2016c443094e007e00980211829004e01681310d96004c003844301f6007c14389f300c2294403780430506292421f843114a6295450f8e9b204e4ae452c82f9227e02f2037c01300c200b40988579050627ac37e8a4880c301842bc806e80c30a1c0098a83003e004c021828700c22c2c016902705f2054c49b406f850e0184009844313e604c401682830d122ae2030c34d087e00b414389ff15f63c5c3de87970f821e8c3e484e10026110c4f9843115fa01845698359029a0a0c5539337249a033c1f5938507362c0c0bb8ae71ff22bfc226812b0775018600f828708622bec0168f170f7a1e5c0308b7105064cda030d26124c5007e01681310026110c030806f00f20a1c4ff8a5122461f043d480a901560be421f8afb086215c400f8622815710fc03089ff02aa2bea054c9ff09c21fb4569875f04721e6203cc287161501be22183651c3a00b40308013069a21444f5402d850e110c58284431686004c2218a6a802702e400981bd099e235c143828308861114218925d1852351c33d911d0f7a3d2c01682f900fe30fc1258aa719162bf2016c0fb050e10fc92e80b90026235c60d8445088630a433d8d47223a1ef43cb8f4b04060a0c218800b155607ec0de84cf190e43ec0c58007009e20fc5e7802d00de034c11a8079072e01ac17f85bd0c36117203ccaa71f6e2bf2037c3910ae24cdc035c937068213fa016c007088648ec61f853707224cda009c125042203ec00380b9009e03d414382030506110c222843f005a15e42cd801300d62d6443a84cf00f20964414898f086201ba03cc07f26ee423a035c43f005a497405c828300d63b842678579050e10c4221806f185101ae2228c3701f6001c05c804f050e080c14184d90412061491e875a802710fc222802d186e050c92e859b09ca084407a80b90406004c16584d910ea28c2016c43f042203d405c82030506110c03c802d00d6129c0098c230c86136443a86ac80d700b417c800701f601e44ee8263087e084405c80f5050e080c14181990566110c071806b0176133c25880892476244c054890880d70be400380fb13ba) (ReplayFast.packedGroup 6 0x3a32049c17501d21104049842f0ae202cc2538294816705d436f80e92492110454c8fc1094a287c2068a9f1442477a049cfc1017603a404980b3051249240748441081a061a059c09302ea35340ba86251d1a030460340939f8205d4220809314b602cc89f84391d1902ce07482892492110405980bb82ea3532059c49d23bd024e21781750ae2038c0e48093080a1c8c1448a82812702ec15985d70d22024c059867f044d0726220842f01c605d42b880e924f6491a0e2c22f046207945d7417581d205d41448320834303a42534175888202ec18880e305f203a46b08001032e10bc15985d702ea19e42538d27044e35a20cbc16d025e409c3b98166830f127450f40bb851203a42208323094e02ea074c0e9000e1104217846f05f225cc0bacb5b02ea409c3618b1f1416347c0b34175960a27fc1ed819c82e30ba458d40f1819203c2079c9530481030625b83d08153010c13884e8813742ac021407b8032010a03ccd3b1f820f8c735406586223c8c14e92ff02ba1894102813900ca07ac0c3818b1d1232e410c40518d7a182c2b181c906fa1a043d285d90c590116014807318e900de2e280cb06b607fc8a98c5b175231dc1e587bd0f9201cc03a8f4b1eba1fcc2d1808d0042007e5bd801f10c900861cd8247183201143a2401f819605dc0ba8738803b00a403d87030df5006e3689132801b1a6400d4007800e17441218907003207140214007800e0004741800d107615646098ca70d161b4415983cd0cc618a421e8411013609a2006c68b1206199c332800700020acc00e864706ba039c006801f04ca13cc2038e1b1b623b4c0798eb6803f338c1fa401d800e497448186670cca24140008313003e065c142801d04d1007e003868b09e6127c36880011d0619140ec925d0726240c332890501ce007c2e783f4803f149c13b80c10a42189a003c0071076304c65383d724ba001c609883b194e240c10f8de3006e0a240ee8021010e007a010c021006e0a2400381dd1206087c6f1883b12020edc368805104ce07642ad80790d36021a03cc6290152141c67040518042001c01b828903ba240c10f8de324ba021c5258d390342019a010c007107600dc45184c301fa075a003d25d12061a2c60981710cd6199433383291f8200849bb864706ba0b3400c831900860034007840d0406104400380df070e021c028835e8043008403c801907ee010a03cc0371146130c92e868b0042021c368884502e210340ee81d71f820ed491284351aa62b0201bd25d00f100860b885d105120c6407182f906f21a2c92e80871f821b444228329099e240c335840d0042246c53d81ef086a00dc54043f78c8a07121fac4f304050e560b28814813316a404c43498e1a3efa19ec33d06920c1c4f741ef8d164a542e840bf8d8e19ca027c0bf009d042606e8108835307bc0d44237872a08da1c1c53b07050fa617c861c87bb267c2cc41c98d7a07221edc0770ecd0f462f984888383103c93d840d080a36b470b8ecf1d96070475943cb87ea420a1e3c3bb14150f067918a12877f20340e390508473448c3e0875d0d8e0c140a69157047242d210dc4ef2725046e1ad80cb0435001e003811a821b001c086409b800e026a002c0070009033e00380ce8157001c055412f800e04ba108c2110991040600381008777001c26943b5800e1d420a7c007029d0eae00383c683bb001c0ee4393800e1022166c00705990b6600382d8823b001c08e438f800e270a13ec21104f90e36108846a8713001c4ae42e9800e0ba21c1c2110e3d0dee00385da82a3001c0a8422b800e08aa1bcc2110a990dce1088b9682c7001c0b143718422265a114c21104510276003809c8073001c01c4363800e307a073c00701cd0d86108879a86bf08446fe4091842202421aec2110b110d4e0038dd48677084447c432f800e12e2196c21110610bfe0038e7685e3001c23242ed800e3952175c0070a790b9e003880a85c7084423642d7800e2432165c0071271036e10880da8563001c3ee42a3800e346a149c00707050a3e0038918850f08441fd42838422238a130c21117d9097e108895884b7001c4b042518422242a126c21110b509061089202802b084400a4233842220f210fc2111519087610888348433084431b420f800e45a2105c21110510826108854281c3001c0704203800e112a0fac007041d07c6003882a83cf001c41341e1800e273a0efc00713ad00961088024839f001c4e041c3800e26c20dcc007136506de00389b4833f001c4d3419d800e26e20c8c007136d063e00389cc830b001c4de4173800e26aa0b4c007137d059e00389c482ab001c4d04153800e26a20a5c00713950036006887e826744bc746413193d638c46a3412987b62a7a090c35d085a100a08fc08f21ca06642d087750ef21dfc3f083f7211a12a4646411b84c6375a086c00504d1026e138800505ce0a3c56683690dba0c5418d856f0135001613882e7051e0c441b4836b048215bc00240e98bae03a207ed25d010d03ee184816c81c7038c1448afa81f3001c4dd40e381c6110458a40e3a04e038c1b282f9249217c469b40e386ca038c924902681c72c6c28683650c36038c17c88830be230f424f834122e62ba2071c6cf163630fc26e85d7085e03e45dc80e30ca230fc26e816281f3002c22289da817b)))) (q (q (q (ReplayFast.packedGroup 6 0x324083413f800e05b2083c9ff001606745828aff0d9644743de87b10f2e2c0c26881f7117210ac57e81232696320c6478ccf07de151c03a8c17028a1f52064c0c91c622942064cb0315fe10ec4ff83291616195c0b6812f1f8204fc58084971ad500c600581b9025e0e44005819d15f627fc36590a70f821e2c1e18381200a028c36c80c7019207fc1e281d502da001c58588b9117a14340298031160613bc528812b15fd00c60188509020e3f5444741b995f60674365850d037205b40038b0b13fe114c36c87bd038e032c3d88aa70d1a08641f5828b160506e60978afb033a1434314814f263231dc553821902a22c0c0dc8aff09a23f6476541b99ada134457f418f88562bf20c5cf0d251d061e293804282eb096482e836082e7021c4cf80d50ab1054e1eb8412829f15fc005413d94022c3420b80f880a7014c071410b8582042a09ac5532582046a094c2cf1af2006a085c10b003504863c0801a81171b748b7808a82370afc16a801a820b182c3ff40d38312034a06ec0dd06e6279207bc3091035030678c8f13180d006e00d80f7157e01f40608d91076a061c98c8d7481ef03041b2801b0652046c07b8e310b3903de00d80f7159a046c35c842d020a2b040dc834102420a647188b628243006c7188b5e8237006c1b28329022101ce06685c30d9a07f41aa876f0ed21db4387879d0fd63c9c20e909f00e6157c2da85b320ce161c32a87d5034e1b9c307839e820b006c1948ace81ef2b040dc86b500360ca404b40c18876006a057d28f0f821fdc77a401b958a2b2405780f7157e006c4488c3e815f030407b8abf003602bc56480070236063c0ef8c3f068204140f0411b815e2a8400d8ac9001603dc55f82011eb61f243b8853f0182001c55e810585f2483c12982fb0d4e04d43c8837304d20f744808bcf04be0bd42aa81748183030452540f7850202bc550405f8186081483a93931c4a012c02682811e1209a200dc0c11592133c26e84d100360484082401b9592134426e80af0182002c55f80f702a629945398a6f103619a400d90ab00bd03de564800b24ba077c5bf80c300520fac1fc878f16f902be0608ac901ee133c26880af023604863a9866924ba29ba08dc0af159203dc26e80c1020b29cc22a8b7e81ef002c5648d410f7a3d2c0dc8f5d042e229401b89f8819f15ec2e08c888183066417e402989de062c0de84c71082104a00fc7f300ae0234014801e8117228c162407d8e9a0ca418b8315048201f465f90fd1fb2125c31e8645085a03045e480cf0a5e21640458efd01ee0ed4207856d064a0412045c32901163a44082cd53145503de77e83b51a0a292a067c52f010d03062168cbf041a1b8406080f7018622bc09080cf009a389207bc20d1cbe092420782c31155030665f8fd9041a1b84194808701820ed42b683a504f60472060c08702e2035c80989ea80fb0ca427384f5075a1b8403e80c1085a046c30c801918c1030619484e709ea0eb424b90e280fb0ca427384f5075a3f0428c8d6b1f820c5c00c8bb300f9024613c854080fb0ed4529834f163501c6025813c80db006498c403980723f02031c2f90781017e1858c69067a0cfc50a405d84a6010a020c5c5104500ee051819b04d2092c05c403987c6010402e814f0072303c01d81dd0d42027201dc0410e5e018c1f1805d181e098c01d805f05a21c5c1418231029e00e4133807100da01f4094843b00b501f63a68a0500b605b456c82391cb101b6005809104c220cc29985a70a221a7c609809d043e2ab46508f45080e074462a8211151e05cc52d885e80bf11c43978c0f0076010402e803904c63f84296805f055a20cc15d82fc80bf0b04562405d8072098c01d82670e6e010408280010a5a01f43978f2b0eaa0da402f805d00da0f8c48f8ac480db0e1c2fc8331189e2d5c9c38420807300ec39b804107c603dc9b8806d020a14b42388c49007101b6131803b07c61cdc9b88337008201b4607872f19b60302036c73700e201e49b888c7021631cc0368a128077267c133873700820f8c607806308e200f401d8c391e563b8476f800104621dec0ec874d260a32841f382050d3e124402d82c3174a33d20ecc1d703b22e6c374428581ba010a135c25706fd046e14b92cf0c8d02be135804280ab02bc80d40218d964c7c3e187eb1dd61ef47a587c902f213540ff835b0b8a032c08d86611eba4dac42f90b918f2015404680a70a8e008400e416f8d9605ba054c78f0b860fac9a381a68127024c054409b8126026a086c093021900160498004819f024c067410181260402120c093075508ae049830283bb024c0ee400b8126002a08ec0930239089e049838e8447024c256421f81260dea0a8c09302a10866049822a8407024c111409d812602720f7c09306c5039e04980e683cb024c25e41d9812637320ebc09306a507260498eb8834b024c0d241a18126263a0c3c09318fd050e049814282eb024c2b340e9812648fa071c0930405010e049804280f7024c03d40c184160bba05dcd11012710f404940b382da0b9c0e740938be202cc04980e905121fb2059c17501d21104378409388820684049817501d21104393842f0529024e7e0809302ea10bc2b880b301d2110414492491532497425280c5143e2a7c20684df23bd02ce049842f02ea15c431283d10cd2) (ReplayFast.packedGroup 6 0x4a413481ad03620f7c13984f5094e4da407a8ff50bfa0ce201cd0370071003602590370156003401cc141022614649b4400d81563d947c68039001a033409d8c650226354c1f48ba711462d92066cf651f1a099c01c801b056a17dc6a9902d110503163458d3106de2c6a006cf6504ce012c055800d018a10b481b841307fa0cec24f40c581c6147c379400d8d1602ac825852d009640dc0068b1b1a6204641b4831f050203144c884a2818b099c6e38c648157012c04380c50086081421580aa818b012c0a0811304c60f744cf808700360a0421d83e90062409c92e8b98818317bc15b8e62806b37e46fa80351b0102361db8e6f1b2638dc7388547011a357c1eb8e5a817734ec5348a9280a70f340294017892e005a01ac77d0e0e00d408f401781761b6c24d80c1018a0ca400b8871040e08a406640c589361b6c88990c90c2e1922060c49b01821b6c194851f018a03364a1842d0ba9031643880ba8183099406187ad01ce021a05dc42d1bb500ae034800d0176002c0f6816d005600c40608155051e07e490540c180d2003405d800b03da05b4015803106521ad450880c1004a0d3406240c199020302015c00b0d8a0ca4140874d25920be4066814b036e070c30685c5005619f42ee40cd80161b1403b8a1113ee27ec1ad92730b8a18343f483a10fee1a5205dc16d076e3f0498c80ba818310b4501400d876e3f0498c800d02da02ee0a78d74801b02ec00d80690652002c0f6816d018200c4066815503fa0032066c0770696052a060c16d001602ec14080c100ee3aa40e140c182da002c75489f6817701a417c874d112101a61db931902da053c7e08ead00d201540b6814f00160a0417883c700ee059c75081c280d30edc02a816d029e02d454c8197076e01a205ac03110a249a417c88910fda03141a6833f1c3a164c4fe400d801a106a039c2811571015602a816d029e0edc140806900160f1c03b81670dfa070a034d3191f823ab202ac16d076e4c640a780251f82065c756403d80e63202012c055004a00c407d801b05f204dc09c87ed007a129c251820709d6189489f815d1d1a108c2ba823301b500f605d8025249207b498c81c1004a4c640188fc124920a3c3f6925d0446049417c8a1f0ae2010c066842d153207546a34025806203ec00d87ed00aa04dc09c8025035602d40d7837304160a140f54025818200c407d801b00aa04e454f87ed004a0be401e8ee11dbe461402180f10a4e09ac110838b00d103c601c899f0462098c1c682f32032079411d82870d9100f6060803101f6006c02a87ed004a0be401e8043027204dc06c83df02b2082c12a82690142267c118823d0892102c40b40c1806203ec00d80550fda009425080c30a3204e402182070b760f8c11d83cd12cd015606181bd09ea00c407d801b0fda010c3a7925d072e2a62012c2f901761fb41478f23004a12541f18a99251e1f0c02a80f10181015677587ed05f23c8c14e913f051e02ec0188055030e0dcc0848e5681e347744cf821a804b3c8c14e913f1e3241c497583a706e6149c4cf822f054e06f401284b514f1033e1ac86130429032609580c8819b094c0c083370919031e9908042814f170c77c40458b1e09341f98ffe806300c4582843b008900c601880a71616137457f40a7895e00c6078800b033a011401883eb0246063a018cb0b014e2c0c01889ff018e002c0ce8fbd0f821e8c286862915fe0144329847316022b4c22680c0814f029c5288045019a030c277917902a63b84209827d0cda03ca066c0a704362942063c9ff014e2944005819d1f7a1f043d480450062033406380ce81e3029c92e8a50819b029c528800b033a07fc01886c515fa03342e1909b0722033e01881250a1a18a400580c3073a4e4c5e78b0b09de2bfc58180510ca62c0456986251d1a124465c811901261c6a053c199014e2a0c0678b0309da1a2a067c0a715ce002c0ce8fbd0f7a1ec47f99181068e1f0c3f5804500621b1445c88bd019e10ac57f8afd0206114484f83ed101d031e1c883a308f9029e005819d0062031c0678c4f16063ef43e187eb117222f405386970cae196c32f8333101e4d92053c00b033a00c406380cf189e2c0c45e88b90e7a3ef43e187eb1dd61f043ae81ff008a0edc36284b314ee11342158afd019a170c84d80ff21523c9c1f783ed072201642be80a708b20ddc37b8b0122ca445460382df15a5031e125819d0016094c0c58aa6808b00c4314819d001606940228b0b06524a245824045818e01140188629034a4c640978fc11ace146433f8d6c818f00c431481a5263204bc7e08d72808b2c1400580310c520694944819c806306744ff81f702da002c083803108761ae42168afb025e2bf45b8906a80632bfc58281070332002c09f8b0b0d7e06744ff81f7117222f40d187c31dd600c457d812f03aa1b6480280f1025a049c0638c7480632c144ff813f1616068c3e18eeb033a07dc0188f27031d00c6005819d117a22e44ff803115ce041c0cc813f1616068c022834500361f243de8145019a063a0a2c00b027e2c2c35f803115ce0d5c0ce89ff03ee05b41cd82471ee62b4c0b28b01062612647354045838e05ec0bf83cb008a316a083c031027e2a0a064c1f70b964b5a018c09b033a002c0648b050d96041c0978c8300622bf2083c13f1616)) (q (ReplayFast.packedGroup 6 0xa7c47d8c3e8047001c20381bd004500569698ccd198e056c12e401387c2042c00883cf109211844c38101007e39aa008c3d9002a49ec0098ca5004e006c15e8027263249ec2a9807b02860124780801108f20aba013c06d2632154c93d840f0626050c134804304a61a4c7804015a4f604d2009d27b194a004c08d400f801e010a001c4110005002600680071e4644fc16480d50065000e00a843b0006003401380090096098c11883cd1e0a126478181b506c21a9c357828c8013005401384990006002421d83b7001a09a401a802f009a0f241c58c3b1e0a05d201ac015001210ec0018125099e009c24c816d006a0a044388f03001a1c54299853b048a44fc6994035808600c4293913f03423e8461f402f84d2092c9a48253008614545b9816d0016396412d830503162a8a013c015001210ec0018063001a128412184fb004e04a408b8173005e026c30086dd04a100be0458a82804f005421d800d048613ec031804b133e08c461d8f0512024b1c26683ff04a21b7454140098a32000c004836b001a3c0c000802716ae1a143338714804f00340018009062e128423b836b062221c47818393058e00040318015076e0acc27d8e2f07a60a04086826921f2408c8f3842b05ae08dc1978747004e277404c922f070a1dd401a86e71e1e3842004c871072600341638001002a010c0c3826908761c6c1398275000e1264189832709f612ec1694003899e003409284f5000600c400482f900020b1c0c38c3f0e360c4c0d04009801a04dc09c8003008603641ef8147006213d427c8125001209a412982550182082c0354009801a04dc09c8003008603641ef8147002a13d401884ef035a06c40318125001200940604009801a08c44cf8263026e04e402180d9093248444808c59013a180c18782e306e208f41968401175d000e27a84f9002a0024215802f002a018c0cc800d252e12844cf8f2303623d1435d828104c6002c555808d001a4a5c0b6800b099e0acc0928cf50b0a3964206863309fa33ac00189dd0f821ef42bd862b0b661e8c15291ab08e500be00684f5252e128400484ef25e600bc94b913f180e15d4032402f801a04e42069297036206b427a84a100123d1434f8015085613bc979847703320a04134831b193e0f34037802f01120822017c063002a0edc040800d05662774017807701310026006929706220a0427a84f90456003400082f9094211dc277819900c600541db8081099e0acc092810d04d210ac64f80590a7616a42d68237081a27740178375010e002c0b68aab013248bc1c280770eea00d400486e71e1e31447068e0f0af6034204cce07045a1ccc3738e28810f2b9450887991685016627784f509f208ac0d88063002a0034000810d085604741348c9f081a0034163800108ee13d409c8199076e020415989dd005e15641e6836106ea022403b805901621c0438286e70e7608b47008e0521a2348a02cc02f1b1a36546cb8d831a120164087822480ef48bc1c28d5f0eea00d44098d8480c70f8400a402981d2098c17a827e802b00540218519001a00a410e83df093e121c0a84029802a1464014802b000e13ec04d8a82802b1464014802b002a127c03680848053005428c8029093e01b404284a680a7002c10192888053010c00a8519099e003424f8029227e3c8c13882c9090a09a2014c0311f5a48e200ac519094e00340738007093e000407180df0ba60c9c20681512276121c1d4801507be13ea00bc16d01f228040e68ad4801b005c28c800d079a005c043800d093e121c1ef842501c5005e014800d002e0aac0294017801a0f340068017010e128c23f848722263dac28e802907aa030c2098e31085a017c23d83b31cfe018c18e80bb0e7e058a014c00d07924b04294802922260ec2014c40d001a30b41e48785009a103c1ea801b080a07bc2128551010e081492e80291af20ae46cd82f90e320bac03b89830a4a409c37f4039805603e2006c087013e026414083230c7a03f401c843b04560c6401880c305f2003409282690a4e09d4129832b05ee051c06040998156027c0618043040a22bc006803904d2031424c92cb222602640c482d30856038204cd02301321c42062c09f063e02ac0618043115e0dac0068269222612840ae8c07018a45c41c1841f1f0e19d481140c5808611548ee40ab887600e204fc0390876003407e80390156027c043804319421aec982800b02da0314090896d02aa14544fb8a0b078e27f40ff91530c5619ba062c3b716e502ae00d800d007203f4043809f050200c41f081250ab235e408b80ab04d2149c12b8253188e08840a380c1060e1672060c00b204e03ac50540ab84ca0dcc15482bb0f21027e1eb8039810e00e42078841210e0454089936909ea081c0dd40399f82003400d80390156004c0618d5304d21a2c58d834b082600c42d7809f0bf502ae01c8fc1001a006c062931902864c1402180ab01823d3c12984e88157497458d80ab1a6103167e080391aa60314055cba7260a220a01ccfc1001a006c0d9803904d2354c0a1801300da01741d74039801a00e4055888316e502ae3a69305094d00e601c81ad036206cc006826924ba02ac1ef8273008614649b48b91037d02ae88981e305ca0c7c1698497130900e692e8039002202ac28c849f02ba2612055c00d0366) (ReplayFast.packedGroup 6 0x1ba4592881d22b9001e0028011000e29b4018800f060e0c34180801b02da0ac401881f900161b3442b8fbf0f7a2a0c7a58013003a2b941a68a4c803b0a6c40181db0669003e01881f9001647c43b787c5003a052c0d18168800f00c400280110016001c0b3815f1852030c007853f0ed61da43ae8f4b002622148478269031a0a4414d86a9045e075c56f823505b5003e0c4905d122a0be40108980800f00c40089027000e0c1c00d40078022003c018885102da030c813800705f2017413480d3031a010c11782270051003e0078007800a0a8c018801110a205b406181f900161b34813851705f20c1c03587bd0036186c7a58007008627943c88032800f186c1258f5d00121e44003400f80620044428816d0856002c366800503124174007814b030a0d2c00d8915049a447481387bd05f200947a580d320b60022007c03103f21b34813851705f21ef40078f4b0026034a019c0c3001609a41178933016e02841f5878f164a0d045754025802200c4183801b000a0a8c3a782ca804347b43d081c50125004e12582531eba0022003c27104aa05f41b88bce800b49740038013006200cc17c802506520044005816d0642001452e881b033d001601882f90016015c018832912ee2ccc194922112d20a6c0028fa6802700cc17c802500220ca41078013062e0c440b680350042059c59c8b2b15be05e409580a500b3032c0264021862e05b418882f90016448c11c87c1115a22a456e8ad9036e1c740959205004100d652e8239149900ce008800b006a001c0b68033033e4a3c3e4877123d200c4027c027009900ce01a8011000e05b419480331cd6016436b801306da1aac02786f103a6137c0958bb100ce06a40018f030d0e028c7ca87532402234c0a94059801600c402bc81b262e05a2019c035002205b418680310066013a010c0210099013e00588cb119a05a401b804d85020022019c025002205b418680310652004c01a8281002205b4186803100161b2c004835b00960b740238af1006602ca025c01102da0c14005825b009322b44548036806b009419480110016297400381c902da2cac0958035153237fc009828105ba2ce492a800915e617141098b33008f04cc97f40359cd6019c001868a804b00940188011000e05b4428832900c1009692e8329005a2d5c92e80250d15009e005819f10f621dc01b4025899e001c041800b0d96006c008816d02423ac417f896f039605343de8f4b050200242e2866104da00940c88343033d00962e28cd518f201d49b2857d18321c0c3a14011804a009c1408010804f009400581550092282c429884f008e001c508802713d63c5c1a389fd05021c340044027804a011c0038049252e0a04004803500bd00960248a0b02aa002c01880271402012c0b68635004a02d2025c02700620124505815510a6213c005800714220d344f5881b05f2351c04b86d50012094c907818d0d52037413f809305ea034a013c031001605540248a0b10a6213c01380071422351c04b834d13d624540c4905d049a281426e8c3f0e7a0be4004825301a5009e0b680310092282c0aa800b140a03dc40d802700360be401287ed142227ac2c9833f13f90126024807d05020044023404980620ca4508834d0261011e0158a00808b1b2c2e2936510be3ef464385b50f7a1f147a580cf015900fe42b8348803b215c7de401188760edc00481550196002c50585c500220eec9478c5b0796062c67685470f7a3d2c3308057003900d600d8a11001605545058853109e133c39e834513f900ce94787bf0e4a137c829873501ca0e52017ce6b001a019a013c35503fe1b048b184dd204e011c94487bd0c5619f42ec81a68047099c13185451141004e27687e4802307fc0fd81548013010c0048ab308760024559807d00562aa2004c043155a27dc0118a490012006c1a18aa5069e2d5c55c40098386008c52484df00161b2c09583bf0e6a03940ff8fbf0f863bac3e0871d01922aa43de850d00222a8c18882dd154a0d5c1a381771572091c7b986d7028e05945578e6b0012019a008c1c30046292426f800b0e6a1b2c09583bf01ca07fc7df87c31dd61f0438e80c915521d743d487c90f7a0d640a681570736471c0b681771562001c0088013169d008e556802324ba2ae2011c9f7034613743e087bd0e3a1ea43d8802302da194c55184551562009c0828311155e4ba4746402782da194c55181c303fe002c365801b2386035c557800d17c5008e4fb92972596006c3d98aa2802329241a68031068e2a9400c8f170f821d743d487bd155a00445588013002b0d3c00d4013a58e0a440ca80190dba0edc00586cb03860c5c16e9055054221748b68aa31eea2abc1ac86131fee0b84054867080230d3401886dd069e3f2c00d8aaf062e2172007c43b0032010c0088277001e004c0fa823f231a01c4293401180320f849bb86a10022003c0038a828023010c5c480c6801f008c009801907c21a84013800f152e006a007c01900860f849bb920f00461a84008800f000e0f94027872b0029009e02182671f1a279404e40238026006402180070b16163c13880c30a4e3e3402586d306ce0f8400a861b0d6216e42038ee0802b39ac03580308027046c1338013002200640858031008608bc1f09377079e10ec00a89871656008c2098045099e))) (q (q (ReplayFast.packedGroup 5 0x15740db82390c22419a000c00b0d7e0664008800f041e00340038005002a005c00485c5019600740108b390cae0d1c5798a3d05ba2b7c0a68399173e0fc401d816d1666000436e801910b90086010834715e50086065800b0b8a06641078c4f049602e40a68adf05ba28f200ec0cb001e0044107800b02f205dc59c8af3189e004c3ab870f033603ba00bc281000d00561db800b068e013478b87c30fd63bac3de8f4b09c21afc2e2804110be4dac0658f5d217209bc2a3856114461d2c3a086eb1832161c182860d015d003e21d800d800e003c03e802b001a001417e8b0f25923462007c00d000e001400a800f00d100560058b1501f22c6c1278a52801f0014005800f16861b2c00a400f801a001c002800b0d7e005400783171479003e006800b0d7e005452e8011001e001c36e820f002e0a047a28009068e074c0658af3100607a456f870b03ba053438e812b25ad005e006802c802b003c003801100b21b62007c00700220034002800b0296059c0cf86bf223a0d1c3e081910f520a04004806d0b8a0d44007801505ba06dc0a681dd0b9a0ef47fb8085039d003e18b8014801b001c002801100160034007814b02ce03e435f911d0f821c7402a92972596006c0db87b303b9003e003800d000a0044005800f05024a5c98292cb00120be400b801d02de2d0a00ec0cb001617140f487091e9609b4125801b068a0f6c57981890a8a030c0c94017801a00144c2400f800a05b4015805316290036003807d0056001c27a8cbf001601f40b686c50186397c092800d2592005a003c007087600c40128341000e00740078e3115d1003e01880250682001c00e8021001e004421686b91c622bbc14c8aea804b0074003800f000a10ec21686b902e10076010800f000e00c400280110016010c0888a8304a600740128a6315ca24dc0a681f3085a2c92012c00f000a0444541804304a600740108629002200c40fc800b069a21ec43b8a4d060247c401283b7085600f452a4025801e00c400881f9001600140888a830086094c00e834d149a0c048f8876f0e1e00841c480ed00f2028c03f4021800a001c0108e3105450086018800502960d340cf400f801e00e421d8006801f001c21d800f000e081c0b680110062002c8f4876d0fd61dbc3ce870f0ed61c743b486b5061a07e43668355000a230458d84f51c622ba4216813d161a170c7ee8ccf1e4e029c152808f00ea02f430584d7029205aa007c16d002200c400591e90ede1e743b587f70d6a001c0078a5312ee178452c8a4d0866457440e8a54801f00c41a6816d002200c400591e90ede1e7435a8007000a2c6c4bc84950866) (ReplayFast.packedGroup 4 0xa6009801102da001c026800b0472009602481b6803b004c0008011000e0a04004801d02da012c01382050186115483a80031142133c7358125063e3ac448a910b028e45b47c3901e803b001c14080090026002c00a86bf00020044007820f000a007494b819f10ee21ec01f401d800e0a0400480130016005435f80010022003c1078005003a067c43b887b0692133c5218a5a803b006c003800d004a126400e4025800e4c1417c80150022004c8b680239956077200ec0190dba4ada009c00b002a0004008800f001a001c0b38a5d003a4a5c36e930500324b2c01281890046025426780c308aa000c450826916722cac09282930122004c92183390eae0e44354879d199e0ee420a8b1f0f062cca012c01b068a2bca00ec0070002003c52e8015000a0044595816d003a2bcc4ab828102ce002c35f820f001217140658455167201440c18b3307322b7c1a2801b00430c44023401d82da0a04107800b0186115400188a1167204940288bc716662f8c56f4003840a030c83a800311410056002800f002900060078005000200565a1814b001623c447a8011000e00dc039400183320044007820f001a0edc0038005001600040b382d9068e0644140800906b617146438fc7001616d42d98f170f7a07c40f386bf069e19f400d81a705ba)) (q (ReplayFast.packedGroup 3 0xc16e83110042016c00e9123243a1ef431582a480071154005800902da006c090805f099e02fc1a2801d00062f8c0e788d111aa1cf200ec00b032222d445880368033004c00880070002013a006c315260a013a002c013002a0004008800f041e00341db8007000a002c00e801f0c521b740118281252e0c5c00c8009033e293c42e865910ae011452c4023803e004c00a8001000e0044026801b004e4c1417c8025029a008a012c0250015007e00e8013002a0044007820f000e0014005816d0052006c090831f05da0a0403c802f251e00240b08ba9125e1ef41ad85c50196062c12385b3115a22a47a5801f0795) (ReplayFast.packedGroup 1 0x160044003800f041e000400a86bf00260014006816d0032005c00485c508aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27255 : (runProg 6 (evenMask 217) (s27255,get4 s27255 0) p27255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h44 h58 h76 h84 h86 h88 h94 h102 h104 h106 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27255 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z768 15),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1907 102),(R (R Z6028 u58 58) u122 122),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2958 113),Z7248,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4144,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5141 u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2218,Z6402,Z2218,Z2218⟩,⟨(R Z3198 u58 58),(R (R Z7747 u58 58) u122 122),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u1 Z408 1),Z4352,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R (R Z5262 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6711 u58 58) u118 118) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3372⟩,⟨⟨(R u15 Z633 15),Z4676,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1712,(R Z5568 u106 106),Z1712,Z1712⟩,⟨Z2668,Z6901,Z2668,Z2668⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3976 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4978 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2006 104),Z6090,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3061 127),(R (R (R Z7292 u58 58) u118 118) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z244,(R (R Z4196 u20 20) u84 84),Z244,Z244⟩,⟨Z1267,(R (R Z5208 u20 20) u84 84),Z1267,Z1267⟩,⟨(R (R Z2291 u76 76) u106 106),Z6538,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3250 127),Z7784,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4454,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5289 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2503,(R (R Z6747 u58 58) u122 122),Z2503,Z2503⟩,Z3437⟩,⟨⟨(R u30 Z688 30),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1791,(R Z5692 u106 106),Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z7005,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R (R Z5039 u76 76) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z6165 u58 58) u122 122),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z3115,(R (R Z7577 u58 58) u122 122),Z3115,Z3115⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4213 u20 20) u84 84),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u30 Z1300 30),(R (R Z5225 u20 20) u84 84),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2340,(R (R Z6598 u58 58) u122 122),Z2340,Z2340⟩,⟨(R u63 Z3267 63),(R Z7834 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4508,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u30 Z1504 30),(R (R Z5308 u20 20) u84 84),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2538 113),(R Z6843 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3500⟩,⟨⟨(R u15 Z727 15),(R (R Z4778 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5819 u106 106),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z2811 63),(R (R Z7081 u58 58) u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4084 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1075,(R (R Z5071 u20 20) u84 84),Z1075,Z1075⟩,⟨(R Z2133 u106 106),(R (R Z6232 u58 58) u122 122),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3139 63),Z7657,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z349,(R (R Z4241 u20 20) u84 84),Z349,Z349⟩,⟨Z1367,(R (R Z5244 u20 20) u84 84),Z1367,Z1367⟩,⟨Z2364,(R Z6674 u44 44),Z2364,Z2364⟩,(R u127 Z3300 127)⟩,⟨⟨Z567,Z4584,Z567,Z567⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5525 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z6871,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3585⟩,⟨⟨(R u79 Z750 79),(R Z4887 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1861 104),Z5954,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7159,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3876,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u79 Z792 79),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6042,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z3023 63),(R Z7260 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z194,Z4160,Z194,Z194⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5156,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2229,Z6434,Z2229,Z2229⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7760 u44 44),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z421 1),Z4378,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1407,(R (R Z5266 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6721,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3392⟩,⟨⟨(R u79 Z647 79),Z4694,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1737 u38 38),Z5580,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2678,(R Z6927 u44 44),Z2678,Z2678⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3982 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4991 u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2029,(R (R Z6100 u58 58) u122 122),Z2029,Z2029⟩,⟨Z3071,(R (R Z7361 u58 58) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4201 u20 20) u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1282,(R (R Z5212 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2295,Z6558,Z2295,Z2295⟩,⟨(R u127 Z3254 127),Z7791,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z471,Z4464,Z471,Z471⟩,⟨(R u30 Z1455 30),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u113 Z2525 113),Z6760,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3462⟩,⟨⟨Z693,Z4754,Z693,Z693⟩,⟨Z1808,(R Z5732 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2739 113),(R (R Z7026 u58 58) u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R (R Z5058 u20 20) u84 84),Z969,Z969⟩,⟨(R u104 Z2076 104),Z6174,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z3119 u122 122),(R (R Z7622 u58 58) u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4224 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1322,(R (R Z5231 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2344,Z6614,Z2344,Z2344⟩,⟨(R u63 Z3271 63),(R (R Z7841 u58 58) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4530,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u30 Z1512 30),(R (R Z5312 u20 20) u84 84),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u49 Z2544 49),(R (R Z6847 u58 58) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3517⟩,⟨⟨(R u15 Z733 15),(R (R Z4782 u20 20) u84 84),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1846,(R Z5846 u106 106),Z1846,Z1846⟩,⟨(R u127 Z2840 127),Z7131,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4100 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z5104,(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨Z2143,(R (R Z6292 u58 58) u122 122),Z2143,Z2143⟩,⟨(R u127 Z3153 127),(R (R Z7680 u44 44) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4245 u20 20) u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1375,(R (R Z5248 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2377,(R (R (R Z6688 u44 44) u58 58) u122 122),Z2377,Z2377⟩,Z3319⟩,⟨⟨(R Z587 u44 44),Z4632,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u88 Z1649 88),Z5532,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2623 113),(R (R Z6876 u44 44) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3614⟩,⟨⟨(R u79 Z754 79),Z4900,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1868,Z5978,Z1868,Z1868⟩,⟨(R u88 Z2892 88),(R (R (R Z7166 u44 44) u58 58) u122 122),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R (R (R Z4936 u20 20) u76 76) u84 84),Z811,Z811⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6054,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z3031 63),(R (R Z7264 u58 58) u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z206 1),Z4172,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1235,(R Z5176 u106 106),Z1235,Z1235⟩,⟨Z2240,(R (R Z6445 u58 58) u122 122),Z2240,Z2240⟩,⟨(R u63 Z3233 63),(R Z7766 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z429,Z4424,Z429,Z429⟩,⟨Z1421,(R (R Z5271 u20 20) u84 84),Z1421,Z1421⟩,⟨(R (R Z2476 u40 40) u44 44),Z6728,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3399⟩,⟨⟨(R u79 Z658 79),Z4712,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,Z5605,Z1765,Z1765⟩,⟨Z2690,(R Z6977 u44 44),Z2690,Z2690⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4000,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z908 86),(R Z5009 u76 76),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6132,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z3094 u44 44) u58 58),(R (R Z7394 u58 58) u122 122),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4205 u20 20) u84 84),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1287,(R (R Z5217 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2318,(R (R Z6567 u58 58) u122 122),Z2318,Z2318⟩,⟨(R u127 Z3258 127),(R (R (R Z7796 u58 58) u118 118) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z478,Z4484,Z478,Z478⟩,⟨Z1492,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2529 113),Z6819,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3467⟩,⟨⟨Z710,(R (R Z4769 u20 20) u84 84),Z710,Z710⟩,⟨Z1814,Z5746,Z1814,Z1814⟩,⟨(R Z2750 u118 118),(R (R (R Z7030 u44 44) u58 58) u122 122),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3733⟩⟩,⟨⟨⟨Z87,(R (R (R Z4054 u20 20) u76 76) u84 84),Z87,Z87⟩,⟨(R Z1048 u22 22),(R (R Z5062 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2089,Z6197,Z2089,Z2089⟩,⟨(R Z3123 u122 122),(R (R (R Z7632 u58 58) u118 118) u122 122),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4229 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5235 u20 20) u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2349,(R (R Z6626 u58 58) u122 122),Z2349,Z2349⟩,⟨(R u127 Z3291 127),(R (R (R Z7847 u44 44) u58 58) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4548,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u30 (R Z1521 u22 22) 30),Z5510,(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R u49 Z2551 49),Z6852,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3525⟩,⟨⟨(R u79 Z742 79),(R Z4819 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1851 104),(R Z5850 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2850 127),(R (R Z7136 u58 58) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3773⟩⟩,⟨⟨⟨Z141,(R Z4112 u76 76),Z141,Z141⟩,⟨(R u88 Z1156 88),Z5111,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2158 u44 44),Z6314,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3164 127),(R (R (R Z7687 u58 58) u118 118) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4249 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1389,(R (R Z5253 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2384,(R (R Z6699 u58 58) u122 122),Z2384,Z2384⟩,Z3326⟩,⟨⟨(R Z591 u44 44),(R Z4652 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5540,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z6880 u58 58) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3619⟩,⟨⟨(R u15 Z760 15),(R Z4910 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1892 u38 38),Z5998,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7171 u58 58) u122 122),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3907 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4972 u76 76) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1998 u40 40),Z6078,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3050 127),(R (R Z7285 u44 44) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4184,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1260,Z5188,Z1260,Z1260⟩,⟨Z2276,(R Z6486 u118 118),Z2276,Z2276⟩,⟨(R u63 Z3241 63),Z7772,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4440,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5275 u20 20) u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u104 Z2491 104),Z6739,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3420⟩,⟨⟨Z671,Z4724,Z671,Z671⟩,⟨Z1786,Z5659,Z1786,Z1786⟩,⟨(R Z2697 u84 84),(R Z6996 u44 44),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4012,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R (R Z5029 u76 76) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2064 104),Z6140,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3105,(R (R Z7452 u58 58) u122 122),Z3105,Z3105⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4209 u20 20) u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u30 Z1293 30),(R (R Z5221 u20 20) u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2328,Z6586,Z2328,Z2328⟩,⟨(R u127 Z3263 127),(R (R Z7814 u58 58) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z502,Z4498,Z502,Z502⟩,⟨(R Z1496 u94 94),(R (R Z5303 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2533 113),Z6826,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3493⟩,⟨⟨(R Z720 u94 94),(R (R Z4773 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1821,(R Z5761 u106 106),Z1821,Z1821⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7035 u58 58) u122 122),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4072 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1057 86),(R (R Z5067 u20 20) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2102,(R Z6226 u118 118),Z2102,Z2102⟩,⟨(R u63 Z3128 63),Z7649,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4234 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1343,Z1343⟩,⟨Z2355,(R Z6668 u118 118),Z2355,Z2355⟩,⟨(R u127 Z3295 127),(R (R (R Z7852 u58 58) u118 118) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4568,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5519,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2593 u118 118) u122 122),Z6859,(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩,Z3561⟩,⟨⟨(R u79 Z746 79),Z4855,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1856 104),Z5870,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2860,(R (R Z7144 u58 58) u122 122),Z2860,Z2860⟩,Z3795⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4122 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1162 88),Z5128,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2211 u44 44),(R Z6342 u118 118),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3177,Z7737,Z3177,Z3177⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4320,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1394,(R (R Z5257 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u102 Z2394 102),(R (R Z6706 u58 58) u122 122),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3352⟩,⟨⟨(R u15 Z622 15),(R Z4660 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5548,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z6884,Z2647,Z2647⟩,Z3635⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1899 102),(R Z6022 u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2952 113),(R Z7186 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z786 79),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,Z6030,Z1923,Z1923⟩,⟨(R Z2961 u122 122),(R Z7252 u44 44),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4146,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5144,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2219,Z6410,Z2219,Z2219⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z7754 u44 44),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z411 1),Z4356,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1401,(R (R Z5263 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6712 u58 58) u118 118) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3375⟩,⟨⟨(R u15 Z634 15),Z4680,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1734 u38 38),(R Z5569 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2669 u20 20),Z6907,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3978,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R Z4980 u76 76),Z864,Z864⟩,⟨(R u104 Z2009 104),(R Z6094 u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3062 127),(R (R Z7331 u58 58) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z247,(R (R Z4198 u20 20) u84 84),Z247,Z247⟩,⟨Z1268,(R (R Z5209 u20 20) u84 84),Z1268,Z1268⟩,⟨(R (R Z2292 u76 76) u106 106),Z6546,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3251 127),(R Z7787 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4456,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5290 u20 20) u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2510 49),Z6754,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3439⟩,⟨⟨Z689,(R Z4740 u76 76),Z689,Z689⟩,⟨Z1796,Z5701,Z1796,Z1796⟩,⟨(R u49 Z2707 49),Z7006,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z965 u84 84),(R (R Z5041 u76 76) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z6166 u58 58) u122 122),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3116,(R (R Z7596 u58 58) u122 122),Z3116,Z3116⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z4214 u20 20) u84 84),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u30 Z1305 30),(R (R Z5227 u20 20) u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2341,(R (R Z6599 u58 58) u122 122),Z2341,Z2341⟩,⟨(R u63 Z3268 63),(R (R (R Z7836 u44 44) u58 58) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4510,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u30 Z1506 30),(R (R Z5309 u20 20) u84 84),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u113 Z2540 113),Z6844,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3501⟩,⟨⟨(R u15 Z728 15),(R (R Z4779 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5821 u106 106),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u63 Z2814 63),(R (R Z7106 u58 58) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4092 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5072 u20 20) u84 84),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2134 u106 106),(R Z6288 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3140 63),(R (R Z7659 u58 58) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z353,(R (R Z4242 u20 20) u84 84),Z353,Z353⟩,⟨Z1369,(R (R Z5245 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2367,(R (R Z6684 u44 44) u118 118),Z2367,Z2367⟩,Z3316⟩,⟨⟨Z568,Z4588,Z568,Z568⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5526,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z6873 u58 58) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589⟩,⟨⟨(R u79 Z751 79),(R Z4888 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1862 104),Z5960,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7162 u58 58) u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z793 79),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1955 102),Z6044,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z3024 63),Z7261,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4162 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5171,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2236,Z6438,Z2236,Z2236⟩,⟨(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z7762 u44 44) u58 58) u122 122),(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z3228 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z423 1),Z4406,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1410,(R (R Z5267 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6722,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3394⟩,⟨⟨(R u79 Z648 79),Z4696,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1750 102),Z5581,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2681,(R (R Z6945 u58 58) u122 122),Z2681,Z2681⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3983 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z888 u20 20),(R Z5001 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6110,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z3080,(R Z7365 u44 44),Z3080,Z3080⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4202 u20 20) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1283,(R (R Z5214 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2300,(R Z6562 u118 118),Z2300,Z2300⟩,⟨(R u127 Z3255 127),(R (R Z7793 u58 58) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z472,Z4468,Z472,Z472⟩,⟨Z1473,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1473,Z1473⟩,⟨(R u113 Z2526 113),Z6761,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3463⟩,⟨⟨Z702,(R Z4761 u106 106),Z702,Z702⟩,⟨Z1809,(R Z5734 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2743 113),(R Z7027 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4048,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5059 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u104 Z2081 104),Z6182,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z3120 u122 122),(R (R (R Z7626 u44 44) u58 58) u122 122),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4225 u20 20) u84 84) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1328,(R (R Z5232 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2345,Z6618,Z2345,Z2345⟩,⟨(R u63 Z3272 63),(R Z7843 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4538,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u30 Z1513 30),Z5427,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2545 49),Z6848,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3519⟩,⟨⟨(R u15 Z735 15),(R (R Z4783 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1847,(R Z5847 u106 106),Z1847,Z1847⟩,⟨(R u127 Z2846 127),(R Z7132 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4104 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,Z5105,Z1129,Z1129⟩,⟨Z2145,Z6298,Z2145,Z2145⟩,⟨(R u127 Z3154 127),(R (R (R Z7681 u44 44) u58 58) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4246 u20 20) u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1376,(R (R Z5250 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2378,Z6690,Z2378,Z2378⟩,Z3320⟩,⟨⟨(R Z588 u44 44),Z4636,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u88 Z1650 88),(R Z5535 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2624 113),(R (R (R Z6877 u44 44) u58 58) u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3616⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z5990,Z1871,Z1871⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7167,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4966 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6062,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z3037 63),(R Z7267 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4174,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1248,(R Z5177 u106 106),Z1248,Z1248⟩,⟨Z2241,(R (R Z6446 u58 58) u122 122),Z2241,Z2241⟩,⟨(R u63 Z3234 63),(R (R Z7767 u58 58) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4426,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1424,(R (R Z5272 u20 20) u84 84),Z1424,Z1424⟩,⟨(R Z2477 u44 44),(R (R Z6730 u58 58) u122 122),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3403⟩,⟨⟨(R u79 Z659 79),Z4716,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1770,Z5606,Z1770,Z1770⟩,⟨Z2694,(R (R Z6981 u58 58) u122 122),Z2694,Z2694⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4002,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z914 u84 84),(R Z5010 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z2061 104),Z6134,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z3095 u44 44) u58 58),(R (R Z7422 u58 58) u122 122),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4206 u20 20) u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1288,(R (R Z5218 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2319,(R (R Z6568 u58 58) u122 122),Z2319,Z2319⟩,⟨(R u127 Z3259 127),(R Z7809 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z480,(R Z4488 u106 106),Z480,Z480⟩,⟨Z1493,(R (R Z5299 u20 20) u84 84),Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z6820,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3488⟩,⟨⟨Z715,(R (R Z4770 u20 20) u84 84),Z715,Z715⟩,⟨Z1815,Z5747,Z1815,Z1815⟩,⟨Z2755,Z7031,Z2755,Z2755⟩,Z3735⟩⟩,⟨⟨⟨Z88,(R (R (R Z4055 u20 20) u76 76) u84 84),Z88,Z88⟩,⟨(R u86 Z1051 86),(R (R Z5063 u20 20) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2095,Z6198,Z2095,Z2095⟩,⟨Z3124,Z7643,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4230 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5236 u20 20) u84 84),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2351,(R (R Z6627 u58 58) u122 122),Z2351,Z2351⟩,⟨(R u127 Z3292 127),(R (R (R (R Z7848 u44 44) u58 58) u118 118) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4550,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1553,(R Z5514 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2570 113),(R Z6854 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3536⟩,⟨⟨(R u79 Z743 79),Z4822,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1852,(R Z5852 u106 106),Z1852,Z1852⟩,⟨(R u127 Z2852 127),Z7139,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3774⟩⟩,⟨⟨⟨Z146,(R Z4116 u76 76),Z146,Z146⟩,⟨(R u88 Z1158 88),Z5114,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6318,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u127 Z3165 127),Z7733,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4250 u20 20) u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1390,(R (R Z5254 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u102 Z2388 102),(R (R Z6700 u58 58) u122 122),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3327⟩,⟨⟨Z618,(R Z4654 u106 106),Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5541,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6881 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩,⟨⟨(R u15 Z761 15),(R Z4917 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),(R Z6012 u44 44),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R (R Z7172 u58 58) u118 118) u122 122),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3950,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4975 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2001 u40 40),(R Z6084 u44 44),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3051 127),(R (R (R Z7286 u44 44) u58 58) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4186,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1262,Z5189,Z1262,Z1262⟩,⟨Z2285,(R (R Z6490 u58 58) u122 122),Z2285,Z2285⟩,⟨(R u63 Z3247 63),Z7773,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4444 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1442 u84 84),(R (R Z5276 u20 20) u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2493,Z6742,Z2493,Z2493⟩,Z3432⟩,⟨⟨(R u30 Z679 30),Z4728,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1787,Z5662,Z1787,Z1787⟩,⟨(R Z2698 u84 84),Z6998,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4020,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z960,(R (R Z5036 u76 76) u106 106),Z960,Z960⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6156,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z3106,(R (R Z7467 u58 58) u122 122),Z3106,Z3106⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4210 u20 20) u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u30 Z1294 30),(R (R Z5222 u20 20) u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2331,Z6590,Z2331,Z2331⟩,⟨Z3264,(R (R Z7816 u58 58) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R Z506 u76 76),Z4500,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1497 u94 94),(R (R Z5304 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z6828 u58 58) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3495⟩,⟨⟨(R Z721 u94 94),(R (R Z4774 u20 20) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1822,Z5763,Z1822,Z1822⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7036 u58 58) u118 118) u122 122),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4076 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1058 86),(R (R Z5068 u20 20) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2121,(R Z6228 u118 118),Z2121,Z2121⟩,⟨(R u63 Z3136 63),(R (R Z7651 u58 58) u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4236 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1362,(R (R Z5241 u20 20) u84 84),Z1362,Z1362⟩,⟨Z2358,(R (R Z6670 u58 58) u122 122),Z2358,Z2358⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z556 79),Z4572,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5521,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6860,Z2594,Z2594⟩,Z3572⟩,⟨⟨(R u79 Z747 79),(R Z4861 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1857 104),Z5871,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2870,(R Z7147 u44 44),Z2870,Z2870⟩,Z3799⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4123 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1165 88),Z5134,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2212 u44 44),(R (R Z6346 u58 58) u122 122),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3185,Z7738,Z3185,Z3185⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4340,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1395,(R (R Z5258 u20 20) u84 84),Z1395,Z1395⟩,⟨(R Z2397 u106 106),(R (R Z6707 u58 58) u122 122),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3353⟩,⟨⟨(R u15 Z630 15),(R Z4664 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5550,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,(R Z6896 u44 44),Z2652,Z2652⟩,Z3639⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1900 102),(R Z6024 u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2953 113),(R (R Z7226 u58 58) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z787 79),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6032,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3018,Z7254,Z3018,Z3018⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4152,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5146,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2223,Z6414,Z2223,Z2223⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R Z7758 u58 58) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4360,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R (R Z5264 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6713,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3378⟩,⟨⟨(R u79 Z645 79),Z4684,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1735 u38 38),(R Z5571 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2670 u20 20),Z6908,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3980,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4988 u76 76),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u104 Z2010 104),(R (R Z6098 u58 58) u122 122),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3063 127),(R Z7338 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z249,(R (R Z4199 u20 20) u84 84),Z249,Z249⟩,⟨Z1273,(R (R Z5210 u20 20) u84 84),Z1273,Z1273⟩,⟨(R Z2293 u76 76),(R Z6552 u44 44),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3252 127),(R Z7788 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z459,Z4458,Z459,Z459⟩,⟨Z1447,(R (R Z5291 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u49 Z2522 49),Z6755,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3452⟩,⟨⟨(R u30 Z690 30),(R Z4747 u76 76),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1799,Z5704,Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R (R Z7008 u58 58) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4038,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R Z5047 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z6167 u58 58) u122 122),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z3117,(R (R Z7604 u58 58) u122 122),Z3117,Z3117⟩⟩,⟨⟨Z300,(R (R Z4215 u20 20) u84 84),Z300,Z300⟩,⟨Z1316,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1316,Z1316⟩,⟨Z2342,(R (R Z6600 u58 58) u122 122),Z2342,Z2342⟩,⟨(R u63 Z3269 63),Z7837,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4522,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u30 Z1507 30),(R (R Z5310 u20 20) u84 84),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2541,Z6845,Z2541,Z2541⟩,Z3505⟩,⟨⟨(R u15 Z731 15),(R (R Z4780 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5839 u106 106),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z2815 63),(R (R Z7117 u58 58) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4096 u76 76) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5088,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2135,(R (R Z6290 u58 58) u122 122),Z2135,Z2135⟩,⟨(R u127 Z3151 127),(R (R Z7677 u58 58) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z354,(R (R Z4243 u20 20) u84 84),Z354,Z354⟩,⟨Z1370,(R (R Z5246 u20 20) u84 84),Z1370,Z1370⟩,⟨(R Z2372 u38 38),(R (R (R Z6686 u44 44) u58 58) u122 122),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3317⟩,⟨⟨Z573,(R Z4624 u106 106),Z573,Z573⟩,⟨Z1606,Z5528,Z1606,Z1606⟩,⟨(R u113 Z2621 113),(R Z6874 u44 44),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3601⟩,⟨⟨(R u79 Z752 79),Z4894,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1863 104),Z5962,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7163 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z794 79),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6050,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z3025 63),Z7262,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4164 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1228 88),(R Z5173 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2237,(R Z6442 u118 118),Z2237,Z2237⟩,⟨(R (R (R Z3229 u94 94) u118 118) u122 122),Z7763,(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R (R Z3229 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z424 1),Z4408,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1413,(R (R Z5269 u20 20) u84 84),Z1413,Z1413⟩,⟨Z2454,(R Z6726 u44 44),Z2454,Z2454⟩,Z3395⟩,⟨⟨(R u79 Z656 79),Z4700,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1757 102),Z5583,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2684,Z6961,Z2684,Z2684⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3984 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z889 u22 22),(R (R Z5005 u76 76) u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6112,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z7372 u44 44),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4203 u20 20) u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1285,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1285,Z1285⟩,⟨Z2304,(R Z6564 u118 118),Z2304,Z2304⟩,⟨(R u127 Z3256 127),(R Z7794 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z474,Z4470,Z474,Z474⟩,⟨Z1490,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R (R Z6763 u58 58) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3464⟩,⟨⟨Z704,Z4764,Z704,Z704⟩,⟨Z1812,(R Z5737 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2744 113),(R Z7028 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4052 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1045 u22 22),(R (R Z5060 u20 20) u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2083,Z6186,Z2083,Z2083⟩,⟨(R Z3121 u122 122),(R (R Z7629 u58 58) u122 122),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4227 u20 20) u84 84) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1335 u94 94),(R (R Z5233 u20 20) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2347,(R Z6622 u118 118),Z2347,Z2347⟩,⟨(R u63 Z3273 63),(R (R (R Z7845 u44 44) u58 58) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4542,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u30 Z1516 30),Z5428,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u49 Z2547 49),Z6850,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3521⟩,⟨⟨(R u15 Z737 15),Z4799,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z1849 104),(R Z5848 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2847 127),Z7134,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4108 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R Z5108 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,Z6302,Z2154,Z2154⟩,⟨(R u127 Z3162 127),(R (R Z7684 u58 58) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4247 u20 20) u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1381,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1381,Z1381⟩,⟨(R u102 Z2382 102),(R Z6694 u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3321⟩,⟨⟨(R Z589 u44 44),Z4640,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1655 u94 94),Z5538,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2632 113),Z6878,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3617⟩,⟨⟨Z758,(R Z4907 u76 76),Z758,Z758⟩,⟨Z1885,Z5992,Z1885,Z1885⟩,⟨(R u104 Z2902 104),(R Z7168 u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4967 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z6066,Z1977,Z1977⟩,⟨(R u127 Z3045 127),(R (R Z7282 u58 58) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4176,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1251,Z5183,Z1251,Z1251⟩,⟨Z2273,(R (R Z6447 u58 58) u122 122),Z2273,Z2273⟩,⟨(R u63 Z3237 63),(R (R (R Z7768 u58 58) u118 118) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4428,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1427,(R (R Z5273 u20 20) u84 84),Z1427,Z1427⟩,⟨(R Z2478 u40 40),Z6731,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3415⟩,⟨⟨(R u79 Z660 79),Z4720,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1782,(R Z5634 u106 106),Z1782,Z1782⟩,⟨(R Z2695 u84 84),Z6992,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4004,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R Z5011 u76 76),Z917,Z917⟩,⟨(R u104 Z2062 104),Z6136,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z3096 u44 44),(R Z7429 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4207 u20 20) u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u30 Z1289 30),(R (R Z5219 u20 20) u84 84),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2326,Z6570,Z2326,Z2326⟩,⟨(R u127 Z3260 127),(R (R Z7810 u44 44) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z484,Z4492,Z484,Z484⟩,⟨(R Z1494 u94 94),(R (R Z5300 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2531 113),Z6823,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3489⟩,⟨⟨(R Z718 u94 94),(R (R Z4771 u20 20) u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1817,Z5749,Z1817,Z1817⟩,⟨Z2764,(R Z7032 u118 118),Z2764,Z2764⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4056 u20 20) u76 76) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1052 86),(R (R Z5065 u20 20) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2096,(R Z6216 u44 44),Z2096,Z2096⟩,⟨(R u63 Z3125 63),Z7646,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4231 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5237 u20 20) u84 84),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2352,(R (R Z6628 u58 58) u122 122),Z2352,Z2352⟩,⟨(R u127 Z3293 127),(R (R Z7850 u58 58) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4560,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5517,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2571 113),(R (R Z6855 u58 58) u122 122),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3540⟩,⟨⟨(R u79 Z744 79),Z4823,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1853,Z5865,Z1853,Z1853⟩,⟨Z2855,Z7141,Z2855,Z2855⟩,Z3793⟩⟩,⟨⟨⟨Z152,(R Z4120 u76 76),Z152,Z152⟩,⟨(R u88 Z1159 88),Z5126,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2162 u44 44) u58 58),Z6334,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u127 Z3166 127),Z7735,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4251 u20 20) u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1392,(R (R Z5255 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u102 Z2389 102),(R Z6702 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3328⟩,⟨⟨(R u15 Z619 15),(R Z4656 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5544 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z6882 u58 58) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3632⟩,⟨⟨(R u15 Z762 15),(R Z4919 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),Z6014,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2912,Z7180,Z2912,Z2912⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3954,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4976 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2002 u40 40),Z6086,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3056 127),Z7287,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4187,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1264,Z5191,Z1264,Z1264⟩,⟨(R Z2289 u106 106),(R (R Z6492 u58 58) u122 122),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3248 127),(R (R Z7775 u58 58) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4448,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1443 u76 76),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u104 Z2497 104),Z6744,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3434⟩,⟨⟨Z680,Z4732,Z680,Z680⟩,⟨Z1788,Z5671,Z1788,Z1788⟩,⟨(R Z2699 u84 84),(R (R Z7000 u58 58) u122 122),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4024 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,(R (R Z5037 u76 76) u106 106),Z961,Z961⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z6162 u118 118),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z3107,(R (R (R Z7482 u44 44) u58 58) u122 122),Z3107,Z3107⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z4211 u20 20) u84 84),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1296,(R (R Z5223 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2338,(R Z6594 u118 118),Z2338,Z2338⟩,⟨(R u63 Z3265 63),(R (R (R Z7817 u58 58) u118 118) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4502,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u30 Z1501 30),(R (R Z5305 u20 20) u84 84),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u113 Z2535 113),Z6840,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3496⟩,⟨⟨(R Z722 u94 94),(R (R Z4776 u20 20) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1828,Z5764,Z1828,Z1828⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7052 u58 58) u122 122),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4078 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1063,(R (R Z5069 u20 20) u84 84),Z1063,Z1063⟩,⟨(R Z2130 u106 106),(R (R Z6230 u58 58) u122 122),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3137 63),Z7654,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4238 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,(R (R Z5242 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2360,(R (R Z6671 u58 58) u122 122),Z2360,Z2360⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z557 79),Z4576,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5522,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2596 49),(R (R Z6862 u58 58) u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3575⟩,⟨⟨(R u79 Z748 79),(R Z4884 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1858,Z5872,Z1858,Z1858⟩,⟨(R Z2880 u40 40),(R (R Z7151 u58 58) u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4124 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1167,Z5137,Z1167,Z1167⟩,⟨(R Z2214 u44 44),(R (R Z6347 u58 58) u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u30 Z3186 30),(R Z7739 u118 118),(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4344 u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1397,(R (R Z5260 u20 20) u84 84),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6708 u58 58) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3357⟩,⟨⟨(R u15 Z631 15),(R Z4668 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5565,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,(R Z6899 u118 118),Z2658,Z2658⟩,Z3641⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1901 102),(R (R Z6026 u58 58) u122 122),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2955 113),(R Z7233 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6034,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z3019 63),(R (R Z7256 u58 58) u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4158,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5147,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2224,Z6418,Z2224,Z2224⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7759 u44 44),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4364,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1406,(R (R Z5265 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6714,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3380⟩,⟨⟨(R u79 Z646 79),Z4688,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1736,Z5577,Z1736,Z1736⟩,⟨(R Z2671 u20 20),(R Z6912 u44 44),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3651⟩⟩,⟨⟨⟨Z35,(R (R Z3981 u20 20) u84 84),Z35,Z35⟩,⟨(R (R Z886 u20 20) u22 22),(R Z4989 u76 76),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u104 Z2013 104),(R (R Z6099 u58 58) u122 122),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3068,(R Z7357 u44 44),Z3068,Z3068⟩⟩,⟨⟨Z258,(R (R Z4200 u20 20) u84 84),Z258,Z258⟩,⟨Z1277,(R (R Z5211 u20 20) u84 84),Z1277,Z1277⟩,⟨(R (R Z2294 u76 76) u106 106),Z6554,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3253 127),(R (R (R Z7790 u44 44) u58 58) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z463,Z4460,Z463,Z463⟩,⟨(R u30 Z1452 30),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2524 49),(R Z6759 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨(R u30 Z691 30),(R (R Z4751 u20 20) u84 84),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1800,Z5716,Z1800,Z1800⟩,⟨(R u113 Z2738 113),(R (R Z7015 u58 58) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4040,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R Z5053 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2073 104),(R (R Z6168 u58 58) u122 122),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z3118 u122 122),(R (R Z7611 u58 58) u122 122),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4216 u20 20) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1317,(R (R Z5229 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2343,(R Z6610 u44 44),Z2343,Z2343⟩,⟨(R u63 Z3270 63),(R (R Z7839 u58 58) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z512,(R Z4526 u106 106),Z512,Z512⟩,⟨(R u30 Z1510 30),(R (R Z5311 u20 20) u84 84),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u49 Z2542 49),(R Z6846 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3506⟩,⟨⟨(R u15 Z732 15),(R (R Z4781 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1845 104),(R Z5843 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2826 63),Z7128,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4098 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z5103,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2141,(R (R Z6291 u58 58) u122 122),Z2141,Z2141⟩,⟨(R u127 Z3152 127),(R Z7679 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z364,(R (R Z4244 u20 20) u84 84),Z364,Z364⟩,⟨Z1371,(R (R Z5247 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u102 Z2376 102),(R (R (R Z6687 u44 44) u58 58) u122 122),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3318⟩,⟨⟨Z579,Z4628,Z579,Z579⟩,⟨(R Z1631 u24 24),Z5531,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2622 113),(R Z6875 u44 44),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3613⟩,⟨⟨(R u79 Z753 79),Z4897,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1864,Z5970,Z1864,Z1864⟩,⟨(R u104 Z2891 104),(R (R Z7165 u44 44) u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z810 u76 76),(R (R (R Z4935 u20 20) u76 76) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6052,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z3030 63),(R Z7263 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4170,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5174 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2238,(R Z6444 u118 118),Z2238,Z2238⟩,⟨(R u63 Z3232 63),(R (R Z7765 u58 58) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4410,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1418 u20 20),(R (R (R Z5270 u20 20) u84 84) u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6727,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3397⟩,⟨⟨(R u79 Z657 79),Z4704,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1762 u106 106),Z5585,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2687,(R (R Z6970 u58 58) u122 122),Z2687,Z2687⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3992,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z907 86),(R Z5008 u76 76),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6118,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z3093 u58 58),(R (R Z7387 u58 58) u122 122),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4204 u20 20) u84 84),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1286,(R (R Z5216 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2313,(R (R Z6566 u58 58) u122 122),Z2313,Z2313⟩,⟨(R u127 Z3257 127),(R (R Z7795 u58 58) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z475,Z4476,Z475,Z475⟩,⟨Z1491,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2528 113),(R (R Z6817 u58 58) u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3465⟩,⟨⟨Z708,Z4767,Z708,Z708⟩,⟨Z1813,Z5743,Z1813,Z1813⟩,⟨(R u113 Z2745 113),(R (R Z7029 u44 44) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4053 u20 20) u76 76) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u22 22),(R (R Z5061 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2084,Z6194,Z2084,Z2084⟩,⟨Z3122,(R (R Z7631 u58 58) u122 122),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5234 u20 20) u84 84),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2348,(R Z6624 u118 118),Z2348,Z2348⟩,⟨(R u63 Z3274 63),(R (R Z7846 u44 44) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4546,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u30 Z1519 30),Z5453,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2548 49),(R Z6851 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3524⟩,⟨⟨(R u15 Z741 15),Z4814,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1850 104),(R Z5849 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2849 127),(R Z7135 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3769⟩⟩,⟨⟨⟨Z139,(R Z4110 u76 76),Z139,Z139⟩,⟨(R Z1154 u24 24),Z5110,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6310,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u127 Z3163 127),(R (R Z7686 u58 58) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4248 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1388,(R (R Z5252 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u102 Z2383 102),(R (R Z6698 u58 58) u122 122),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3325⟩,⟨⟨(R Z590 u44 44),Z4644,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1659,Z5539,Z1659,Z1659⟩,⟨(R u113 Z2633 113),(R Z6879 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3618⟩,⟨⟨(R u15 Z759 15),(R Z4909 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1886,Z5994,Z1886,Z1886⟩,⟨(R u88 Z2903 88),(R (R Z7169 u58 58) u122 122),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4968 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,Z6070,Z1989,Z1989⟩,⟨(R u127 Z3049 127),(R Z7284 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4178,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1254,Z5186,Z1254,Z1254⟩,⟨Z2274,(R (R Z6448 u58 58) u122 122),Z2274,Z2274⟩,⟨(R u63 Z3238 63),(R Z7771 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4432,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1433,(R (R Z5274 u20 20) u84 84),Z1433,Z1433⟩,⟨(R (R Z2479 u40 40) u44 44),Z6738,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3418⟩,⟨⟨Z669,Z4722,Z669,Z669⟩,⟨Z1783,(R Z5656 u106 106),Z1783,Z1783⟩,⟨(R Z2696 u84 84),Z6995,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R (R Z5014 u76 76) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2063 104),Z6138,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R (R Z3097 u44 44) u58 58),(R (R Z7433 u58 58) u122 122),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4208 u20 20) u84 84),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1290,(R (R Z5220 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2327,(R Z6584 u44 44),Z2327,Z2327⟩,⟨(R u127 Z3261 127),(R (R (R Z7811 u44 44) u58 58) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z491,Z4496,Z491,Z491⟩,⟨(R Z1495 u94 94),(R (R Z5302 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6824 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3491⟩,⟨⟨Z719,(R (R Z4772 u20 20) u84 84),Z719,Z719⟩,⟨Z1818,Z5751,Z1818,Z1818⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7033 u58 58) u122 122),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4064 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2099,Z6222,Z2099,Z2099⟩,⟨(R u63 Z3127 63),(R Z7647 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4232 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,(R (R Z5239 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2354,(R Z6666 u118 118),Z2354,Z2354⟩,⟨(R u127 Z3294 127),(R (R (R Z7851 u58 58) u118 118) u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4564 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5518,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2577 113),(R Z6858 u44 44),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3542⟩,⟨⟨(R u79 Z745 79),Z4825,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1855 104),Z5869,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2859,Z7142,Z2859,Z2859⟩,Z3794⟩⟩,⟨⟨⟨Z159,(R (R Z4121 u20 20) u84 84),Z159,Z159⟩,⟨(R u88 Z1161 88),Z5127,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2189,Z6338,Z2189,Z2189⟩,⟨Z3175,(R Z7736 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4252 u20 20) u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1393,(R (R Z5256 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2390,(R (R Z6705 u58 58) u122 122),Z2390,Z2390⟩,Z3351⟩,⟨⟨(R u15 Z621 15),(R Z4658 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5547,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,(R (R (R Z6883 u58 58) u118 118) u122 122),Z2645,Z2645⟩,Z3633⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),Z6018,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2932 49),(R Z7183 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3966,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4977 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2004 104),Z6088,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3057 127),(R (R Z7289 u58 58) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4194 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1265,Z5192,Z1265,Z1265⟩,⟨(R (R Z2290 u76 76) u106 106),Z6534,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3249 127),Z7783,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4452,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5288 u20 20) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u104 Z2498 104),Z6745,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3436⟩,⟨⟨Z686,(R Z4733 u76 76),Z686,Z686⟩,⟨Z1789,(R Z5689 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2705 49),(R Z7004 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z963,(R (R Z5038 u76 76) u106 106),Z963,Z963⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6164 u118 118),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z3114,(R (R Z7485 u58 58) u122 122),Z3114,Z3114⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4212 u20 20) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u30 Z1299 30),(R (R Z5224 u20 20) u84 84),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2339,(R Z6596 u118 118),Z2339,Z2339⟩,⟨(R u63 Z3266 63),(R Z7833 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4504,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u30 Z1503 30),(R (R Z5307 u20 20) u84 84),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2537 113),Z6842,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3498⟩,⟨⟨(R Z723 u94 94),(R (R (R Z4777 u20 20) u84 84) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1834,Z5767,Z1834,Z1834⟩,⟨Z2806,(R (R Z7067 u58 58) u122 122),Z2806,Z2806⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4080 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1069,(R (R Z5070 u20 20) u84 84),Z1069,Z1069⟩,⟨(R Z2131 u106 106),(R (R Z6231 u58 58) u122 122),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3138 63),(R Z7655 u44 44),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4240 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1366,(R (R Z5243 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2361,(R (R Z6672 u58 58) u122 122),Z2361,Z2361⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z562 u76 76),Z4580,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5524,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6870,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3579⟩,⟨⟨(R u79 Z749 79),(R Z4885 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1860,Z5915,Z1860,Z1860⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7158 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3810⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4142,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1181,Z5138,Z1181,Z1181⟩,⟨Z2217,(R (R Z6348 u58 58) u122 122),Z2217,Z2217⟩,⟨(R u30 Z3197 30),(R (R Z7740 u58 58) u122 122),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨Z406,Z4348,Z406,Z406⟩,⟨Z1398,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6710 u58 58) u118 118) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3359⟩,⟨⟨(R u15 Z632 15),(R Z4672 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5567 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,(R (R Z6900 u58 58) u122 122),Z2664,Z2664⟩,Z3642⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1905 102),(R (R Z6027 u58 58) u122 122),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2956 113),(R (R Z7237 u58 58) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27255 ok27255)
