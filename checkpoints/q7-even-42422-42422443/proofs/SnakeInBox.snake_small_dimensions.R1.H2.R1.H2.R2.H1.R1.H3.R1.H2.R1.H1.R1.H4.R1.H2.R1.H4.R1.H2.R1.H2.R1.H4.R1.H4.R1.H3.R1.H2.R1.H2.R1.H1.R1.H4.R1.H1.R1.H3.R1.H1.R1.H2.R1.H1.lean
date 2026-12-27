import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s36403 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 1098959680723648524) (lf 90117)) (node (lf 3825541129) (lf 1117012562409111587) (lf 6936804531906789441586) (lf 3825541129)) (node (lf 1663051) (lf 819750793317351470) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 909824987639660594) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997286160605188) (lf 3490135) (lf 120952453791756) (lf 9887652997286160605188)) (node (lf 3154485289) (lf 119852807651344) (lf 9002947957855609290808) (lf 3154485289)) (node (lf 102158438020455122562727954) (lf 1080981565829988404) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896947) (lf 111057922941002) (lf 7986896947) (lf 7986896947))) (node (node (lf 10738647188) (lf 89620666875920) (lf 945837292856688660) (lf 10738647188)) (node (lf 11437512781245968695334) (lf 783712100559470620) (lf 990899677409542212) (lf 11437512781245968695334)) (node (lf 9076798001593970114710) (lf 8855446081551400173658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643491687329514818043960) (lf 6979420168) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1564815) (lf 1080958479508570156) (lf 9002947946860493013028) (lf 1564815)) (node (lf 8389107741) (lf 9150404808059149271080) (lf 8389107741) (lf 8389107741)) (node (lf 778327) (lf 1004413777510744084) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 945857082320945160) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1204363) (lf 3244337) (lf 828755793682972684) (lf 1204363)) (node (lf 129204361732267) (lf 954848888546885648) (lf 882803390479368242) (lf 129204361732267)) (node (lf 13960298692) (lf 7822257252446690033710) (lf 13960298692) (lf 13960298692)) (node (lf 16040943787) (lf 990895278490615868) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435957261) (lf 3490145) (lf 738671709997269012) (lf 5435957261)) (node (lf 7583637521) (lf 1116994970222805008) (lf 9002893916859104002108) (lf 7583637521)) (node (lf 51133264076883) (lf 9150548930943806783542) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867061) (lf 1099000918584492112) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14698111115) (lf 116561319460880) (lf 9002758795676143108132) (lf 14698111115)) (node (lf 3825655861) (lf 9297996768450533867548) (lf 108858631192646) (lf 3825655861)) (node (lf 104576584825608357357961242) (lf 105014500835336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266875) (lf 81371108376584) (lf 8255266875) (lf 8255266875))) (node (node (lf 417827) (lf 1116999921649516590) (lf 801732000116785190) (lf 417827)) (node (lf 1441222253529727008) (lf 9150593959243499175976) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1153045214564941984) (lf 882810541331480612) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067553) (lf 891820483057057800) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 891813885987192844) (lf 11074183301)) (node (lf 24741897609229) (lf 1008898681950502928) (lf 990889780731117618) (lf 24741897609229)) (node (lf 113813078204559) (lf 8043744282121173909550) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 107764958167108) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7453313349478921994260) (lf 7748434236364146507923)) (node (lf 1089973376620322978) (lf 1008923970718318608) (lf 9002956967253887303740) (lf 1089973376620322978)) (node (lf 64327672045637) (lf 8855392031758801862734) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863588) (lf 14966128728) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 121508719730843) (lf 878301993364799516) (lf 6936804524210208047140) (lf 121508719730843)) (node (lf 67624059232307) (lf 9298275991627431346204) (lf 1098989367538319434) (lf 67624059232307)) (node (lf 51133398294557) (lf 12818645000) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366077) (lf 828753594659684360) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8412490009117514285188) (lf 963877534855512118) (lf 9002947947960004640806) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 837764092583641132) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 90167202013220) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 111057654333448) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 3293515) (lf 107759119400972) (lf 1138699)) (node (lf 103365704237220) (lf 95661001654288) (lf 7748515317645549535288) (lf 103365704237220)) (node (lf 7583965201) (lf 1135007169977434164) (lf 7583965201) (lf 7583965201)) (node (lf 7584211053) (lf 108864469794886) (lf 7584211053) (lf 7584211053))) (node (node (lf 1237015) (lf 3219847) (lf 882786897804951572) (lf 1237015)) (node (lf 64325255864357) (lf 756690502795198492) (lf 9002902928456405270596) (lf 64325255864357)) (node (lf 990909030104334484) (lf 8855401042256591503444) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880247) (lf 134153237332072) (lf 16577880247) (lf 16577880247))) (node (node (lf 221199) (lf 1116985074618228776) (lf 7748515306650433257508) (lf 221199)) (node (lf 9224227824150620029082) (lf 7822203205952626606120) (lf 115455969394770) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 14965997580) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975676) (lf 93465468026888) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 127005875364007) (lf 963886881576763476) (lf 7305793452179133595690) (lf 127005875364007)) (node (lf 5973352519) (lf 8265096202707324796972) (lf 5973352519) (lf 5973352519)) (node (lf 7852564549) (lf 1004413778987139114) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 134148203937800) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 891802890870751244) (lf 155659)) (node (lf 101166412513444) (lf 1080987068958376032) (lf 7748461271151486107698) (lf 101166412513444)) (node (lf 12175328519691862294538) (lf 963865983540690990) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121098345) (lf 122607492595762) (lf 8121098345) (lf 8121098345))) (node (node (lf 3154239499) (lf 3490139) (lf 120953259130892) (lf 3154239499)) (node (lf 385065) (lf 138546787024912) (lf 1098979471933505592) (lf 385065)) (node (lf 118211795902611) (lf 1080983764853276724) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 945870277333106768) (lf 16443662547) (lf 16443662547))) (node (node (lf 12349341844) (lf 95668450738192) (lf 81371108933652) (lf 12349341844)) (node (lf 101717107957911) (lf 8855220867485170778140) (lf 1098986069003436100) (lf 101717107957911)) (node (lf 6510288983) (lf 9298276025712291807322) (lf 6510288983) (lf 6510288983)) (node (lf 141303956283577) (lf 747678904554258440) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2214830097) (lf 1135014320024813612) (lf 90166933520420) (lf 2214830097)) (node (lf 139100906021037) (lf 8855364989270316662824) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827031) (lf 1004418175557320724) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 101162317971464) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 93464394285068) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 1080949679992307728) (lf 7748524321546269409330) (lf 129205167055019)) (node (lf 1695823) (lf 9150422825756193669166) (lf 1695823) (lf 1695823)) (node (lf 1126030764498567338) (lf 909834889686761540) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3422724115) (lf 3228003) (lf 7305676346494193844244) (lf 3422724115)) (node (lf 32439284441139) (lf 981897974504865808) (lf 891816087292264508) (lf 32439284441139)) (node (lf 51132995625029) (lf 7896134307331279798330) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582258228) (lf 990907373118521426) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 15944730714125) (lf 119859854393360) (lf 7674611236765148987428) (lf 15944730714125)) (node (lf 3825639465) (lf 8855364982673246896156) (lf 108858899759174) (lf 3825639465)) (node (lf 121510733439131) (lf 122608834625544) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 801730896981164040) (lf 16980599003) (lf 16980599003))) (node (node (lf 1466531) (lf 117660831105076) (lf 846767996390572070) (lf 1466531)) (node (lf 614467) (lf 9298275998224501112872) (lf 614467) (lf 614467)) (node (lf 876645) (lf 909817291058266148) (lf 876645) (lf 876645)) (node (lf 1056889) (lf 990899676335603720) (lf 1056889) (lf 1056889)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 101162317971468) (lf 2617319431)) (node (lf 4094009381) (lf 783720896249823248) (lf 990889781536456754) (lf 4094009381)) (node (lf 8781650092566125297806) (lf 9298122879135705120814) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 107759388057668) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836931262867980292) (lf 3195253) (lf 828743702544842772) (lf 10182836931262867980292)) (node (lf 31339638579237) (lf 1008926169741606928) (lf 1098981670956761148) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 8265105228598277226574) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982748884) (lf 134153237332056) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 121508719730837) (lf 1008892084880695324) (lf 828752498369429540) (lf 121508719730837)) (node (lf 11585104750433446281258) (lf 6862963506918730334248) (lf 9002956978249003581520) (lf 11585104750433446281258)) (node (lf 68725987057693) (lf 7248535560) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 936839987327189000) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 30239724199943) (lf 1116999922186387510) (lf 91266713583654) (lf 30239724199943)) (node (lf 56630687883271) (lf 1116987273641361452) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925283) (lf 1004413778718703654) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 990906273405468680) (lf 3293443) (lf 3293443)))) (node (node (node (lf 5033517067) (lf 3457359) (lf 108858631045132) (lf 5033517067)) (node (lf 12617883812) (lf 954858784151683088) (lf 9002893914660080746552) (lf 12617883812)) (node (lf 132506252353743) (lf 1080966172666970164) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194641) (lf 936859785985917002) (lf 7584194641) (lf 7584194641))) (node (node (lf 1237139) (lf 3441021) (lf 891794095985967124) (lf 1237139)) (node (lf 64325524299797) (lf 9150341751067296202780) (lf 936856481612562500) (lf 64325524299797)) (node (lf 1761367) (lf 9298140914424935563348) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 134155384815724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319067) (lf 107213926858796) (lf 9002893903664964468772) (lf 1319067)) (node (lf 4094124085) (lf 8855220874082240544808) (lf 115455969525842) (lf 4094124085)) (node (lf 123709890928797) (lf 14966128652) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609204125884) (lf 891810587452260360) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8486322021408760414342) (lf 1080980471888609364) (lf 891806191956049962) (lf 8486322021408760414342)) (node (lf 5973270537) (lf 8265105209906579554348) (lf 5973270537) (lf 5973270537)) (node (lf 16443547813) (lf 105014769680426) (lf 16443547813) (lf 16443547813)) (node (lf 3375389) (lf 7248609288) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 990882084149297164) (lf 1138821)) (node (lf 12349415588) (lf 1135043458626453624) (lf 7231970451485188653106) (lf 12349415588)) (node (lf 15772377291) (lf 1135002771930906670) (lf 15772377291) (lf 15772377291)) (node (lf 108807751488355205487820840) (lf 1099000916973879352) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11745222795) (lf 3277149) (lf 134148204101644) (lf 11745222795)) (node (lf 925743) (lf 1008906378532012048) (lf 1098979471933669432) (lf 925743)) (node (lf 133605092909203) (lf 1117015860944044084) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 1004423677142073424) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107389979) (lf 10939170832) (lf 1098959680724336660) (lf 6107389979)) (node (lf 135801968418983) (lf 954848888547082268) (lf 9002920943954426413126) (lf 135801968418983)) (node (lf 66526963769429) (lf 9298276037806919712880) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905708437688) (lf 882786895388639240) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6509830161) (lf 878304193596047406) (lf 990882085223497764) (lf 6509830161)) (node (lf 138551150198956) (lf 8855392010868080934952) (lf 138551150198956) (lf 138551150198956)) (node (lf 106390194929471084095537232) (lf 990873288258060308) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023647) (lf 909830483788398600) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 846774590507466764) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 783718697226534928) (lf 909824988243640370) (lf 8633859947400709554314)) (node (lf 100949364644900102929465358) (lf 9150512897748741242926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 1004417079266902084) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 3211625) (lf 7231925398996240449556) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 1135020364117164048) (lf 909830484728037436) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 9298113878533520130106) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 115455969452114) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 51131384569877) (lf 131954482479120) (lf 765702103854563364) (lf 51131384569877)) (node (lf 12416639145) (lf 8265105201110486532124) (lf 9002947967751213940810) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 114362027737096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 891802890870751240) (lf 16846250203) (lf 16846250203))) (node (node (lf 88255274378863047984037892) (lf 136347495333923) (lf 882796793678037030) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 7600842279266732589100) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 1004418176631062564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 936857579513495560) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 909830483788398604) (lf 11208351879)) (node (lf 7315365933) (lf 927836086473162768) (lf 7231970454783723536440) (lf 7315365933)) (node (lf 6510223439) (lf 9150593962542034059310) (lf 6510223439) (lf 6510223439)) (node (lf 16175194287) (lf 1099000917779185732) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537312403) (lf 3252619) (lf 7748479269057321205780) (lf 10537312403)) (node (lf 33538661834773) (lf 1080987063388209168) (lf 1098981670956892220) (lf 33538661834773)) (node (lf 134704470319301) (lf 8855419053356566134862) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147447) (lf 120953259155548) (lf 8121147447) (lf 8121147447))) (node (node (lf 990895282853224602) (lf 774711505823563816) (lf 7305757420083579682852) (lf 990895282853224602)) (node (lf 103916399648923) (lf 8043555127638289121320) (lf 1098992666073038928) (lf 103916399648923)) (node (lf 12839492374438441811996) (lf 107764957872140) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067245789) (lf 91266713174024) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88859811120682653817520134) (lf 1008913531397734458) (lf 6936777505910978658346) (lf 88859811120682653817520134)) (node (lf 963883583311200390) (lf 8855256905078282829868) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876069) (lf 105014501376038) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 115454627168264) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13624369291) (lf 3227987) (lf 111057922768908) (lf 13624369291)) (node (lf 96218744414351) (lf 1080959575597105168) (lf 891813888269008952) (lf 96218744414351)) (node (lf 50033618231379) (lf 1008919572671742004) (lf 50033618231379) (lf 50033618231379)) (node (lf 17181843694) (lf 1004418179181199434) (lf 17181843694) (lf 17181843694))) (node (node (lf 12282159251) (lf 3359103) (lf 909808495569223700) (lf 12282159251)) (node (lf 93091568025198314593337364) (lf 6715389547731715719196) (lf 945863680867319876) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 9150666041026793046100) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077785) (lf 93461307031560) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1826977) (lf 927836092177694764) (lf 891802893152731172) (lf 1826977)) (node (lf 33539064504349) (lf 837761893560385576) (lf 120953527566424) (lf 33539064504349)) (node (lf 16980353237) (lf 1004392886789505044) (lf 16980353237) (lf 16980353237)) (node (lf 1056863) (lf 97863514603528) (lf 1056863) (lf 1056863))) (node (node (lf 57727112241189) (lf 1008923977362178134) (lf 936842187961401386) (lf 57727112241189)) (node (lf 5436383241) (lf 8855419034664868462636) (lf 5436383241) (lf 5436383241)) (node (lf 7449944167) (lf 105014769811498) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 801722100888010764) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 936839987327189004) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 85765396856848) (lf 846774593728774194) (lf 90068884478223274941366282)) (node (lf 14027415749) (lf 8264961095818015064110) (lf 14027415749) (lf 14027415749)) (node (lf 7315742795) (lf 1004413780195098684) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892968591) (lf 3375457) (lf 7674584206371291693076) (lf 13892968591)) (node (lf 368657) (lf 927843783054671888) (lf 882808886963765308) (lf 368657)) (node (lf 8929188018558074372242) (lf 1135043453861691444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 114362027966544) (lf 2007157) (lf 2007157))) (node (node (lf 14698127515) (lf 107214597963792) (lf 7674593222366639472676) (lf 14698127515)) (node (lf 9076653869361651925142) (lf 1116978477548339228) (lf 936857581392625734) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 81370235961352) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 945837291111350280) (lf 8389615723) (lf 8389615723))) (node (node (lf 1843361) (lf 1008913530592428078) (lf 7674611237864660615206) (lf 1843361)) (node (lf 1564855) (lf 9150548923247225389096) (lf 1564855) (lf 1564855)) (node (lf 141302345474257) (lf 122605479460884) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445859000902036996286) (lf 990895278289027080) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 97863514603532) (lf 4630618117)) (node (lf 3020251173) (lf 927833887449874448) (lf 936846586007912498) (lf 3020251173)) (node (lf 131405666967751) (lf 8265096203806836424750) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788191944845590572) (lf 107758515585092) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12013723795) (lf 3244397) (lf 801722103438393364) (lf 12013723795)) (node (lf 133603213631667) (lf 1080980466318344208) (lf 936852083566051388) (lf 133603213631667)) (node (lf 51133264076821) (lf 9298276008120105762874) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104933028053) (lf 120952655151192) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663780156267462668) (lf 138551552344080) (lf 7748434241857140441124) (lf 85837127663780156267462668)) (node (lf 136351858475176) (lf 8855446047466539712540) (lf 1098989367538155594) (lf 136351858475176)) (node (lf 53332555817045) (lf 12818513928) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 90167201529864) (lf 2072701) (lf 2072701))) (node (node (lf 125905692598437) (lf 138549404860468) (lf 936839987864404006) (lf 125905692598437)) (node (lf 11953940565910645915652) (lf 8855220876281263800364) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876163) (lf 990882084351082532) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 108858899480584) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 103361341259788) (lf 13356032135)) (node (lf 59926403915789) (lf 1008900880973791248) (lf 846777891995222072) (lf 59926403915789)) (node (lf 53331750412305) (lf 9298276001523035996206) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911023) (lf 108858027212870) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295474325) (lf 3449251) (lf 7305793440084505690132) (lf 14295474325)) (node (lf 64324987412501) (lf 1135039055815114768) (lf 891820484265033796) (lf 64324987412501)) (node (lf 121510330671253) (lf 9298167932724164952142) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 1099000919389798492) (lf 16712130791) (lf 16712130791))) (node (node (lf 270359) (lf 1080956280485314600) (lf 8117414159328276348964) (lf 270359)) (node (lf 102816351084699) (lf 9297933724652820332584) (lf 114356457898064) (lf 102816351084699)) (node (lf 123709890977949) (lf 111057050353676) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719037) (lf 882798990016725000) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 127005338443943) (lf 963883583041880142) (lf 7231970447087142141994) (lf 127005338443943)) (node (lf 5436399685) (lf 8265069181109560524844) (lf 5436399685) (lf 5436399685)) (node (lf 7047258149) (lf 1004410480452206634) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 1098993765584617480) (lf 3244301) (lf 3244301)))) (node (node (node (lf 24740957921293) (lf 3391829) (lf 114356457701388) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 102258474123280) (lf 7748569360841078079544) (lf 1071961176664260774)) (node (lf 50033618214931) (lf 1080980466318344244) (lf 50033618214931) (lf 50033618214931)) (node (lf 17181843664) (lf 990902975072010314) (lf 17181843664) (lf 17181843664))) (node (node (lf 14429905047) (lf 3473791) (lf 936830093601931284) (lf 14429905047)) (node (lf 65424767508531) (lf 8264916049926136627228) (lf 107759119564868) (lf 65424767508531)) (node (lf 1108007568553951430) (lf 8855446079352376918102) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66527500640313) (lf 107756703023112) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1826971) (lf 981891932693938220) (lf 909817291930681380) (lf 1826971)) (node (lf 4094074909) (lf 1116985074618105896) (lf 134148204101720) (lf 4094074909)) (node (lf 9298167940976811344028) (lf 882786897200971796) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 909407) (lf 882806686598234120) (lf 909407) (lf 909407))) (node (node (lf 3825541157) (lf 1117010368419266646) (lf 93465468403754) (lf 3825541157)) (node (lf 7047159889) (lf 9298167914032467279916) (lf 7047159889) (lf 7047159889)) (node (lf 16040911047) (lf 1099000916034355242) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 945837291111350284) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 765702099425329164) (lf 286725)) (node (lf 7046897705) (lf 1117012567442522202) (lf 7231952437086679138354) (lf 7046897705)) (node (lf 12175328519692063694914) (lf 837765192095268910) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1108016365720617126) (lf 936846585403932722) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1171471) (lf 3539287) (lf 6980042764) (lf 1171471)) (node (lf 385069) (lf 123151745187856) (lf 990893079266000952) (lf 385069)) (node (lf 102158438020456222074355730) (lf 1117010363385823284) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 122609103372362) (lf 7718199347) (lf 7718199347))) (node (node (lf 101165808402580) (lf 107212852920336) (lf 9002956945263654748180) (lf 101165808402580)) (node (lf 11437512781245968695318) (lf 6715398554930970476572) (lf 9003002007648207601732) (lf 11437512781245968695318)) (node (lf 53332287348821) (lf 9150593986731289870426) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445145505848) (lf 7247855624) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1826959) (lf 1080958476085649452) (lf 945846088949710884) (lf 1826959)) (node (lf 68723570810909) (lf 8855274917277769089064) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 936830092729516052) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 101160975794184) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597579) (lf 3162419) (lf 846770192460890124) (lf 1597579)) (node (lf 102815948431499) (lf 963856087935844368) (lf 882803390747803698) (lf 102815948431499)) (node (lf 14765654218) (lf 7896044228741662457902) (lf 14765654218) (lf 14765654218)) (node (lf 16846250187) (lf 103361341546556) (lf 16846250187) (lf 16846250187))) (node (node (lf 5435957257) (lf 3514795) (lf 747678907909849108) (lf 5435957257)) (node (lf 925713) (lf 1135009369000722448) (lf 7453376421863937851452) (lf 925713)) (node (lf 48933972369477) (lf 9150593966940080570422) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528305913909) (lf 115461539430482) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14698373275) (lf 117658683621392) (lf 6936741473815424745508) (lf 14698373275)) (node (lf 66524279136309) (lf 7896134290838605381660) (lf 108858899628102) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 107764957872136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 1098959680723648520) (lf 8255135803) (lf 8255135803))) (node (node (lf 1351843) (lf 1135014320159031342) (lf 828753598149492774) (lf 1351843)) (node (lf 1597507) (lf 9298167911833444024360) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005126304) (lf 882795693293994020) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1056893) (lf 936856480001851400) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 936849882931986444) (lf 13221666949)) (node (lf 59926403964965) (lf 1080956277062172688) (lf 97863514914866) (lf 59926403964965)) (node (lf 131405532684431) (lf 8265105211006091182126) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449960527) (lf 107759119622212) (lf 7449960527) (lf 7449960527))) (node (node (lf 1220629) (lf 3408241) (lf 7674674278363839266836) (lf 1220629)) (node (lf 1089971177395601554) (lf 1080981565829988368) (lf 990895278289256508) (lf 1089971177395601554)) (node (lf 51132995510293) (lf 9150539936938691559502) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863572) (lf 12818677848) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 103914654638229) (lf 954870333855924252) (lf 7231952429390097743908) (lf 103914654638229)) (node (lf 32439015923739) (lf 6420241649148895789096) (lf 945870276863344720) (lf 32439015923739)) (node (lf 68725718605853) (lf 6980100104) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 846767993437601800) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1026913085091496068) (lf 981891933365026870) (lf 945847188192903206) (lf 1026913085091496068)) (node (lf 1630279) (lf 954857684640104492) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 122606553235492) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 111057922768904) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2885787659) (lf 3342667) (lf 107759387836428) (lf 2885787659)) (node (lf 11611226276) (lf 819750793317302288) (lf 882806687940509752) (lf 11611226276)) (node (lf 62128917192721) (lf 954865381221548084) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 122608834904134) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838659603) (lf 3375485) (lf 882786898073387028) (lf 5838659603)) (node (lf 64325255864341) (lf 6862945485923151052828) (lf 909834883848290372) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 9150548947436481200212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 134148204068959) (lf 16577781975) (lf 16577781975))) (node (node (lf 778267) (lf 783720904101576748) (lf 882795692824231972) (lf 778267)) (node (lf 9224227824150619963546) (lf 7895990182247599030312) (lf 1098993765584666706) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 120952655151116) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345000124) (lf 93465736462344) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6715398561535624495238) (lf 981901280086278228) (lf 882798992432857130) (lf 6715398561535624495238)) (node (lf 7047094343) (lf 8855392013067104190508) (lf 7047094343) (lf 7047094343)) (node (lf 7852564517) (lf 936853737262678058) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 120953259130888) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 936838887815544844) (lf 286739)) (node (lf 11342758052) (lf 1117015865977405536) (lf 828760193877082162) (lf 11342758052)) (node (lf 99740291233317385788735498) (lf 1008901980485484590) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642281) (lf 105015306682418) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301723147) (lf 3539291) (lf 120953527566348) (lf 5301723147)) (node (lf 3154452497) (lf 954863182198259728) (lf 9003002001051137835064) (lf 3154452497)) (node (lf 133605361361107) (lf 1117012562409111604) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662515) (lf 1004418179583852624) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 95662008287248) (lf 1098959680724205588) (lf 1269787)) (node (lf 135802102669491) (lf 9150368772665060474908) (lf 909835982286176326) (lf 135802102669491)) (node (lf 66526963769431) (lf 9150666047623862812768) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754200477940) (lf 801722100888010760) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 270365) (lf 107214061076526) (lf 90167201955876) (lf 270365)) (node (lf 139100906021021) (lf 9150512894450206359592) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827023) (lf 105013293285396) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 1098979471933243400) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1089541) (lf 3522869) (lf 93465468026892) (lf 1089541)) (node (lf 129205167022219) (lf 1116978477548142608) (lf 891810588660383794) (lf 129205167022219)) (node (lf 61028331806795) (lf 9297996778346138517550) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930667) (lf 909834883244310596) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5570207763) (lf 3260771) (lf 7748398204264028389396) (lf 5570207763)) (node (lf 63225878454323) (lf 1008919572671741968) (lf 891816087560699964) (lf 63225878454323)) (node (lf 64327672045651) (lf 8265069188806141919290) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434528969722038816768052) (lf 1004423677276291154) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 18143888187405) (lf 123156241842192) (lf 7748398213060121411620) (lf 18143888187405)) (node (lf 8120639541) (lf 8265096193911231774748) (lf 1098987168515031110) (lf 8120639541)) (node (lf 120410684874907) (lf 111063492804616) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 828752495148040200) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351717) (lf 123158389325876) (lf 846767996659007526) (lf 1351717)) (node (lf 680003) (lf 783720896652492844) (lf 680003) (lf 680003)) (node (lf 942181) (lf 1004413778584485924) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 107759119400968) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 1098979471933243404) (lf 4764803079)) (node (lf 3020201997) (lf 94561490010128) (lf 97863783481394) (lf 3020201997)) (node (lf 8781650092566125265038) (lf 8265123225404600696878) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194347) (lf 122608700719172) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981046450943836164) (lf 3228021) (lf 7231970434992514236436) (lf 10182981046450943836164)) (node (lf 31339638579221) (lf 1080983764853276688) (lf 990895279094595644) (lf 31339638579221)) (node (lf 121510330785989) (lf 8855401038958056620110) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 134148203995224) (lf 2023543) (lf 2023543))) (node (node (lf 846764701413228692) (lf 1008913529384468508) (lf 828752498637864996) (lf 846764701413228692)) (node (lf 11585104750433446281242) (lf 7600833269868454576168) (lf 990906273405534288) (lf 11585104750433446281242)) (node (lf 68725718556701) (lf 14966161416) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 91265370996744) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 56628540203047) (lf 1135014320695902262) (lf 990883184466690086) (lf 56628540203047)) (node (lf 127008023109831) (lf 1135001672419278892) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 105014501244966) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 114356189265928) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476787339) (lf 3490127) (lf 108858899480588) (lf 11476787339)) (node (lf 1433647) (lf 963865983540641808) (lf 7453376419664914595896) (lf 1433647)) (node (lf 16175079633) (lf 1116994970222805044) (lf 16175079633) (lf 16175079633)) (node (lf 7584161873) (lf 936859779543466058) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237127) (lf 3473789) (lf 891794097059708948) (lf 1237127)) (node (lf 64324987297813) (lf 9297915703657241051164) (lf 936856481880997956) (lf 64324987297813)) (node (lf 48934106587207) (lf 8855446078252865290324) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 81365202731016) (lf 2039929) (lf 2039929))) (node (node (lf 1319063) (lf 819749701120606252) (lf 7453376408669798318116) (lf 1319063)) (node (lf 4094124077) (lf 9150368779262130241576) (lf 1098993765584797778) (lf 4094124077)) (node (lf 16980386013) (lf 7248535564) (lf 16980386013) (lf 16980386013)) (node (lf 1056891) (lf 936846584397053960) (lf 1056891) (lf 1056891))) (node (node (lf 8486322024707295297670) (lf 1117009268907638868) (lf 9002902914162754109482) (lf 8486322024707295297670)) (node (lf 7047012361) (lf 8855401020266358947884) (lf 7047012361) (lf 7047012361)) (node (lf 15369543845) (lf 122606955724842) (lf 15369543845) (lf 15369543845)) (node (lf 3391773) (lf 134148204068872) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 90166933094412) (lf 1204357)) (node (lf 1400875) (lf 756690501989793808) (lf 7674692309255023198258) (lf 1400875)) (node (lf 14698504331) (lf 6863008546213539004462) (lf 14698504331) (lf 14698504331)) (node (lf 1925227) (lf 882810542942093372) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 3293533) (lf 6936714443421567451156) (lf 13892706443)) (node (lf 7583686673) (lf 1080963973643681808) (lf 7305793462074738245692) (lf 7583686673)) (node (lf 133605361344659) (lf 1135030259721961524) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315699) (lf 114362027933776) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537361555) (lf 4496719888) (lf 1098959680724369428) (lf 10537361555)) (node (lf 135801968418967) (lf 981870486713958428) (lf 936857580050448454) (lf 135801968418967)) (node (lf 8120901717) (lf 12817891336) (lf 8120901717) (lf 8120901717)) (node (lf 140754200477880) (lf 891794094777597960) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 794657) (lf 963877534318641198) (lf 90167202086948) (lf 794657)) (node (lf 138551150198940) (lf 9150539916047970631720) (lf 138551150198940) (lf 138551150198940)) (node (lf 106390194929471084095537184) (lf 1004423673115541524) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 936852081955274760) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 882803388063301644) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 92362466721808) (lf 909824988512075826) (lf 8633913990596238000266)) (node (lf 100949364644900102929432590) (lf 9298086850338686091310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623630630956) (lf 945863686705791044) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10403094675) (lf 3228009) (lf 7305712375291212873748) (lf 10403094675)) (node (lf 92487031319405306755432466) (lf 963886874261880848) (lf 909830485801779260) (lf 92487031319405306755432466)) (node (lf 64327135158293) (lf 9298122885732774887482) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320661) (lf 122609640243282) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 51131384569869) (lf 136350381572112) (lf 7231925407792333471780) (lf 51131384569869)) (node (lf 136901614297257) (lf 8265123215508996046876) (lf 9002956974950468698186) (lf 136901614297257)) (node (lf 9224371956933029609626) (lf 114355585286152) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 936838887815544840) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274414891845003001860) (lf 136350381572148) (lf 909818391173873702) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 7822203208151649861676) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 105014367027236) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 108857557303304) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 936852081955274764) (lf 13355835527)) (node (lf 7315234829) (lf 954857684640038928) (lf 7305757431078695960632) (lf 7315234829)) (node (lf 7583965263) (lf 9298167915131978907694) (lf 7583965263) (lf 7583965263)) (node (lf 16040943823) (lf 909835989198389318) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295408787) (lf 3375481) (lf 846758099712180244) (lf 14295408787)) (node (lf 64325524299827) (lf 1117015860944044048) (lf 1098981670956924988) (lf 64325524299827)) (node (lf 117112149942421) (lf 9298140911126400680014) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 122610311299164) (lf 7986798647) (lf 7986798647))) (node (node (lf 990895282651873428) (lf 878301994170105896) (lf 7453331372673524531236) (lf 990895282651873428)) (node (lf 138001394393267) (lf 8264916056523206393896) (lf 990906274210873424) (lf 138001394393267)) (node (lf 123709890978005) (lf 107758515421196) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067245757) (lf 1098969576328445960) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88859811120685952352403462) (lf 1080966176089964602) (lf 7305739408983605051434) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 9150404810258172526636) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315726437) (lf 1099000915765919782) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 990907372917112840) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13624500363) (lf 3277139) (lf 114355115524108) (lf 13624500363)) (node (lf 131403384971431) (lf 1116988373152940048) (lf 9002902921859335503928) (lf 131403384971431)) (node (lf 63228026200147) (lf 1080977167783411764) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175186128) (lf 111063492919370) (lf 16175186128) (lf 16175186128))) (node (node (lf 14429642899) (lf 3383707) (lf 9002920916466635718676) (lf 14429642899)) (node (lf 93091568025196665124454420) (lf 6862963500321660567580) (lf 945863681135755332) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 9298239993616737894484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077753) (lf 97859890413576) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269911) (lf 954857689941966892) (lf 891802893421166628) (lf 1269911)) (node (lf 68723570860085) (lf 954855485616848936) (lf 1098999263142838360) (lf 68723570860085)) (node (lf 14832803997) (lf 1004396185324437524) (lf 14832803997) (lf 14832803997)) (node (lf 1007735) (lf 97863783038984) (lf 1007735) (lf 1007735))) (node (node (lf 2751782921) (lf 1080981565829988387) (lf 936842188229836842) (lf 2751782921)) (node (lf 7047159877) (lf 9298140892434703007788) (lf 7047159877) (lf 7047159877)) (node (lf 7986815079) (lf 122606955855914) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 828743699054886924) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 91265370996748) (lf 1204359)) (node (lf 90068884532266470469812234) (lf 819740897712504848) (lf 7305793456577180106802) (lf 90068884532266470469812234)) (node (lf 14832771275) (lf 8855256906177794457646) (lf 14832771275) (lf 14832771275)) (node (lf 7315742763) (lf 936852082962071612) (lf 7315742763) (lf 7315742763))) (node (node (lf 927837190347636870) (lf 3408225) (lf 738671708655091732) (lf 927837190347636870)) (node (lf 925741) (lf 963872580610506768) (lf 8117450201319434911804) (lf 925741)) (node (lf 8929206032956583854226) (lf 8265069186607118663734) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867123) (lf 114356457824336) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12550627475) (lf 102265520603152) (lf 747687704002871332) (lf 12550627475)) (node (lf 9076653869361651826838) (lf 1134992876326256668) (lf 9002947965552190685254) (lf 9076653869361651826838)) (node (lf 67626206978123) (lf 122605478772744) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 81369766199304) (lf 8389615707) (lf 8389615707))) (node (node (lf 303139) (lf 1080959575597105187) (lf 765703203097755686) (lf 303139)) (node (lf 1564847) (lf 8855419032465845207080) (lf 1564847) (lf 1564847)) (node (lf 141302345375905) (lf 81371108990996) (lf 141302345375905) (lf 141302345375905)) (node (lf 2105473) (lf 103361072824328) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 97863783038988) (lf 2483200005)) (node (lf 4094009387) (lf 954855485616750608) (lf 9002947954557074407474) (lf 4094009387)) (node (lf 114912858267791) (lf 8855392014166615818286) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788193594314358828) (lf 122608700555332) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 12013756563) (lf 3260781) (lf 801722104512135188) (lf 12013756563)) (node (lf 133602945163411) (lf 1117009263874179088) (lf 936852083834486844) (lf 133602945163411)) (node (lf 64327403610181) (lf 7896161339924160348238) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641205973) (lf 122610311200856) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85837127663781805736230924) (lf 878294296783290396) (lf 801730899531415588) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 9150593952646429409308) (lf 990902975675990090) (lf 1531963)) (node (lf 68725987057755) (lf 6376062984) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084829) (lf 1098968476816801800) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 125905424130181) (lf 138546787147828) (lf 8117504232420335550502) (lf 125905424130181)) (node (lf 15369674949) (lf 9150368781461153497132) (lf 15369674949) (lf 15369674949)) (node (lf 1876131) (lf 1004423674189283364) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 1098987168514752520) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 891803995751956615) (lf 3162443) (lf 1098981670956531724) (lf 891803995751956615)) (node (lf 59927477723149) (lf 1080958476085461008) (lf 846777892263657528) (lf 59927477723149)) (node (lf 62127843434513) (lf 954863182198259764) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 122608834773062) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295408773) (lf 3506553) (lf 7748515297854340235284) (lf 14295408773)) (node (lf 33538930286629) (lf 1135043453861691408) (lf 8117459212916736180292) (lf 33538930286629)) (node (lf 134705007206549) (lf 9150666037728258162766) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130775) (lf 12818677864) (lf 16712130775) (lf 16712130775))) (node (node (lf 270351) (lf 1080956277062393896) (lf 846766896878944292) (lf 270351)) (node (lf 138001260109979) (lf 783718697629237288) (lf 1098992666073170000) (lf 138001260109979)) (node (lf 14832853205) (lf 114355585286156) (lf 14832853205) (lf 14832853205)) (node (lf 141304224522429) (lf 891806189405683720) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 100616656707719) (lf 1008919577168183374) (lf 7674692304856976687146) (lf 100616656707719)) (node (lf 5973270597) (lf 8855364991469339918380) (lf 5973270597) (lf 5973270597)) (node (lf 7852630117) (lf 891817740988891178) (lf 7852630117) (lf 7852630117)) (node (lf 3260685) (lf 120952453791752) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9887652990688889487364) (lf 3359063) (lf 1098992666072973324) (lf 9887652990688889487364)) (node (lf 1071961176664260750) (lf 113254932578320) (lf 936849883469054008) (lf 1071961176664260750)) (node (lf 102158438020456222141603906) (lf 1117009263874179124) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 111063493050442) (lf 1990771) (lf 1990771))) (node (node (lf 12416376981) (lf 3506559) (lf 9002947938064399990804) (lf 12416376981)) (node (lf 30239992635415) (lf 8855211860285916020764) (lf 107759388000324) (lf 30239992635415)) (node (lf 999917328870719638) (lf 9150593984532266614870) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950943320) (lf 108856348868616) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237135) (lf 1008900885470511148) (lf 936838888352776228) (lf 1237135)) (node (lf 8389107765) (lf 1134999473396023336) (lf 120953527664732) (lf 8389107765)) (node (lf 1826911) (lf 1004410478975811604) (lf 1826911) (lf 1826911)) (node (lf 14093889000144529899614) (lf 891813885987192840) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 2751766537) (lf 1135024766928781398) (lf 93465736839210) (lf 2751766537)) (node (lf 5973352457) (lf 9150666019036560490540) (lf 5973352457) (lf 5973352457)) (node (lf 16040911015) (lf 860288695843356722) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 81369766199308) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548869) (lf 3260709) (lf 846766893925957644) (lf 548869)) (node (lf 7046766601) (lf 1135026965952036954) (lf 7305739413381651562546) (lf 7046766601)) (node (lf 12175256455500754599946) (lf 927837185984856110) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584161895) (lf 105015306551346) (lf 7584161895) (lf 7584161895))) (node (node (lf 3154255887) (lf 3359067) (lf 7248478220) (lf 3154255887)) (node (lf 3154485265) (lf 131948911951888) (lf 101162049798200) (lf 3154485265)) (node (lf 120410953392339) (lf 1135024762163740724) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 1098989367538212938) (lf 16577896691) (lf 16577896691))) (node (node (lf 12349259924) (lf 94568939094032) (lf 990873288056700948) (lf 12349259924)) (node (lf 11437512781245968597014) (lf 6862972507520915324956) (lf 107759388131396) (lf 11437512781245968597014)) (node (lf 5973401685) (lf 9298167939321234718810) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955257345633878072) (lf 134148203315208) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8191210140627507527822) (lf 1080971124496269356) (lf 9002956954059747770404) (lf 8191210140627507527822)) (node (lf 68723570745373) (lf 9150422822457658785832) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843423) (lf 1004417076045676564) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 990893079265738760) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335443) (lf 3326259) (lf 882798990016725004) (lf 1335443)) (node (lf 129205167038635) (lf 981870486713761808) (lf 9002893911361545863218) (lf 129205167038635)) (node (lf 14765605060) (lf 8264979110216524578862) (lf 14765605060) (lf 14765605060)) (node (lf 16846250155) (lf 891820491177246788) (lf 16846250155) (lf 16846250155))) (node (node (lf 82209907356971112272592904) (lf 3539297) (lf 747678908983590932) (lf 82209907356971112272592904)) (node (lf 11216124825265393434640) (lf 954876376337989648) (lf 7748524327043827548220) (lf 11216124825265393434640)) (node (lf 64327403610195) (lf 9150666024534118629430) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727329169461) (lf 115455096979538) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8043618171440365453450) (lf 117660831105040) (lf 7231889378995314442276) (lf 8043618171440365453450)) (node (lf 3825655849) (lf 8043708243428550230044) (lf 1098987168514900038) (lf 3825655849)) (node (lf 104576584825607806998102042) (lf 107758515421192) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599027) (lf 747687700647411720) (lf 16980599027) (lf 16980599027))) (node (node (lf 1368227) (lf 107214866432052) (lf 7674692302657953431590) (lf 1368227)) (node (lf 565315) (lf 9150666016837537234984) (lf 565315) (lf 565315)) (node (lf 1153045214564843680) (lf 1004410480049553444) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658034801) (lf 945863679390810120) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 101160975794188) (lf 13221798021)) (node (lf 59927477723179) (lf 1116985074618007568) (lf 97863783350322) (lf 59927477723179)) (node (lf 8781650092566125297862) (lf 8855401021365870575662) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927759) (lf 122608700686404) (lf 7449927759) (lf 7449927759))) (node (node (lf 29139004465171) (lf 3457393) (lf 828743701202665492) (lf 29139004465171)) (node (lf 1089973376418857106) (lf 1117010363385823248) (lf 103361073053756) (lf 1089973376418857106)) (node (lf 64327672045589) (lf 9298113889528636407886) (lf 64327672045589) (lf 64327672045589)) (node (lf 1117027414004498644) (lf 7248535640) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 121506840682645) (lf 963877533110681628) (lf 7674674287159932289060) (lf 121506840682645)) (node (lf 67623924949035) (lf 774711498374479912) (lf 8117513262709334491216) (lf 67623924949035)) (node (lf 68725987057749) (lf 14966128648) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 882796790993436680) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1026915284114751620) (lf 1008913531129298998) (lf 990883183661350950) (lf 1026915284114751620)) (node (lf 5839118407) (lf 1008900880973856812) (lf 5839118407) (lf 5839118407)) (node (lf 1990891) (lf 1099000915631702052) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 1098989367538040840) (lf 3252619) (lf 3252619)))) (node (node (node (lf 5033271307) (lf 3359055) (lf 1098986069003108364) (lf 5033271307)) (node (lf 12617883818) (lf 837765192095219728) (lf 882806689014251576) (lf 12617883818)) (node (lf 15101206735) (lf 981886979388424244) (lf 15101206735) (lf 15101206735)) (node (lf 7584194665) (lf 108864469827654) (lf 7584194665) (lf 7584194665))) (node (node (lf 5838659591) (lf 3391869) (lf 9002893894868871446548) (lf 5838659591)) (node (lf 33538661720085) (lf 8264898035527627112476) (lf 909834884116725828) (lf 33538661720085)) (node (lf 1098995421161226388) (lf 8265123246295321624660) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 134155384815720) (lf 16577781943) (lf 16577781943))) (node (node (lf 778263) (lf 878297596391964716) (lf 882795693897973796) (lf 778263)) (node (lf 9224227823600260169882) (lf 8043564134837543878696) (lf 990907373722501202) (lf 9224227823600260169882)) (node (lf 15101305045) (lf 12818645004) (lf 15101305045) (lf 15101305045)) (node (lf 1153060609606779068) (lf 828760191729549320) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8486322024707362447522) (lf 1008922877850550356) (lf 882798992701292586) (lf 8486322024707362447522)) (node (lf 5436399625) (lf 9150539918246993887276) (lf 5436399625) (lf 5436399625)) (node (lf 6778560549) (lf 936842187357421610) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 120953527566344) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 945846087204503564) (lf 77978150488493595035746308)) (node (lf 101166412513444) (lf 1135030264486920288) (lf 828760194950823986) (lf 101166412513444)) (node (lf 14698537163) (lf 1080959575597154350) (lf 14698537163) (lf 14698537163)) (node (lf 7584161833) (lf 122607492726834) (lf 7584161833) (lf 7584161833))) (node (node (lf 5301723143) (lf 3178845) (lf 7248609292) (lf 5301723143)) (node (lf 7583686697) (lf 963870381587218448) (lf 101162318364728) (lf 7583686697)) (node (lf 133604958691475) (lf 1135026961187029044) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880275) (lf 114355585351760) (lf 16577880275) (lf 16577880275))) (node (node (lf 3959660571) (lf 107214061027344) (lf 990873289130475540) (lf 3959660571)) (node (lf 101717107859607) (lf 9297942725255005323292) (lf 8117477228414757322822) (lf 101717107859607)) (node (lf 8120901719) (lf 9298240000213807661152) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315284664) (lf 828743699054886920) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6509830173) (lf 878301994572759086) (lf 1098968476817227812) (lf 6509830173)) (node (lf 139100905906333) (lf 7896161319033439420456) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843297) (lf 81370236518420) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 882808885621522440) (lf 2056383) (lf 2056383)))) (node (node (node (lf 872488965) (lf 3359031) (lf 93465736462348) (lf 872488965)) (node (lf 6862972516324592599178) (lf 1134992876326060048) (lf 891810589734125618) (lf 6862972516324592599178)) (node (lf 43435743043599) (lf 7822347324439237607470) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792478765) (lf 1004413780731969604) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3422773267) (lf 3309923) (lf 765693306419363860) (lf 3422773267)) (node (lf 32439284424723) (lf 1080977167783411728) (lf 9002902924058358759484) (lf 32439284424723)) (node (lf 51132995624981) (lf 8265096210403906191418) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676543674628493180980) (lf 115461539561554) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 33537050976269) (lf 123158389325840) (lf 765702102512386084) (lf 33537050976269)) (node (lf 66524279119913) (lf 8855392004271011168284) (lf 936859779073704010) (lf 66524279119913)) (node (lf 9224371956933029675210) (lf 111057050353672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 846766893925957640) (lf 16846315739) (lf 16846315739))) (node (node (lf 88253503491431971867082756) (lf 131948911951907) (lf 9002857875967457067046) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 6715398563727063498796) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 936838888822538276) (lf 876647) (lf 876647)) (node (lf 1056881) (lf 107759387836424) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 882808885621522444) (lf 2617368583)) (node (lf 7315234853) (lf 819749693805658128) (lf 1098976173398753330) (lf 7315234853)) (node (lf 8781650092016033906830) (lf 8855419035764380090414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 1098986074036666436) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981059645083369476) (lf 3277173) (lf 7453331363877431509012) (lf 10182981059645083369476)) (node (lf 64325255864371) (lf 1117012562409111568) (lf 990895279363031100) (lf 64325255864371)) (node (lf 134705007206611) (lf 9298122896727891165262) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147495) (lf 134155384815704) (lf 8121147495) (lf 8121147495))) (node (node (lf 990879889489084564) (lf 1116999920441557020) (lf 9002839860469435924516) (lf 990879889489084564)) (node (lf 11585104750433446215706) (lf 7822194198753371848744) (lf 114356189331536) (lf 11585104750433446215706)) (node (lf 12839492374438441861204) (lf 134155384815624) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852565098911132447113276) (lf 990883183660941320) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811120685952419553314) (lf 954870335869190202) (lf 91266713714726) (lf 88859811120685952419553314)) (node (lf 127008023044231) (lf 6863008545114027376684) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990819) (lf 122606687289382) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 114356457701384) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13624270987) (lf 3539279) (lf 1098987168514752524) (lf 13624270987)) (node (lf 3154468903) (lf 981880382318559248) (lf 7674737348549831868472) (lf 3154468903)) (node (lf 131956429430990) (lf 1135009369000722484) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225898279995991999184976) (lf 1004417079669555274) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1499287) (lf 3506557) (lf 9002902902068126203924) (lf 1499287)) (node (lf 93089501971846011145191444) (lf 6420241642551826022428) (lf 945863679793578052) (lf 93089501971846011145191444)) (node (lf 65426915254355) (lf 9150593983432754987092) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440393785) (lf 90162369495048) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319055) (lf 837764099630121004) (lf 7674737337554715590692) (lf 1319055)) (node (lf 4094124061) (lf 9297942731852075089960) (lf 1098993765584830546) (lf 4094124061)) (node (lf 15101304989) (lf 134148203995148) (lf 15101304989) (lf 15101304989)) (node (lf 1056887) (lf 945853783786012680) (lf 1056887) (lf 1056887))) (node (node (lf 1384489) (lf 1135023667417153620) (lf 909820590197129258) (lf 1384489)) (node (lf 5973352517) (lf 9150548925446248644652) (lf 5973352517) (lf 5973352517)) (node (lf 134155788124324) (lf 990885382885965866) (lf 134155788124324) (lf 134155788124324)) (node (lf 3440925) (lf 134148204101640) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 90167201529868) (lf 1335429)) (node (lf 32438747504683) (lf 774704900767711248) (lf 846774592386596914) (lf 32438747504683)) (node (lf 15772246155) (lf 7822239238048180518958) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 882808887433527356) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222791) (lf 3342685) (lf 7231862348601457147924) (lf 11745222791)) (node (lf 368681) (lf 1116992771199516688) (lf 7674728343549600366652) (lf 368681)) (node (lf 8929206034056162730178) (lf 1117024657037197364) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16309182643) (lf 114356189388880) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361547) (lf 13086654480) (lf 6936723459416915230756) (lf 10537361547)) (node (lf 7010591510958326464662) (lf 1008892084880834588) (lf 8117504250012521594950) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 6375440392) (lf 8120967257) (lf 8120967257)) (node (lf 140754200461496) (lf 909808493555515400) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1319069) (lf 1008901980485435427) (lf 1098968476817358884) (lf 1319069)) (node (lf 138551150084252) (lf 8265105207707556298792) (lf 138551150084252) (lf 138551150084252)) (node (lf 106390194929471084095471648) (lf 105013293416468) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958111) (lf 945859281344233480) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 891810587452260364) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 819747494782369808) (lf 7748569357542543196210) (lf 8633913991695749628042)) (node (lf 114912858300615) (lf 7896161322331974303790) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429734148749317144620) (lf 945863680263340100) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12013707411) (lf 3178861) (lf 7674647256766074994708) (lf 12013707411)) (node (lf 92487031319406406267060242) (lf 981901273039798288) (lf 7748569363040101335100) (lf 92487031319406406267060242)) (node (lf 51133264076869) (lf 8855419042361449857082) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104664576213) (lf 1099000918718709842) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85837127663781805736280084) (lf 136352529055760) (lf 7305712384087305895972) (lf 85837127663781805736280084)) (node (lf 16711622839) (lf 8855419025868775440412) (lf 990902974870650954) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 122609505796104) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 90165859352584) (lf 16846119099) (lf 16846119099))) (node (node (lf 88255274414894044026257412) (lf 136347495456820) (lf 909818391442309158) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 7895990184446622285868) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 90166329540644) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 990900775847247880) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 103359999082508) (lf 11208417415)) (node (lf 33538124849165) (lf 963864884028997648) (lf 7674692312553558081592) (lf 33538124849165)) (node (lf 5436465169) (lf 9150666020136072118318) (lf 5436465169) (lf 5436465169)) (node (lf 16040943791) (lf 1004413780866187334) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525670547) (lf 3408249) (lf 846758100785922068) (lf 117108525670547)) (node (lf 29140480991253) (lf 1135030259721961488) (lf 7674737355146901635140) (lf 29140480991253)) (node (lf 134704470319253) (lf 8855446074954330406990) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 120953527591004) (lf 7986667575) (lf 7986667575))) (node (node (lf 990895282853224596) (lf 963877533915988008) (lf 7674692301558441803812) (lf 990895282853224596)) (node (lf 103916399583387) (lf 8855211866882985787432) (lf 990906274479308880) (lf 103916399583387)) (node (lf 15101305051) (lf 108864469516300) (lf 15101305051) (lf 15101305051)) (node (lf 139105067049149) (lf 828755793682972680) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 100617059377319) (lf 1116999922454822970) (lf 828755795830571050) (lf 100617059377319)) (node (lf 1035945575395639430) (lf 8855274919476792344620) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 882810541734133802) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 115455700910088) (lf 3178765) (lf 3178765)))) (node (node (node (lf 909820593553129611) (lf 3293523) (lf 990906273405468684) (lf 909820593553129611)) (node (lf 131403384938639) (lf 1135002771930857488) (lf 909828285704781880) (lf 131403384938639)) (node (lf 50033483997203) (lf 1117005965339246644) (lf 50033483997203) (lf 50033483997203)) (node (lf 140753663541456) (lf 111057050468426) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12282159239) (lf 3408255) (lf 936830092259754004) (lf 12282159239)) (node (lf 93091568025198314593222676) (lf 7822194192156302082076) (lf 9002956971651933814852) (lf 93091568025198314593222676)) (node (lf 103367511432038939215052822) (lf 8265123247394833252438) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528305946681) (lf 101158827950088) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269903) (lf 954870334929666092) (lf 9002902910864219226148) (lf 1269903)) (node (lf 68723570860061) (lf 1008898681950601256) (lf 7248609368) (lf 68723570860061)) (node (lf 139103053717661) (lf 801722103908155412) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007727) (lf 1098976173398310920) (lf 1007727) (lf 1007727))) (node (node (lf 7046766631) (lf 1080981569252753494) (lf 9002956957358282653738) (lf 7046766631)) (node (lf 5973254153) (lf 8855446056262632734764) (lf 5973254153) (lf 5973254153)) (node (lf 7047274567) (lf 105014769844266) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 846758097832804364) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 91266444738572) (lf 1335431)) (node (lf 102816082665643) (lf 837755296490422288) (lf 7748515314347014651954) (lf 102816082665643)) (node (lf 14832722117) (lf 9150404811357684154414) (lf 14832722117) (lf 14832722117)) (node (lf 7181262891) (lf 105015977639996) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140957193) (lf 3440993) (lf 8117306064141126238228) (lf 1140957193)) (node (lf 335889) (lf 1008908577555300368) (lf 882808888037507132) (lf 335889)) (node (lf 8929206034056095482002) (lf 8855392018564662329398) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159701) (lf 122609506025552) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14698111123) (lf 113260637044752) (lf 747687705076613156) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 8264979100320919928860) (lf 8117513257211776352326) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 105014366601224) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615675) (lf 990873288056143880) (lf 8389615675) (lf 8389615675))) (node (node (lf 319523) (lf 1080959575597277230) (lf 765703203366191142) (lf 319523)) (node (lf 499769) (lf 9150566937645734903848) (lf 499769) (lf 499769)) (node (lf 1153045214564942032) (lf 122605479493652) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8658067577) (lf 103361341259784) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 846777889042399244) (lf 4630683653)) (node (lf 3020251149) (lf 963862685005709328) (lf 945853785262669874) (lf 3020251149)) (node (lf 131405666967695) (lf 9150539919346505515054) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 990899676537126980) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 3309933) (lf 801722104780570644) (lf 14161240211)) (node (lf 133603213598867) (lf 1135023662652096528) (lf 9002947960054632546364) (lf 133603213598867)) (node (lf 48933972254741) (lf 8043735292514105196622) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461525) (lf 12818645080) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 103914386186389) (lf 774708756574732316) (lf 801730900605157412) (lf 103914386186389)) (node (lf 33539064487979) (lf 9298167905236374257692) (lf 111057923014730) (lf 33539064487979)) (node (lf 53332555816989) (lf 120952655151112) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558109) (lf 765703198936973320) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 774711505958748292) (lf 138551552344116) (lf 936839988938145830) (lf 774711505958748292)) (node (lf 14295801989) (lf 9297942734051098345516) (lf 14295801989) (lf 14295801989)) (node (lf 1925351) (lf 105014367158308) (lf 1925351) (lf 1925351)) (node (lf 1157563659344281824) (lf 111056580591624) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1140924423) (lf 3244363) (lf 891820483057057804) (lf 1140924423)) (node (lf 103915460059301) (lf 1116987273641295888) (lf 9002857885863061717048) (lf 103915460059301)) (node (lf 7584096337) (lf 1080963973643681844) (lf 7584096337) (lf 7584096337)) (node (lf 8855513644349823500462) (lf 990900776048754758) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525670533) (lf 3539321) (lf 882786896731209748) (lf 117108525670533)) (node (lf 64325524332597) (lf 6346436651858344083484) (lf 891820485338775620) (lf 64325524332597)) (node (lf 134704470204565) (lf 8043744303011894837332) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 7248609375) (lf 16712130743) (lf 16712130743))) (node (node (lf 778273) (lf 1116985074618007587) (lf 846766897147379748) (lf 778273)) (node (lf 7010609527555859234970) (lf 6862972514117985091624) (lf 1098992666073202768) (lf 7010609527555859234970)) (node (lf 139103053766869) (lf 12818513932) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664395965) (lf 909820588183601160) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 127005875314855) (lf 1008919579315667022) (lf 846770195682263082) (lf 127005875314855)) (node (lf 7047012421) (lf 7896161321232462676012) (lf 7047012421) (lf 7047012421)) (node (lf 7315693637) (lf 1004411579963850794) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 6980042760) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9887652997286160605194) (lf 3424599) (lf 115455700910092) (lf 9887652997286160605194)) (node (lf 1071961176664227982) (lf 116553870114832) (lf 936849884542795832) (lf 1071961176664227982)) (node (lf 102157552558725185994768402) (lf 1135023662652096564) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679251) (lf 111057654505546) (lf 7852679251) (lf 7852679251))) (node (node (lf 12416458901) (lf 3539327) (lf 945837291514511380) (lf 12416458901)) (node (lf 65424633258023) (lf 9150359765465805717532) (lf 1098986069003272260) (lf 65424633258023)) (node (lf 1108007568553951382) (lf 9298167937122211463254) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 5905678344) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1564823) (lf 1008913530458210348) (lf 936838889426518052) (lf 1564823)) (node (lf 4094009373) (lf 7822239234749645635624) (lf 1098999263142936668) (lf 4094009373)) (node (lf 794719) (lf 891794096455729172) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 909828284765110280) (lf 2105595) (lf 2105595))) (node (node (lf 7046766629) (lf 1008926176385433690) (lf 990885383489945642) (lf 7046766629)) (node (lf 7047094281) (lf 9298239971626505338924) (lf 7047094281) (lf 7047094281)) (node (lf 16577781959) (lf 882810542271004722) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 81370839941132) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 882795691481792524) (lf 90119)) (node (lf 101716168335525) (lf 1080987066810892384) (lf 7674674294856513683506) (lf 101716168335525)) (node (lf 12175328513094792527882) (lf 954858784151732270) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121032805) (lf 97862910935090) (lf 8121032805) (lf 8121032805))) (node (node (lf 5301739535) (lf 3391835) (lf 134148203937804) (lf 5301739535)) (node (lf 7583686701) (lf 136347495333904) (lf 101162318233656) (lf 7583686701)) (node (lf 133605092925651) (lf 1008926169741606964) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 1099000918181838922) (lf 16846332147) (lf 16846332147))) (node (node (lf 12349341846) (lf 107213926793232) (lf 81370840498196) (lf 12349341846)) (node (lf 101717107957927) (lf 8264925057125391384604) (lf 1098986069003403332) (lf 101717107957927)) (node (lf 66526426882133) (lf 9298239996915272777818) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775554745) (lf 738671705165299720) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1318945) (lf 1135001675037114412) (lf 990882084149723172) (lf 1318945)) (node (lf 103916399599773) (lf 8265069178910537269288) (lf 103916399599773) (lf 103916399599773)) (node (lf 1827035) (lf 945837291984273428) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 101162049536008) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3391797) (lf 891806189405683724) (lf 1597587)) (node (lf 102816082649227) (lf 1008892084880637968) (lf 7674737345251296985138) (lf 102816082649227)) (node (lf 14765654212) (lf 8855274920576303972398) (lf 14765654212) (lf 14765654212)) (node (lf 15772246187) (lf 1004411581708681284) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 3162467) (lf 747678909252026388) (lf 1204243)) (node (lf 1466419) (lf 963883575726948368) (lf 8117459208518689669180) (lf 1466419)) (node (lf 48933972369429) (lf 9298276005921082507318) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187077582389332) (lf 122609640079442) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1286173) (lf 119857706909712) (lf 7305676355290286866468) (lf 1286173)) (node (lf 8120639543) (lf 8265069172313467502620) (lf 990900776652734534) (lf 8120639543)) (node (lf 138003542139091) (lf 108864469516296) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 765702099425329160) (lf 16980599019) (lf 16980599019))) (node (node (lf 1400995) (lf 116561319460916) (lf 8117414160427787976742) (lf 1400995)) (node (lf 581699) (lf 9298239969427482083368) (lf 581699) (lf 581699)) (node (lf 843877) (lf 891817740586237988) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 107758045659144) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3440961) (lf 101162049536012) (lf 1105927)) (node (lf 59926403964941) (lf 1134999473395925008) (lf 1098976173398622258) (lf 59926403964941)) (node (lf 8191291231262545068174) (lf 9150548926545760272430) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927727) (lf 107764958199876) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801187861) (lf 3482023) (lf 828743702276407316) (lf 46732801187861)) (node (lf 8929061901273685835922) (lf 1135024762163740688) (lf 103361341489212) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 8043744299713359953998) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980628) (lf 14966161496) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 121508719763613) (lf 981891931620196380) (lf 828752497295687716) (lf 121508719763613)) (node (lf 11584825526706189451290) (lf 6715389554328785485864) (lf 945870277937086544) (lf 11584825526706189451290)) (node (lf 53332555767837) (lf 12818677768) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419772) (lf 909818389160312840) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1368103) (lf 1080963977066709046) (lf 91266445148198) (lf 1368103)) (node (lf 47834057990151) (lf 1080958476085526572) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925315) (lf 1004410480183771174) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 114355115524104) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033385995) (lf 3440975) (lf 108857557303308) (lf 5033385995)) (node (lf 103365704237220) (lf 927837185984806928) (lf 882806689282687032) (lf 103365704237220)) (node (lf 16174948559) (lf 1008908577555300404) (lf 16174948559) (lf 16174948559)) (node (lf 8657969261) (lf 122608834936902) (lf 8657969261) (lf 8657969261))) (node (node (lf 5838921751) (lf 3416479) (lf 7453376399873705295892) (lf 5838921751)) (node (lf 64325524299813) (lf 8855193845887406506012) (lf 936856480538820676) (lf 64325524299813)) (node (lf 1098999269653250196) (lf 8855419056655101018196) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577650871) (lf 134148204101727) (lf 16577650871) (lf 16577650871))) (node (node (lf 10551960966120767406094) (lf 94568939159596) (lf 882795694166409252) (lf 10551960966120767406094)) (node (lf 1548349) (lf 8264925063722461151272) (lf 9003002015344788996178) (lf 1548349)) (node (lf 139103322218709) (lf 6980100108) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548161054572732) (lf 882803388063301640) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8486285992611741450374) (lf 1080980466318344227) (lf 891806191687614506) (lf 8486285992611741450374)) (node (lf 7047159879) (lf 9298113870836938735660) (lf 7047159879) (lf 7047159879)) (node (lf 16443547845) (lf 1004417077522071594) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 1098999263142838280) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 90165859352588) (lf 1106053)) (node (lf 12349415590) (lf 1117024657037197347) (lf 828760195219259442) (lf 12349415590)) (node (lf 15772278987) (lf 1116988373152989230) (lf 15772278987) (lf 15772278987)) (node (lf 8121032745) (lf 122607895248952) (lf 8121032745) (lf 8121032745))) (node (node (lf 5301985295) (lf 3244381) (lf 134148204068876) (lf 5301985295)) (node (lf 385041) (lf 981884780365135888) (lf 1098979471933636664) (lf 385041)) (node (lf 133605361377491) (lf 1080987063388209204) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 990906273606893648) (lf 16577880243) (lf 16577880243))) (node (node (lf 6107144219) (lf 3489947664) (lf 81371109064724) (lf 6107144219)) (node (lf 135802102669479) (lf 837755296490618908) (lf 909835983359918150) (lf 135802102669479)) (node (lf 6510288981) (lf 9298276029010826690656) (lf 6510288981) (lf 6510288981)) (node (lf 1153058410315284664) (lf 846758097832804360) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 270353) (lf 837765199141748782) (lf 990882084955062308) (lf 270353)) (node (lf 103916332482716) (lf 8265096200508301541416) (lf 103916332482716) (lf 103916332482716)) (node (lf 53332555800657) (lf 122605479329812) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023663) (lf 891816085010481160) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3408183) (lf 828760191729549324) (lf 1409359877)) (node (lf 8633913991695816810658) (lf 774711497837576208) (lf 9002902918560800620594) (lf 8633913991695816810658)) (node (lf 100948774286038799349235726) (lf 8265069182209072152622) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930661) (lf 936856481008582724) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5570453523) (lf 3342691) (lf 765693307761541140) (lf 5570453523)) (node (lf 63225878470707) (lf 1117005965339246608) (lf 7748542341442337062972) (lf 63225878470707)) (node (lf 64327135158341) (lf 8855392020763685584954) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187076642734132) (lf 122609640210514) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 51129237020685) (lf 131952334995472) (lf 765702103586127908) (lf 51129237020685)) (node (lf 8120639529) (lf 9298113862040845713436) (lf 936859780147445834) (lf 8120639529)) (node (lf 8191345281055680184474) (lf 122609103093768) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 882795691481792520) (lf 16846315707) (lf 16846315707))) (node (node (lf 88255274414894044227608610) (lf 131948912074804) (lf 882796793409601574) (lf 88255274414894044227608610)) (node (lf 1630403) (lf 6862972516317008347180) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 1004417077119418404) (lf 942187) (lf 942187)) (node (lf 1056865) (lf 1098986069003108360) (lf 1056865) (lf 1056865)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 891816085010481164) (lf 2617434119)) (node (lf 4094009357) (lf 837764092583575568) (lf 1098976173398786098) (lf 4094009357)) (node (lf 1712209) (lf 8855446057362144362542) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 1098986069003329604) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980840616371454885892) (lf 3309941) (lf 7674692292762348781588) (lf 83418980840616371454885892)) (node (lf 33538661834789) (lf 1135026961187029008) (lf 103361341620284) (lf 33538661834789)) (node (lf 121510330785941) (lf 8265123242996786741326) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 120959097700444) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117414157133615939732) (lf 1135014318951071772) (lf 7231970443788607258660) (lf 8117414157133615939732)) (node (lf 103916399648939) (lf 7895981175048344272936) (lf 114356457766992) (lf 103916399648939)) (node (lf 12839366271999406669852) (lf 105014769303564) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792886373586534460) (lf 91266444738568) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88859811084653856798556166) (lf 963877535123947578) (lf 1098969576328986662) (lf 88859811084653856798556166)) (node (lf 1035945575865442498) (lf 7822239236948668891180) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8929278100447367282850) (lf 1004423674323501094) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 1098992666072973320) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476885643) (lf 3162451) (lf 111057654333452) (lf 11476885643)) (node (lf 11142328842320922066958) (lf 1008901980485435408) (lf 891813887195267128) (lf 11142328842320922066958)) (node (lf 1728595) (lf 981897974504865844) (lf 1728595) (lf 1728595)) (node (lf 140753663541456) (lf 945866978798223434) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1761431) (lf 3539325) (lf 7748542319452104507412) (lf 1761431)) (node (lf 93091568025198314593337380) (lf 774704901304713244) (lf 8117513256112264724548) (lf 93091568025198314593337380)) (node (lf 48934106587159) (lf 9298167936022699835476) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440295513) (lf 91262015340552) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1564833) (lf 878304193461829676) (lf 891802892078989348) (lf 1564833)) (node (lf 8389107771) (lf 819747494782468136) (lf 120953259130968) (lf 8389107771)) (node (lf 139103322218653) (lf 738671709124853780) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056879) (lf 97862440861704) (lf 1056879) (lf 1056879))) (node (node (lf 2751782949) (lf 981902379597906006) (lf 936842186887659562) (lf 2751782949)) (node (lf 7047094341) (lf 8265123224305089069100) (lf 7047094341) (lf 7047094341)) (node (lf 1892455) (lf 1004423674591936554) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 738671705165299724) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 846767993437601804) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 783712100156669968) (lf 8117414167024857743410) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 7896026214343152943150) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255283307) (lf 909830485197799484) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892706439) (lf 3318163) (lf 7305649324896429572116) (lf 13892706439)) (node (lf 3020234769) (lf 1135007169977434128) (lf 7748515319844572790844) (lf 3020234769)) (node (lf 8043744303020015894674) (lf 1135039055815114804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056519836713138) (lf 122609505992784) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550643867) (lf 100066497314832) (lf 7231871364596804927524) (lf 12550643867)) (node (lf 9076653869361651925158) (lf 1080949679992504348) (lf 936857581124190278) (lf 9076653869361651925158)) (node (lf 1794139) (lf 14965374984) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 936830091722391560) (lf 2056315) (lf 2056315))) (node (node (lf 15100813469) (lf 1008901980485607470) (lf 1098968476817391652) (lf 15100813469)) (node (lf 1564859) (lf 8855401018067335692328) (lf 1564859) (lf 1564859)) (node (lf 106390194929471083827036192) (lf 81370840555540) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1958079) (lf 103359999082504) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 97862440861708) (lf 2483134469)) (node (lf 1417261) (lf 837761893560287248) (lf 936846584934170674) (lf 1417261)) (node (lf 131405666967755) (lf 8043735274921919152174) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314407980) (lf 1004418178778546244) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161191059) (lf 3195245) (lf 7748434233061047418900) (lf 14161191059)) (node (lf 102816619585683) (lf 1008922871206674448) (lf 936852082492309564) (lf 102816619585683)) (node (lf 64327672078421) (lf 9298167921729048674362) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104933028069) (lf 120959097602136) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663781805736280076) (lf 138549404860432) (lf 7674647265562168016932) (lf 85837127663781805736280076)) (node (lf 16711622825) (lf 9150566931048665137180) (lf 111057654448202) (lf 16711622825)) (node (lf 1810525) (lf 122609640030216) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 90166933094408) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 95119098552453) (lf 136352529055796) (lf 7748569350945473429542) (lf 95119098552453)) (node (lf 6778691653) (lf 8264925065921484406828) (lf 6778691653) (lf 6778691653)) (node (lf 1990885) (lf 122606553071652) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 108858631045128) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 103361072824332) (lf 13355901063)) (node (lf 59927477723173) (lf 981879282806915088) (lf 846777890921480248) (lf 59927477723173)) (node (lf 62128917192783) (lf 9298239972726016966702) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 1004417079401119814) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537312389) (lf 3424633) (lf 846758101054357524) (lf 10537312389)) (node (lf 64324987412517) (lf 1117024657037197328) (lf 7748524331441874059332) (lf 64324987412517)) (node (lf 134705007206597) (lf 9150593980134220103758) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130803) (lf 122610311331932) (lf 16712130803) (lf 16712130803))) (node (node (lf 270363) (lf 1080956277062172707) (lf 846766895805202468) (lf 270363)) (node (lf 138001394393259) (lf 9150359772062875484200) (lf 9003002014245277368400) (lf 138001394393259)) (node (lf 139103322218715) (lf 111063492804620) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 846770192460890120) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 96218610196615) (lf 954876383787122766) (lf 828755797172748330) (lf 96218610196615)) (node (lf 8486466157489704943750) (lf 9297996777246626889772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 882798991828877354) (lf 7047258181) (lf 7047258181)) (node (lf 3195149) (lf 115455969345544) (lf 3195149) (lf 3195149)))) (node (node (node (lf 15944059559941) (lf 3342675) (lf 114356189265932) (lf 15944059559941)) (node (lf 855780147877691534) (lf 100059182432272) (lf 9002920936257845018680) (lf 855780147877691534)) (node (lf 63228026216531) (lf 1135020364117164084) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541456) (lf 122609103208522) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14429642887) (lf 3441023) (lf 936830093333495828) (lf 14429642887)) (node (lf 1499191) (lf 8043555121041219354652) (lf 990899676335767620) (lf 1499191)) (node (lf 135804116164807) (lf 9150566962934502342742) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621024345) (lf 103358119641096) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1564827) (lf 963864889196724268) (lf 909817291662245924) (lf 1564827)) (node (lf 4094074925) (lf 1080956277062271016) (lf 134148204068952) (lf 4094074925)) (node (lf 16980353181) (lf 882810540257738772) (lf 16980353181) (lf 16980353181)) (node (lf 1007711) (lf 846777889042399240) (lf 1007711) (lf 1007711))) (node (node (lf 57727112241161) (lf 1080981571400237142) (lf 990885382684606506) (lf 57727112241161)) (node (lf 7046995977) (lf 9150593961442522431532) (lf 7046995977) (lf 7046995977)) (node (lf 7047274535) (lf 122606955888682) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 891794094777597964) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 91266713174028) (lf 1597575)) (node (lf 96218878664843) (lf 927827290380009488) (lf 882803389405626418) (lf 96218878664843)) (node (lf 14832771269) (lf 9297978763947629002798) (lf 14832771269) (lf 14832771269)) (node (lf 16040943819) (lf 103360469073980) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 3473761) (lf 738671709728833556) (lf 44531361882121)) (node (lf 925737) (lf 1080966172666970128) (lf 882808888305942588) (lf 925737)) (node (lf 1744981) (lf 8265105215404137693238) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 1098992666073096272) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12550627467) (lf 116559171977232) (lf 747687705345048612) (lf 12550627467)) (node (lf 1515577) (lf 8855274910680699322396) (lf 990900775847395398) (lf 1515577)) (node (lf 67626072629275) (lf 122606552645640) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255332443) (lf 81370839941128) (lf 8255332443) (lf 8255332443))) (node (node (lf 352291) (lf 1080971124630487086) (lf 6936777503711955402790) (lf 352291)) (node (lf 499745) (lf 8855446054063609479208) (lf 499745) (lf 499745)) (node (lf 1013431976714698912) (lf 1004396186398179364) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658067569) (lf 1098981670956531720) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 882806686598234124) (lf 4630814725)) (node (lf 7315234859) (lf 981877083783626768) (lf 9002956961756329164850) (lf 7315234859)) (node (lf 131405532717255) (lf 9298113871936450363438) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 1004423676336767044) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161436819) (lf 3342701) (lf 7231952420594004721684) (lf 14161436819)) (node (lf 837769598262853778) (lf 981902372551442448) (lf 945859282820808764) (lf 837769598262853778)) (node (lf 64327403610133) (lf 8265096221399022469198) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298276040563618513108) (lf 6980100184) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121506572230805) (lf 878296495806578716) (lf 801730900873592868) (lf 121506572230805)) (node (lf 33539064487963) (lf 9298239962830412316700) (lf 1098989367538286666) (lf 33539064487963)) (node (lf 68725718605909) (lf 122610311200776) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 801731996492808200) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1026915284316102818) (lf 954870335600754742) (lf 936839989206581286) (lf 1026915284316102818)) (node (lf 125908377182341) (lf 819749693805723692) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990887) (lf 90166933577764) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 990902974870536200) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061023700435124228) (lf 3260747) (lf 107758045659148) (lf 9740061023700435124228)) (node (lf 103365704237220) (lf 1135001672419213328) (lf 7305793459875714990136) (lf 103365704237220)) (node (lf 6510223377) (lf 1116992771199516724) (lf 6510223377) (lf 6510223377)) (node (lf 1974385) (lf 1004423676470984774) (lf 1974385) (lf 1974385))) (node (node (lf 954848892909928580) (lf 3187075) (lf 8117450179329202356244) (lf 954848892909928580)) (node (lf 31339638464533) (lf 6420223628153316507676) (lf 891820485607211076) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 8265105231896812109908) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880279) (lf 14966161512) (lf 16577880279) (lf 16577880279))) (node (node (lf 221207) (lf 1116985077504344104) (lf 7305793448880598712356) (lf 221207)) (node (lf 9224227824150620029098) (lf 7600842277067709333544) (lf 990907372917162066) (lf 9224227824150620029098)) (node (lf 121510733455517) (lf 6376062988) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153060609606975708) (lf 936842186350477320) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 100617059360903) (lf 1080977171206242382) (lf 9002857878166480322602) (lf 100617059360903)) (node (lf 4765294601) (lf 8043735273822407524396) (lf 4765294601) (lf 4765294601)) (node (lf 7315693605) (lf 909820589593149482) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 7248478216) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9887652997285959254020) (lf 3473751) (lf 1098993765584617484) (lf 9887652997285959254020)) (node (lf 8781505959233624260750) (lf 117653515960336) (lf 936849884811231288) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 1008923970718318644) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 122609103339594) (lf 7852679219) (lf 7852679219))) (node (node (lf 101165808402580) (lf 123158389325859) (lf 8117513229723985657876) (lf 101165808402580)) (node (lf 11437233557518980268054) (lf 9297933718055750565916) (lf 990899677141106756) (lf 11437233557518980268054)) (node (lf 1108007568553853078) (lf 9298276023513268551766) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950812216) (lf 120952453169160) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1826967) (lf 1080958476085461027) (lf 936838889694953508) (lf 1826967)) (node (lf 8389107757) (lf 8855256902879259574312) (lf 134148204101736) (lf 8389107757)) (node (lf 778331) (lf 909808494965243924) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 936849882931986440) (lf 2105591) (lf 2105591))) (node (node (lf 57727112224777) (lf 1080983768276009050) (lf 93465736970282) (lf 57727112224777)) (node (lf 7047159817) (lf 9298276000423524368428) (lf 7047159817) (lf 7047159817)) (node (lf 16577781927) (lf 1004410480989077554) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 81371108376588) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p36403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x70aa59c857119d52c63f288cea95f0144a5581e6a95b016430083d6a95702540488028a9530e6436e80ed0631529e2be87af0b255296a5284a5097e12ec86d54a5a94a12cc25790dca94b43f426392ec89330ecc24c54a383160db40868134a9231e9c2888547292252860c688a5026a1fc642687f0a93f527c517829b1485527e14c82a316a95276088872308e21482a4dc72b06bd165e2be8596a93314442838b94a92f193432585cea92b0e640768314a927227446bc8d911ad52462be818d0a8e164aa47cf9b1e0204b478f4eeba91e524409881331dd5524678e812d1dfd523e7878ef7025e3e620e0c5eb0381523687292fd094e4bd2a45c77f0f0e1d7a24cc695093152261d983ad09c9521e3d98760893302fc24c53f58f664fd4a3c85cea90b0ec431385ce86c30e5c1b0548382d252060b980fe9037210440d547f816e126aa3ecdbb1b6212846db547b8f021d9224ac5870b121252a3cc5ff0bf61e62158c1a1056151de1d980b7093151d63958360a7eb1ecc9fa5473876612623e9c8970fa551c6076831a86c70e5c1b1546f872e1cac1b1546d822e0542a35c62700e608caa34c79d0d421d2213ec39b04f907160d185e90389519ea2e9460a04708ec811823f20b108ee128823b20594e9e12793a6842f067c0318216a8cb09e4a31c6590caa173aa30c19f00c6086a96cd46125f20fac96c4813848e204aa30c3f707be4c82a2fc417086e109aa2ed3c50fa9516e05080a31de951663c3877d0e25515e10281f3203951567a881f51fd1514e3cf8748a8a303bc27e544f872e1a1c3458364a89b00e4a22544b82d205cc0805449833e01a410d54478d861a2427054458bba0ee2409c5dd0c360e940cf80630072086c40983b890af225c42b544382d205cc08354418bd601140e1543f8bd21b023f2c8970fc91f9e42087e6838301140e04fd3832e1e2c3be84650ada168a7d4cfd31fce12bc7d4543d8b7a16fc39b53af8c024ebaa1dc0c7026950e62888592a86f1e8c1d048b18bb622c2a1ad4190f621e62a19c3af0b1616241eb543180d20862411c8df104550be0d18041038550b62f185df261104268b385db22d10416082816b021150ae05f849ca8530ebc029809907ad509e18393ae857700a407882bb063150962c493b30052044c0c254239136508647387eaa83f03bc08354198e4e1c942e741c1834607020f3c1a503cd4ebe0d293ae8893162c04c8448a82f1cb42458530a81b2124450c8a311414fde391811106951cce1cb873327eb192c3cc53ef8b0a15a42d053db8d2a02fc16141558d0a173c36c86c482a7054c0b48154a50716c4a068638917317640d947d190021f1647087d08e2b194433a409fa50a3e0c38a914703fe4fdc9f792750ba24a1c30c824d0362200c3e288b9013e1994319409f9f061c548a381ff27ee1744a0b9287049a06c440187c50fb24fbc93a93f52512411439f928300ca01ec04f93daa82f506438acf830bd6505a388c7150efe1c429fbc03300624fdc931541d8f661d7a9f7cf8327ea4a242e893ef24c617ac8a3928703fe107420c9283208a49ec39f82590cc606c431b941ba7f2200aa0cd3f50bd9505e1fb9262a82b07fc0d854138e7e18e2a08c02d013e01eaa07c5b1281b22d446f88a6a8171cfc26286aca813066c01b82590369501e33194058c3218d2a01c61b048e18d2a00c7410c6d4ffe0ca8102a7fb0f7493153fb90a64fe646888b8a7ef17ac8a353eb8e821ab2409d3eb10254fd62f393ef24c54fce0fe81b0a7e3498c94293ef87ee3e0a9f6c6e701f20c6242dc85b27d7237c42753e98cca18d29f3c85b11be1ffa9f2c5e1007a131c1dc53e38d261cd416253e1896602ac06753df8bc60bac0da53dd8dce03e427e47e391821f8a9edc41f24f54f6642d88df0fa94f5e0978080a7ab193c33a53d382da05ac13e878f06354f46328827ca79f1ca4298463b8c7609341258f028c773bb41298f388b4b16142d246378c7616a431b53cd81fa19e607d81848ce719cc3c08678a797186431c40b1816602c40c253c98346081c0de44498cb6112213dc39b04f51da62c5865b08991d9e3b3877d0ed14e8e0d493a29023162c22447cf8f9e2042430c86110254f1e46f885aa78b237c40953c38006000430d821891631d0431c487381de06123e3c7c710e51f063e088b0a78317ac9da53bf90ba234443853bd8f9620629ddc6392773216c430c8df11692036470880c84ef0e6c13b47cb8f9621829dbc80d11c22052405c8df10150f061d683c0902f234440b53b5834607129d9c0f301ee00a2078c0f501e200a29d8c0eb01d200a29d7c05903d14eb605a82c28d931e143c0821f04f51b0e36485b70d852e06195832106522e029d5c24d049608e481653a9a316094c80753a784a608f48ee53a58cd619a494653a3816a1a2c16153a182d605cc0a8539f832a4e760768106a73705b40ba8150a7330f741fb83f31f6506c60cd81b0a72306942df82b903d5267e9c8899f051e24c29cbc0b50052172c162539585220a8c53253938cd219ac967539185220a8c486538f8f0a1e0c9c6c05100aa06129c5c291054629ca9c4c20704d14e1e3c1877d024614c29c2c33101da04129c1c4a3096a43fa7f7d383270a00b40188feea70b4e0c78380371dd54e0e017803500763bb29c0c1930741) (ReplayFast.packedGroup 6 0x22b4a9ac87d09e931eea8c850f18f654ce06c944b29d554c62429450aa5f03740a648b78f8222daa96c27704fa195411954f78e5253daa8cd519150d54ae0bd80feaa5311ac38a54ff8f6653faa8cd5192a46537e3d9828f29bd549e078831aaa4b023c2195523aa2a3252a8cd5190729548639a8534aa33545464a8b19193254641c98673150e32442a487a1031a113c2ca889d051e21f460786512a26026463a950b043a09e40ea8c5f02f605d40ec805107a6547c64194bb0efe1df4a888500aa3f1424369c3c50c8f1b5407384f485631c7408685490f4206342be8899113620dca1088cd069a0d2c09a81370e961d249e980630c3619fc0548635116a4f1441188a704320ac43698647115554760768318aa371b4c1585519aa2a3254a8bc46b0ce554561518a86857b1cbc08d82bd06c9544e10e827aaa234f6c1b247f18fe223baa87c1110e460d32a86d02904b247eaa85cb79053a2a1aa84c23504c5541e0b6950582f60402a81c5370e3a1e842b18573191631ec088834d107a20dc450884111c6164c29084a50e91540622f8a86a91b52342ca54ff88d615ac2ce54fd832e15bc2d154fb8ad6168aa7cc19728c953de242852ca9eb043c2a194f38e36148aa78c84111d953be12c940929db506c31c54eb832a03640a654e9881a1122a73c1230e6a14caa72c6bd0ebd538e08280ed06715386a068594a9bf52ec60754dd8ce63252a6dc63f078a10caa6cc10f0e3611c429054d78ca209eaa6ac65b04f5534e0cc85a0a9a307d479b54cf8f8e2152a5cc71b0a4152be46688f0a93b05ec083548d8e9651c6466889aa8cb15b42d1545f90ae1feaa22c8ab113150e63e487faa863059c45754138f4215242c9540b8ca209e29fac83f11494f7e05f869505894f5e007801b01bd4f4e3a485db0e954e5e0d293f491fb0ec4a2f42bb87320aea47dc39928e123e61cd946491ef0694a5748f3a94a523211dc24f0475239e3d3943891cb00d49eb48e18bb6502a46fc5db282523660d4939691a30e5ca5c48c78afe527245cc3a52889228e30e9430912f05bc9e9488980764f7a426c19b117106b60cd81ac8437067c10d4219833e0862205c3a9081516562be859483a306740e841cd833a07320e7c19d039d074e0ce81d2880f0ea420341b3833606ca0d7c19b035d06d60cd81b4856b068415a42b383420aca1dcc3a5077111fe1d5847e88f70eac23d44838756120a23ec3ab08f9148e2bf85228863160c21847f7909a1fda425c84d109520fe426883e906b213441a482b909a20aa40ec84d1039059e45181668fdf228c3f7486b914621aa420c8a311111f8645187e0801b21040064809908220223efc8410fbd209642088248f93225c3e44893912e224a3eec8970fb921d644b8874918b231c4624869918e21a2414c8d9105121f646c887c919b239c472488791ce221a43cc8e710f120e64738838904f239c41348ab91e622aa3e6c8f30f992216479888490f723cc43d486591e6219241bc8f3106d20b6479882c91832304466489191822242447c8d1111d2176468885c9043234441047d991a21f6240fc8e1103d229e46f88a68f7f237c3df486f91be21ba3bdc8f90ef523d647e877a91e323d43bd48af91f61dea456c8f70ef522ae478877a8b6322ac2d848a9915216c2453c8a70b611ff645785b08ff722b42d841678ff6059a3fcc7f902cd1fde3fe81668fe71fdc0b347cd8fe6059a006c7cd00191f263e4800c8f871f0c00647bf8f7e00323f5c18d0afa165444d88e70fd6043409a88e50e3a1d2444c88f3106e0b641a554cd882e532e21a84268a4b15fc29245218afe1482279c58109e513d62c084f4885f160c21744338b0610ca202c3a9080910261d4840888070ea42014481875612022c9c57d0b2516462be8590a70712f49c154a78326529aa4dc39729354f3e2c393cea8f71e24a3d54518b125142a42c1a7290951d61cb9474a8ff0ecca3f54278c02509aa24c61d289150ae34a942aa7cb0e949f254098bbe50229f7c19727dd4f8e0d493e2a82f161ca0b53d187364f429e4c041279109e61cd827884ff0e6c13f41c38346070a0dec1a3037906fe0d181be889b162c226422d834e08b2118c1a7046108be0d3822e8a5b161c29644178762105a9d6c1a92759111e2c58446888b162c222444b8b16112a18bc399062d0c6e1cc831a863b0e6418e4365872e0d921afc39706bd0d761cb835c83d306940f441e5834a07920f5c1a503d508ce0d38232857f06a415f42c383520b0a24ec3b30939125e1d9849683c706940f143d5875e0f52280c5890a0113fe2c484fe89fb162427e431587320c5218cc39906311b2604886c8858f06a416342c183520b02162c1a9058908d60d3823487af0ebc1eb43d3875e0f4a1e7c3af079d0f461d783d089370ecc24d44f98b1213e227dc58909f516862c285a08a6b161c29a45318b0e14c2297c5870a5d14ce2c385328b3f16142cf459d8b0a16722d1c5850b4552b61d794aca9530cd4a54449587661252a35c1a728d553262f4942ea883068ca2053dd8b124f729edc1a927b54fb61cc93eca98f239c4728748a98b02dc06f47f58fea059aa61c5bf0d8153060778100a97f20cc440c8a3110120c646c8830a97b52cc35554bb8ca219c2a5cc21d06b952de08b814aa96b078c0f2800f0b66)) (q (ReplayFast.packedGroup 6 0x590e34582c0ac830db4636563f936201fab1ec06300fd58ee04e807aa8c30cf430d9460ac731f64401562b808658aab1bc14b025a58d6587836f163558ce0d5820a855f0abc45355158c125452b18c8010f82200c9fc85d9049a199431a962f8b5a1842b16c50d08ff1a0c057847eac57179caa85629836a1aacb13c8c11009589626e962380860f02b10c67f0d55587e1928b729ba31a24a3f4dcb82fa05bc0804d219b9634841ff8dd0ac3b17a40e1560188d25802b0dc37b286d586638e88aaac2f05b40ba814aac2b0dbc07386d505520c841819437105a210a248c5bf07a61242b09c1a7034a09e2248c4910a0158463db8670aa931a4caa4560f8da20aa41918300ac1b1c743a5560ba1864a041759144aadb00a4a55956cac131ad435e9462ac0f09ec13e822103b2173ab02c19901de16843bf84feac071b3c28686faac031eec2d2554b811e552aaffc77f0f1e19c2afec53b0e361e840c695190706563a43fc191010e56842cb476f810e21fc43d8869113210cc3b795e2abf7048c39a8530abf31ec435c870eab231e84ac855f78f721c3aafac5692be71ee4af454fb83321ed4a7d55f1821a1c741a5546f871251baaf7c56b0f6a0e243b255ed8dca0c72af5c7a10a761652af4c1970b41579e3dc956eabcb1ebcaf1538f8f024e3c13e55e38322117c2cb55e18daa039c18255df907223c2aeed5dd040a07ec8a455dd9f0e07f479555db84a6093480955d9a326092c84655d7abae4a3437a937eabaf1bc437c9290abab09441249192ab7f04341ba871d2b7d3fee09881331ff52bde57b8bf30a7a2bfa57bc53b0a922bdaae9c609175133fe28a850919ee14ec67f53a9a75209341259084aba303e428055cf8e365232ae6c6cf0dfd572e0a8946d022a08ca65ac71d0e3632d2ae4c397022e0612ae3c11706c5571606c8100ab8715cca97959d0051336eae18d0b15ae116466d55c3ab86118c22d8cd6ab872b4c22b8aaeab83196c04c844aaaff039cabf49b5871626d2adfc837069956f622f8451155d56ee2bb8764ab73045ca3a55b786422a52adac68b0d8956ce2b7819728d956c60878541287556be07386d502ce20cc18155ad812a077c13e55ab81a6036c0144c8b8efa322aad4c48509f9568ead1811d057d560e32d9582ab4f09dc0bd831cab474f6cad182c0ab4b1c6c3a55573aae604d2ad1c6930a615686218889f90d2227aacfc38728d9567608980d50299566e15493f6ab3320ac452558d81ce5632acbc0b5057d565607c84feab2703bc27f55918b26563ea388748ab1b160436a82a9060620d447a558b810e0214618548d8f425232ac4d4ab04f9561e1d983b10a5d561606c8152ab07026413e55818ae605cca75557f8daa0c0aabec2cd27ed55ee20981210a6555e6083810501b64ec2abbc40d2aed54d6a9a8866aaef1df43c0853302ea2042abac77f0f025592ab9c7ef107955c62aa85a0aadf15942d047eb8a921faaab6c21f04f555ae41b87cd06960384ab4c2a70631559e41b8865069610c408584010a654e1e0ea827904ee1e3c9c3556583aa09f49c3c17b0635322e0918c8b270d558e24293dcaac3180402c83d4aabf075418b555d843a535604c94d4aab71f7c42c47c98f92206264ac40910ba1f0a291d515192a148caacc44f0ce5555ea388592aaab2104087871b02ce13bc290555381da040aaa8c4dd0781548e08c855902a1540e2da85c50d8953f62f481bea9bb06f40df801128cb16d41184c0f8446303aa1cc887113532660579438992304dc543c7ef1091148e543852305465372635c7b529f91c563d98714981f0adc0144b79821a2de25e4c113022a00a25bcc37528c926d608b946e93671dfc3c3876493631f7c45f4523950e26d4543818f13623244a91829d05320a3c5bc8bc9181e1944291826504d2084c10e821f044206e40db89b3193226de3d98670936731ac29189b713661ce41b7950302a64e6c9e881d903ae173c01488d92976035405b877f0efa1b0c34b554f8dbe1e62aa6c0d90295552e3248430aa931a3c3cc5547832a51b2aa2c0410389550e02093b4aa835334212553f909222842cb550b822e542aa9ec4850a621e1c27e553b843a544c0ba946eaa730624a8c82b186ea0ac2a8cc54916331e842ca49b193622c62a6fc21d0efa1e041b181752a2526c654389b1136b11ac4da49b199222a1ca9189b129be32624dac2a3192926c63d781890a4626d44d883810a920a8c2ca8c9505320a3c5e482b1181e31ac328821d2a2605d41b1877d2975542e10e95132a031e241b154658e3a0d32645d3db06c1317e2f383c090e716244394523aa465464291844f18be3244641c7bb29f1317ea808523aa46546429187bb032e317a63dc8cd1089317ea32846b2a45148ea8c81950a4619cca9145238a462a1c648828f181e064462f4c7581ae03440144c5faa461ebc1b3846718ea31ec2cb889d114a21f44259381063e548ca5d839b2a465464a8589b713661dfc3c18c8b18be547c64180ef2a7204f406b80d129560612a9cc0ef27fd148ea8c8a8719220a645e4838d19320e1c635871d051e1ebc0c883670a6e165444c889b110a23343a593d30a45322e0ea831b02f64f42291c5372a322f241c68c99070e31ac38e95230cbe0d9c4d885632a06322c30d81110a4618d443088a2aa6f) (q (ReplayFast.packedGroup 6 0xaae76f8d69006a5b4c6f980630b12161c1d88d451d5e50ac70680a9048e186c1558e45083a3b4c097807f0fb61f7c3f188bf0196237c24f96b71dc90aae6b480350b12161c1d88d451d5e50ac70680a90b160e9415584170042127424b8689093e3b94a2682d91b4e2162155c5dd074a5b4c6f9861b1ad200d403185890b0e0ec46a28eaf28563834054819f2d7a16f42e28495093a127c00d944d102650cc42788591cc61efc3f383c9019a0aac45356d986ca0e4ab6bc3370e255b561329544ada7161c2c596d180e6189c20b56cf8eba15e2b66c68b05893516b5e96cd1d8102361fa8d448117022c04687bead9b13acb66474798f61d1ab66ce632d9716242c3858b079e0f442de8019082d5b1e1a7838e9a4300fc69056bf819a52c6a5886acad7b5af4b6396bead93094cb5556bf8b0a162c23656bd8f2a1e0c74b866f2d7a5afab63c7950f0619c2b62c38d0ec9577e39195df2b355b0e1518a54ad8305642cb56bf8b0a16242c58cc908a633e2b5ec45d0b12162c2288ccaad77064c3d7871b0a760decb0d8c7b0e915ae605b849cad6b16242c396b4ad6f1a2424a56b5816e125ab59c3b328555ac63d0874ead5f1ed42b795e8ad5b1cd40918362ad5718646f8c5dd1be1320e2358c82ad5306940d18208ad4f15f42a2869f11ce524c37f56a58f6e1c4ab51c33106355a86183939105855a7e19d823291130964444569d90720d2ab4dd69b05ae0b64783569b9e160bac79456998b5e1202b30c0650c325982b4ac7e30fb55a4e1a78307057d5a3e3db870b2d131e3c337565da81e5972b43c2e704aa06d2b3ec34f046559ee394852cace716fc0f4562f871a09a2319d62f0c6559ae032807a880f019430c84069aab0ba46aa812d119e1f949f0566787d64c8ab2bc30703d157463958760ab670c1c16153eb8dce57429ddc0650c324eec2034ee1871656ca76dc03700623be2749c0af059e0acc74981b49d9f073c1528821101d3ab63d785949d331ea41d08e250dfd3a4e41187fe9cf73754136817c9cd31f3442141cb815e072a3fec75d0725072e3418480839305f40ce83970736072c0e487fd0f7e184c03082349ccb0e5c730cbc106da2bba729c61b0c71389642588dc9c17230445d4825856620943fe4da78fce03326b2cda7117a18e2689cd511a260fdc6b24dfb8c3618d26fac1ef02f937c61dc8de3a7f618d26edc4af0771369e42b93e49a4334840d84d95872e0e64b214d5780420afa6aac4b30cfa4faa693c3970732565a690d657100d347612c81b09933186c46f43a780ca14642044181a83618d20becc99074e34740be85d91a42599c0c08d550362349c40193f92d0e186c30c8ddb2ce6394a6aac17d03fa3472693c17d030232641d38d1d0bb206c440193f907c65a1c30d861907ce349c6f196731cd1349e69384191ce5353e03f85432795060669096671cca349c0be879703021e140b7867107c63a6420c841f089a16842364d2782fa3484b338d272d263892693c17d1a42599cb448d22993334741268df4874f347401880371a2505f676d8d651a3a350401885df04b2349c6a78e7b00ca05f43ff880710064f1c3ee93f9081201fca0886390a863a4c767841f2d2639020becd271a3a09642ef8d212cce39840258031074e066c0be83990f260e6c0d8940903da0794b3585bf0bde382c16b82d51dc2365427f967d1d5a1a0c64c4d4f9a3a359412c85df1a8200c4b398df11a62351e0fd81b09a63018c40387dd2c75349e30d86191be259cc73d4d1d9a3a349c6b2802d1a81349e68e8d212cce349c0168d549a4f3484b33969b1a4d34ae6958033005a3542695cd230072344a68ecda72d2a3484b338d1d1a5639846a083e91d7934ae3cb87850ce2351cb4c861b0c3234c43328d2a9a63353cb398d569a5734846fd809d0142348c69884191a5537ee1038399152659ecb478a85064237ea6a3cd212cce39941f58d46ad335a64b43c5d31a42199431a8237047e094cb438d4ead333484b3388bd0fba3554b4c82532d363484b338d271bb60274b39807b00ca394ab4dc3eb07ce34e2b4cc8bd0fba22d49e28063048e0864147807aad2f5a5c45e4dbd93624f2a68ecdbd1a3a34826aacd1307d63552b4bc7dd2ce9369e69096971b7a3476b338da707d63472a5ac1a52969389669183eb1c495a5e69081a507360e64a5a56959a42599cb4996891a815a4e690966707ee0f7c7304df59a4208dcb4382391be95a4603180651baa59cc714568f872e0e645428a9f05522a4ab46d3c504355a2e525828f17555a261ee83f71a4d5a1e1cb83990736598e117966304595a161478b42ad071f0430856818b8a1b02b3fc6892cfb02dc26a9472acd70e5c1cc839b03c6079400d966aacf70e5c1cc839b2cf30b0415f85bf2cef006c0f5567580c601eab39c397073659c631380730469213601882d7109959be103942eacdb132c2d0566b8b7e0b1ab2ac5d505b25952b34c583011e059ab2ac67f2ca9599e1cc839b2ccb180402c81eaacc716f400c81eaacc31ffc4038803278e1f749fc840700f6116c31a565f80ca594ab2ec6630c69596e034861d08115966032807eacaf215c1dc56558de212fc3555653900e1f7403f5651817e1a54163564f808a59362f583c0ac9701141e05649819a52c43555647851e3032b22c5d327d1) (ReplayFast.packedGroup 6 0x3764005c61b27d100163ca87830ce20234015880710ae07f401b85d90e7a001424f84d909b60ee47288e4b1c761bc4b184005883a106c50080051c6d000e046800b092a000c01b824b0056201c3ee84731d06019403d80a108e911ce046819b0bb200dc125802b1af61864032873d1b12127c26c84db1a69011e404802b806e176412593f28007002c24a8003008d0016718866b0af5000e04687950f0619c4016803900561cf423c8d370e76174c01c80050002000c2c48e2d0be61864332825327d222d49e388a7081219f423b84731ca2136c670473b805a136468f802b2c9915ee05085890b0e34fa23ccdc31c960f1e26c964c808f002c24a873d011a1e543c18791008e0f1c34c86711d663b1c38586f1094a0fcc72584d9083e33c43358e9c878f1e543c1867100161254023873d011a3acc77484db078e19ac23ace9d083e392c1fb8d4a878f16242c3873b1a95011e24a800b011a1e543c186710af6011c24f84d909b63a1c72886652d91011e39e8a0f078e199402343c78c32174c2c2858b04a64fa445e87dd2cd602842368e8a808f186403283a90ba616142c4858704a64fa46c288b5117a4fe49e387dd080e1024b35807f0142027409385790e7211d41dc89e719c211dc23c83c725061f0c2f785f3008e50cc20f8e5688eb174c2c4847108ea11cc4f987c32506011c2f785f5286634a2507c73d0b12161c73886651a5e1cee04e8d3e8af71e543c18671011a174c00584950e7a283c129857b1ce21cec6d583ab0cfa199467c841f1c5a12bc5f183b913ce213c42988a727f2186c31b8de10e82097470c4cf98b12161c73680a11a7d15ee04685d30e7a36142bd80430e7a107cb268cf88af7186403283a90d321e543c18671011a174c2c4857b1c6e17cc33e866527d222d49e388a70812279c23889f29b0b186403285850b0e216442987df1b09283e046800b092a13646c98253141d364e30c8e2d07e639da507c00b092a136424f808d0ba61cf45078e711c5a0eac3328de32899283e3c886990f06002c24a870b09b2127c3ca8671011a1cf41d48d930ba638dc2f98e3b0cfa1bc49f48665116a283c4534d938cca5aaa69ac3a90ffe201c42b83b91c6e39442f9867d114d33e604687950f0636bc3378d3519f136262c28587100e200c3ee8d85a7f201fc31c81270e7215e26bdc08d1a5e0ff4736841f07ee38b20fbc5f7009207dc0e74d3f95722b2c2388ac29a6b01942e994071362504267cc5d30b0a16246978d371a6a019430c8663280e22d445e93c70fba101c204966b08b233ac2388cf89a371764a0a4cf78bb206c266ec1490b0a161c26d96ce94030fdc1f78d348e7b133cb5a457b811a0fcc71d8ecd1bb63a9a24ac00b011a346c24a83f71af5125620f84948017002c0468d8f0a3b0ffc68d44959b0a0ff468d400b892a34fc212873d00161f8c04687830f221c2c28e87e30af614641ff8d368af716142c485871a06142467b451d8af6161c7668ea70a3228046c9851c801734fc24a84250e7a1f8c0468cdd1b1217543788ea70cfa127c0468dc71b0217dc0054dc78bea002e0058d938c323b1a6c4c5850b12161c7668eb50a3214542868cf499bb16142c485871b123b3475a84a119b93626046878b0f06161c3788ea7095614643af8e631d8d1f2e3e586f30de2383a3e5cecd0df2384239ec08d1cee0ffc697473b8b12162c2fb85f51b9252b472a43c788f20f1c3df400b8a320ea41d3885f0f961f1c3fd800b090117ce2c4858b0bee17d46e394ad1c4d147625585190cfa17541d483a710be1f2c46087c70ff61a9c23d84810be217cc2fa873b0e7a038ca9b451b8a3a146ca184d818b12162c6e694ad1cb5337628c8ce50a1633726b8c5890b0e5ae26a7c3f31d7534fe0468ebb07fe34fa24ec5890b1617dc2fa8dcf295a397a24ac08d092a127421285e72c451276b5b8d931b02362424e8d9d084a09642f3964b1ae112766ce85d30c320e9c9e388b527d112567578d931b0212546ce41cb8a32072a24ac065093e02342c485870ba6186424a8d8909a21a246bd849d00720ee4009884f10b2214c9e387df27f210246a7823704b207146b844958c320ea424f808d074e4f1c42788b5289a35ec2f38ec1046e096424a8d709d831864b224eaf89ba109274bc68b1cff02d41624d4f80ca353a722c2472c7a556c45c4e0d8cfa52c49f04da7a9261c0a6b4c2472c79351643e87f28557216c45c408d855639140468ec085570aac20f87950f0619bc74b8da71d5e5af46a284711c1a16142c58d69197e33ac22d8ab69ad31e543c1866f1d2e369c75796bd1a8a11c47068d6908ae116455c4d698b1611746604d45855638346d38eaf1ad23b946a284a51d81351620f858b0b0e32f42c28ce50f2a1e0c74b866f1a890aae7068da71d5e35a47728edf055639fc3c587830b0e3b4c3af84ab0a32398e39f8ce89c1b369c7578d691dca3b7c1558e7f2d7a1e2c3c185850f22161c760870b1c1a1364769875f0a321cfc684850b1a0938360bf8171020137ce30c85190805369e0bf81710fc604026ccc0130b6e0f026b4c5e702fe05c4b1281009a8b115c6734c998b7e0b0a3f1c4d32d69125602293b485575b4c6f98d451d5e0aac6cc96b509a6127c26784d51c8a3b4c77285e11ad200e41dc885327f23b7c1e4c2471931)))) (q (q (ReplayFast.packedGroup 6 0x3a0e86b905902a64b340978adc9cef2d641c08adc9ce3457488a866503ea2d52736d1a70e7e46b2733ce4b1cc70c1c2c796569cbf0a7452d4e579f3e1cfc7cc4e559caa397c1288e569cbf1e243c08e570cca397c3b087651bd61adc2f4856b17c62fec5fa851122f5397e72b86651caa396e5fe837b178d395e8bf85eb25d60fdc7e64e55a2aa17ac94a83f71f25394613981e7003208c2725c78906be0d841398e3f80de08c271dc273045d38de5fe836f17a938c63418e929c5b584cab64e27a8c6581a70cc5812b5d23f630f88fc8577172c15d451d895a14722c5c5db0b1536963ce8da49aab176c6aa4e1183fa58c2707c53b2b9d1dbe22a876e90ff116443f4e0dabb657623f5c3730fd5213629e884c9a3b00dc68e488983362222704c039077137fe2e99406848b0914a304df9812a4e3a6fbc3872a1537be2b9952e9bd715c4a724de788a6536a2a0c54129b1239e2be88e69b77091c6dd41db81ea076a68dc0311a35378e07696a29bc300fc76d4ddd86ea57c26edc72b2bdd37660cb95229ba70634a8c4dd18332507a451c3a52899067e0cf88a29b9f1ebc9c04a0188ca28026e6c4d51ba12546141828912a137260d481a71b8f0e446e2c395022e0d926e1d5dd03f2080c79b4dbb80c6186c10c4db7808236c60a480de9b5f02c406f4dab8dce56526d2c5112d4d363e2af8d8e9b3f1b441814d9d870e0874b564d938b2a227c2194d8f890a36126c4c7b10e25361608c85309b03065c2cf4d7b832a57126b9c2df05c63cea6b8c78f0f121a5ca4b4d6180ae0f426a7c17302d60532248c01b01e6124266acd4b1a9e11542308cd49a9f352c555845315a1353630f84169a97117c22e8451155934fe2fc83d29a6f1e5c3c7858901ee13fc69ac0530309076e0ed831a9a5f1c342f48d2984025772217c08708b210ba67cccf90146028477e4cf99f8e02748394cdd99ba42e4167909a99bb0b94168913a87b334a41ec8cf907d633721eccd2907b23e8c1f18faa9a5334bc67c8d2919b934be1ec8fa09a5333e41fe92d499bb33749744cf987e233e268fc5f7039d345e68b82d505d648ea68bd0fb05ae42d2685cd0b05ae0b548764d0ba1660bac9174d079a0e493417590ba9a0f0b5c16a911099f30fdc1ef931699bb0ff41f292dc87b30f647e583dd1f610f661f783d91f6d336ea3c938d03d11f6628587d898b7223c4384b319e6a3dbc1678f96941f0aa417846538ca6173a500c555081a55dc2d1816902da14cc3c488108fa300dc0fd809d1a3a1f4402f49f38f021e243af48578f621c2a426c10f031a04da3f1c29b054629623ecc7a72b991f2e5c6850b171d1f0e34595b28f171a2c3604783ac3e316a39ec5192d320e9a33dc543166119be10e946e8be716dc0e1451d85d214722bdc337288106d61c5876282e302d406f40c9836a201c3f280c8800705c42bd80028b1f006c161457b8186040228ec1310e86383224ec207288106ceb1381b283ff07fc426447584d60732046c3070581000e001808d1a2e0ffc6b0418385860d92005c00b167d00161478c268007000c6c780030a3a0232001c475000a000cb69808d0f2a1e0c2c281831b3e15ec6dd849d1b4a1f8c6d88db728fa17cc6e284dd083219bc6d786630b1e33aa2f9c5d30de219f41e48e0b0b1515ee20e8da5093b0fcc6db4183811a11d42e980032da6060c24e873d0cf617cc04684750006060c24e83f30af519ee2bd96d307e61e2a2bdc73d0cf63a9cb69867d0af63b323c5c73d0f1605e471b867d0d0639446ff8cdd06c63a5a33dc73d0ba65b4c33d85f39bb217cc71b819f048e186c1d5965d083638c233dd6d31bd60e9439e85d32da6067c30d8ea70af63b34257944d109e229c2fb85f51b0112760c196d3093a3764b69808d07ba5b2c6ee458b8e7e1a9a24ec183011a1f0c33d8d71093a162c3e5867b1ae20fcc75386831c123a5c75d84a90676204a2c5c58b1d991f0e0c1808d0f861f2eb6587ca8f871f0c2fb85f507e636023e1c5d30f86353a3e5ce3b07ce389a3e1c039074a186c123819f1152229c94187d9109e58f42a5944c893b186c0cf85d30f860e943c8849d1d5612bc33e945f28991f0e30d8247033e174c71b85f31c7e0eac39f867d25051e461d284c107924feca26458b87e639420c1d6d3011a1e540c187830f2217ac2c387c309b21c2c2c58df91d9a215c3e5966f04f619c46e9866504da353404e8a7090af3b6420c808d0f2a1e0c2c2866f1d42198c2c78d0a8b171e442c387830f861c2c3c584d90ebe5b4c04685850b1637bc6f5873f0de2343c20c858f1bcd162e2c387c309b217ac3f1808d0b161bc442b8ea68b171e442c387830e161e2c26c875f011a1e5433884190b0a162c66d8e910e7e199468848578cfa0eac30d8247033e174c37887cb1d7659bc39f8dcd0bee4a0a3e1c5eb00820f0239dc6a319e5161e2f580412aa115ee66e96d4892b09b47674475811a11d4001447983da510223bc02101bd11d6b658e6707ce3b1a239c8590fbe59d2005cd070a7a3432002c08d0056200c9fc824b0bb2000cb6980051ae6002c6ce4005ada606ac13187950f0619c4046802b10064fe440388570fba092c01b85d9000a11d476b8df72cea028474e841908e63b1c25a83b888eb16142c3866527d218dc5fa8bf10c3614ec6f744739c96) (ReplayFast.packedGroup 6 0x4652763c03d22b53b0614f8b589d2711645ed4e0f85460a7c517403d9cb61e243c08761007a383c7498eb29d77524c2cb4eb38546297a749c03d05463a4a01ed2d1007a3acc5fe8bc70d423ad619b8bfa9d670a8c52f92d10f021e3c52586a10e16297201ec03d1cb7094c1289056807b3aac2f585b5007a399c14f8e5a9d5f045c1b0403da5a24a7486a803d098e3abc5fe8b552d562f8c39f829d05124acc9658bb90cb6415c45188590ab61f7c20b806100f53abe33482a3053e3a745ac4ea1a39e07cc7f54e9da5a24a7486a92b90e7e00f49f292cb10b2106c3ef90572cd64aca71bc0331c6e17a48c94e3780664b3c8c987890f021d8471b8e0f0546297c749c37b149539465d5837b177938de127908c839b47340f98fe8806700cc0e68e931c6e07340198e930f121e043b082870f1e1e04386823f04a219942f58e5105063a8410782731d393a8662a8c571692303274ecf5707ee4762728c78f0f021c3411f82510cca3a741018ba5064e1bcc5bf91df01da394418d4e9d84a2094c81e4e938cca3a4c2f48e9d1cae450274ec5e9040608445aa4e938cca1e043c4878f0ec21c345fe8bfb1d260e743a08e0f22993a4e3328e6d978e2d26350832b24b907365a481cd1c6f17a414341cd969200cc71b87810f121d84736829b039939b63c787810e1a16e42db878925a6496c37982031cda06ec29182cd05c6486486b80b51cfe0b0c0ed8029023e0d8c113829b05063152736c29b17492d260198b491c6f45741ce914a96931e3c3c085e90e1a1e243b08b491c6e383ca8a837b0c122ffa72ace6d17af0dec1b48bd69c6f4b4c92d86f317f6148c148832117762f4c0ea88fa96931e3c3c085e90e1a1e243b08e93169238dc72a8eb316a939560fa8203234538de2f4878f0f021c3474987890ec239441b18e55040608147c44b499c6e0a7c5ac836f16913a4e969925b0de6080c5ab4e4b8b6e16d42d987891c960c1c161801b023607ac13983629d232f1c1b48bd49d0f1a943518bfe9cef02e41614e6d97960dbc5e04e6796b20dec5a24e5596b20dbc5a481171ced00ce0198e671cda0a1c33587890f0239542f383bb0ec22f8c5fe83f91d0e463272ac66b1cae3952736c5eb1d2209447364e918bd619ac7078e6d87de0ff47c64e678cd6399c1438e6c9d0f1a945e34e6d8cd6399c72b915c9ccf1e243c085eb0bd21d8473381cd1c1d395e72d87890f0239b43b24e5587de453a159c67f01520aca019ce550066395c1298251050e17ac738d04d07ee3bda72bce5500660a1c2f58e67049e418c11dc3f71e0507361bf8377192d00ce11d8033039a1994707820b1c1e395c72d8e6d8aee3a8272bc5b70b6a1e243c087651c6e2ff47258745060e40449d68153213a04b457d4e0f8f121e042f487611cb5073601981cd1c1e107c7494e0f8066073480a87890f021d948c88f39013a0fdc8b385e71c1e465a0e6c5b50b661e243c085eb0bd2081c3b081cd0836395c8d890631f5a4b9404e802d00ca01ec3ea880b03ee09ac1f5865d08724b7a72bc3f707e63f7a316c4391a7d07360f685b50b66109421b865d04d618b40e690631f5a4c04984809d1c1f1d0c52f41cd8bee0fdc2db85d11d0e3c0c74e8fed1fca2f2c26082d31c123dcc42793ad10160bdc0e6485187d645ca316d1b107ee3d42019c62d0cca00cc8028e0f1e5900ce33281ed0f121e042f585e9040e1d845e38bfd10a2106c0198ef71f3e3e347c886a500725aaa019c0331c1f027452d4033a09a416c82880330d4a5aaa428c6650b6a16cc2128e6d1cae10dc2fb80490cba09ac767809d0d370fdc826462da2ba17ac733423b9c1e08ec143c28704a2093c80a4287a00a094c8ae423b8bd617a4755862d04a2093c11d906321223ffc72893e5203e213c0fa880b050e07dc781462d9d5617a42f5862d03ea08147ce82532046394480b462d8f121e043b085d1050e39c4332825312b62e9c4ab8b692046416c8268ff50c5a09cc9f29017109e21442fb87c10c221a6c4534e71a0b24a7c96990d7274e4f94728884f2356202c7384287850a0a1c5214e7183ee3e72728c5b50b663942707c7890f02383c7388e911d5e07d488f86651d6a1d8435b860f17f53ad63328bfd0e8244842f3911707e6446a757cb550cca3abc7494eb38c122d5a757c7890f02179c20f8761232e46443a18b589d231e243c085e90ec23a440fa82051ea219945fe87411ea53a4675585e90bd62d543328e911d0d3aae02081bc9d3b3fb43a18fe49d232d5433285eb1d220fdc8314e719c1e39c42f58e9d1d4f07d41028f429d3b2d54745c6651ccf4a7c1fb8f9c9c1f1e243c08e0f1d16399c3b087650bce15dc74e82051e721994750cbc706f22bea74ecb550cca3a4e8b383f71e71399e74585b70b6a16cc74982051e7219947338e369d273a2c5aa8665202a3ce4748c09d145d3a2e2da85b30f121e042f585e927921d84a4f82051d0e199471b8e4b2cae003c0de4e879e063fb47d68f210072131c9f2812d05d221643f387df019e3a0e004807e9c1f1e243c08e830bd21d847074e83a2ba19945aa82051e59383e2f585e92792383c3328b5517fa08147cf8f8d1dee395c78780390836131cb558f909c1f4f2494f92d321ae131c70782051f39383e5ac8b4d1d0615942b9855b16a62b745a8818d1c1d)) (q (ReplayFast.packedGroup 6 0x47669d2927f0cca49f28d8c05503d144c65bf832116ed3b96772928ca007400c89851ab844e0e421ddc3bb0bd9425e8ba909705b244d28d3d3df0639133626684fca31715843af512f82460d927a1c05903cd3c96a688f24861b0154186403380663d0c01e512da31608fc8965129a31219948c54f43853644a42d98e5f0416405c6a582731e4d397e14d8e5e9e4f3c9c7a1823f225e0fac8935131a26208f480a51a3904e20ba793cf39047e3c9a801c253047e400a8c8d69b1e7544a66d38d4b2252397a8a0c3a11c4a1c0a894c65b0416075c1398d3f1e8608fc897912907fa3c9a890cfe126ee0fdc97e473b8d421cea88fc6d11b4942767ee93991f4d40467dd8feb07ba3eba415c82b11e90a061a882c480670a0401985e90f021f848088394850b0a645424281806600f484e82850501352e14c828314e10a161b3831f066e0a645688ad703260a0c28a8a711dae196c6a542818bd616cc0de800f050a290c140911f14e10a16142829716d2447e32d846d07a60f6272fc299052a290a697ce5f1a5d1f863c487810fc1446e9a68665269d427614d803c9cbf19ac334910e9a5f43e433290f6807b00f472f909d04222d546978bfb065e5772697c7810f1e34bc6e151178f3a1a8437f509d806600f472f909d066e2fec1df8bb997720a3c52d43bf86622f4410581c7063e1e240eb8273077e063c52d43bf8da21ea45e383670b720e84423884910621fbc180960f054e2f541b28117023e048c08d839515f62fc401495b117c60efc35e85eca13b396c72fc03d1cbe4272876c32b06422f4a84ec2111c1d41469fd88b8861b0c340f44da7a0a219a46d35051a32619ac8bf497f92fe414479783db1e6141461f483f522bd397e01e8e5ea07b064c76b5017887201641e94e5f9cae383c10581d70cb63ba469f8f430cca3cdc8b883df22ca179c1dd91951cbe3d5e3518ed29e87464c4288f389b4f19948be497f9e6a458c1ef916e814b02945a5430591a62374416884b060a05641d040a5878a2d3a01ec03d014a17a43c487810f1e2f1c4bf870d17f60cac7a1928e92ff00f401980a5178e17a480b8bfb1cb60cc45e886d112fe3d5c52d497f97f60c7c5e3836714b61ea40c783a1108e235c37e897f1b4e2fd27abc0a31eae3faa811d08f013a3faa4bfc7890f0225fa80bc5e90ccf1e043c7870a807b00f405286669db3212c1d046678bd21e3c3c0870d0f123b3c774832b0cce4a3a74ec7970f2a0b0c160835101720612333c6a30d423b4c6f58eb2807b00cc2f4803d014a383c74e8ee9063e199c33483670f020a8c1988a4d0da23b640c58193142a2964808c56d2bd13b6615187890f020e84423884911ae228437e86a30d423b4c759875f0a6e159c2ca8a589d3b397c70744f5878a13d272fc3371d9d260e8478ffd05b240e2052c03d0bd217ac3c0878f0cca02943868bfb178e0cac72f832b13063e2a72fc3f724d2260e378809e92ff1a8c3508be31db22ff23f0c56b0ebd0296019803d1cbe199419b8bfb06622f4436880a48e3f064c2fac5151dad02963d48665063e25fc4c185eb06ce174431e8a5b051e063c5dc83a10cb621244218bdb0fc221ac2c188ab1d3a029405083ef1df1029630b8087014a10c421980650bea18d445a93c7114e1c7c2044e9d810e028c1f584329cbf199472dce5f16a900f62f487810f1e00f472d870d251a3a745fd8eb586562f1a74ece5b0bd21e3c3c0870d251a3ba41958ece9cb73a745e38e5b0bd24dfc75a8f578f121e047a1c6a30d422f8c6f58bfc9d3b396c2f4937f0f121e0419b8e9c9dd30a8c5254ed38546294a72dc5e926fe16cc75581bd221e003c8468fe9013a28bc52581f305b24734b2b924a807b396c01e8ed29dcb499c1fb8f889da717a43c787810e1a2fec5e387890f020cac7699290807b396c01e80329dbf529c76dd40d1b9d3b5e3d7953f1b9d3b4e35086a317fa39b45f1403d9dae2fec52d85e9178e0c7c2f583670f121e040c787a9074221244508ed3007a1bc435086a30b2e2ff45f18bf51db3159c3af4ed794b60a7419b8b549da7028c1f78fac9cb7396c2f4878f0f021c3476795d7013e1bcc9bc4ecf85462972766d079013a3f32760cbc317ce1a845f24e5b8bd217ac72d87890f0200f474ec2a31496297435086a31d66294c736c5710ebd396e19b8e0e9caf0a4471bc2a3149101f61029454807b4c241fb8fec806700cc71b8e5b006638dc01e807d1cae456a6d3c5151b4e165a72bc39d229139563c0878f0e2538ee0ea8de280fb1e043c4878f0bd21d84386807d17fa2fec71d85e91cd901f62f4878f0f021c343c4807d1cae3b041488bcb1caa2ef41bc8aff2b8e09cc1074e578f0217a43c7870d00fa38ee3a0839d251d01f692c807d17fe0cac5e5407d8bd219a42f585b70c560a8c95c92d10e7e4b2c82b841b2566019494e80391d3a59ac3ea87df278e216420488a30a2e127c257947f257d00f601e85e922b6094403e85e91cae456a03ec07d1c7600f2763c7dd2cd538ee2f385e922ca404c01c915b04a216dc2da8f3704160274725808d1c7644f4897967528ba091203ec03d0bd2456c1288e0e807b1e243c08761007a3b1c128807d1d9a2ff203ec03d1d8e46543a0807c81031b44381407d8f121e043b08ece80030204000807c9d9f09447594ecd8e82) (q (ReplayFast.packedGroup 6 0x58c63c0878f01de1c2c34484fcac4f0c9c040550b8daa039c3c4878f10fa20c4a854bed85b244ea5f4cbe517ee14245f64be58a2a14345f44bdd97ba14342828be497bb2f742898becaaef55dc284850d17ed55de5f4850f17b954de9d984feaa1713ccabf846f054e1a5aa72c6890d891db62858597113a20c446b95e103ea0202382c48728a11c06382876d0e01370e3ae86c2920f241c48285ce9a530f0c6c942979a52370a019d4e505320a5c01986512a2e55daa72c29700661944a8b8a489a6f1e3c1e783d328a2530400d8d37099e04fc06f4bbb94ba0a3c5dd4a49aa6e29621a0c3372d490a5e019865129ca0d0414b8a48868353941418299068200cc32887810f1e542cb6b8a72ac3f046424d54e580661944a72961eac4b0ca4b0d561f868200cc32887810f1e542cb0f828f2dae2972b0fc7810f1e5b5c5dd5607878a364aab6c7810f1e5b5a1a0d56d05060a641a080330ca22982af8c119029955b61a080332ada0a3c525556d8ca22eaa1a0c34100661944a72c1ed29ca2922728c0ef25290d061a0828300660d04aac832b1ca21e243c0828f0e3e0d9c1bc956c9ca30cac1478a5f17630dec38f4341868200ccaac832b0a2a4b621a0c7a70066193c32887890f022d0c1958bb10ce6113c28a871f06ce1d842f4820b04220cc41a04bb1865616347288bb10e3d132635280c7099157be2288a50abbb227444d88d7119a1bfc3b99468aa1b01ac118512d85123b7c5a94bb7aa1a44b25d8cbb108a22edaa30c0e728c1576e38d810f2bb31d243f88134ab9f1a9429155c58ae6109aa30c3c50daa5182a86c2392a1956be1bd8edea75707f40f78f4ea23344649d5559597560a245a253aba2fa07bc8de511983fa07d488c511d840a07cc0fd911ca0074eac8015577850629baab6d5bb1429555e1478bb0aaa30a3c5de5537851e2edaa9ac76b069954be3689618aa4730641548c24aa330c7c10842ff905a0bfa1a4c0210036026a17fc83705fe09b41a45515a9ca542c524c29505122922a85d4e5145e0a0c51854e5853a0a64b4254e181f20c7284fc1fb213d536eaab96b0a94352842ca538188c64e02a6cc1d5041153467498a5aa703115c528513d8f4e2e92725c20503f6392a683cd071c97392c89e91949a2f345c8c0909905b244da8c8d381232144f616c82eb227952b679b82d71ee1527e3d085450b2551f62aa859ca8df05a42985461aa6a10caa2fc54907023b7aa2ec5651da550ce6a58e56a857437487483dd220d503622e8bb70cb62f662298bd8a7874f0c10281fd1e654f8600783d2a78745f40fd8fcaa5b30ddc81e51f38f5e53846e7509da8fe514284bc7ab0b2d392e683909e9a17342c84b4bcd8aae14ca5e0c5670b410d060e3831f0c7a15f40c9903d0b2e0d9c44e88991c9620c446b8341177e0da45e643418da222ac18086ff05a60d045e0502386f240f27aed2d921393bc66a58e5717713b3628a8e9188a240f2019c5bb00650efe1bc8ede8097048c08d849a806700cc70783bf0cb6352c32d804b17710efe0198e0f035616d42d9865d077e3a449d54d3181f20c6a1dfc0331c1e012c52d85b50b66197413581ed0ba234c41df942b03da06ac2e885b3041609cc80b8ecd1a3a02744018f611eb64fe4b2283dd0c323d6420c8f5c9d9b3bc481383eb20550efe0198e0f0096296c2da85b30cba383c01981ab077e0842698c04b14b62f6c22a85b50b661974766826b03da06ac2e885b3041609cc80b945d013a517c7b147d188ba2962025c1ab00964eac7488d4a84eb144c34f87048097174472b865b281a47cc33281ab0416075c69f827303da34c4236827520563d848f3804b0fa109d633281ab04163ba472b827504e6075413581ed0b6e17443c493c30e72408c9f0837b20ae0e541c88197022e3a741b2502383da395c13593c30e7219940d582111dd21e0419b81991d9e1a84811956f0d8534c67e5907723e200c46988d1ca6333f349ac83eb26314e3e1518a50a3e7196c13581ed0356082c0e3827303ae34fc8f9945d28be4e3ca19545f806e06c43ff93c527c202747f48fb907ba067c7d684191f8551768468f0307d641aa8f9c1ed035641e48f98ecd27c15136542845518e550ce7b182731ea14f0e30d93c30c7147ce105827323e619ac8ff542b8c3618d49e1c8b5117e4f1440493c3036150560cc85a4a8231a849694e9184e6082a1dfc65b17b611545e3833717f60cc45e885b7077e082c7258bd505823a441549212a81b11842298a50a80f0fa498b53fb854629329f9d10705aa490a140c0bb05014fa60c58381286d4f9e4438844a7cb15cca7553e1806e4e9cb3a53c9806e00049d3d63903614e9679082d51ee54e6692582d5221d4b7e96f8fdf1f720f6c7d652dfa7324b7c1f492faa7330f7c1fa9322a71f47a41f591fea70306acb4d8f2305aa3dd2946d28d1e3d04ee9f38408827304e40ab813aa60314dc3b252eb8ad62ff2972c433252b0f0c27f528d85aa3dc293fc10d23af031ca48503b85ae40ea124c249049a092c82c4e5b8cca1bf2707ce5f1c1e396a824c7a10fd540861e9809504ed00f66788327193900ce019803d1cbe083c6a581d504e60a6c142902105320c845495021a042412411e91d6a4cf412c1299290a043094c11f9020a4b7290c51c921988ae29026a5c29b1a95) (ReplayFast.packedGroup 6 0x57343688a8ca12f0f0c2805017878654923f8c71b0a86043c3f84f578e3a51142cb4a8f8d421e9c9f74919922e24645458a8f1eae173a54cc123153139862ad95fa931b1e9c2be89912a5e26325f2c019012a54b25dac29915a12b7630493749533156ca0b4a51831a043484b93f5068d29263c487810ec126161548a98927f0a6c14c892e92630a6c14c8930920f069c0d281a92b4d0206040956d15b9227e1bc95b08b4717e480b431788a20f1444f8596810302045dd83170f02168c3f1c1992add168e4c2864d0c9e00cc18b801d0f1e192c2d18add01021e243c08a4914a21f8c1988de303b65474b45890706564e44345903d06ce1d845eb489f913e54923f1c081127e1f8a528c45f2bdd0076326864f0f1e1c14077969909fe525c00e83d2927f241c28f95948fc729541478bb48b4714545f2870512f50c5e0408bbb01020c5c289950a862f020449f89852a16193cb4586a31a6e0c5c1958a50862f261456e893f0102193ca85968b0d4634dc730832b0f1e54740ed8de303320204b4580330f0211ac2d1890727221a2c18b856f0fc644b2730c31f0662294269bc1990c9a193c3c0878f2b2616845dcd3e11a6d29463d495950da21bfc46d888114a2555c147940d17692946528940d14a92bc60c58379074124fe49f8081177524fe5dc8513010224fc5244989891e1a5a49fc0812d160cac56e898517721a8c49f95af13122bc43d380810f121e0473083672b2a1b4437f88db11424c04a535595975a0a3c5264e61aab240f2578c0811cc126264c2864d0c9600cc3c780ed06620c644c489070d1638fa4c4c6c313120ae418b4add8102545249fc985177202040198add127e5a2a576c6990ec124fe19586a30f4e1e243c095af127e2d0c5788aff0da21bfc46d88dd1142212ca538dcf0a6e0d9c3b2493fab5e1a8c326864b0f1e03b41988de3063250cc0ed8aed168624fc2e787e30d164e44896c38f24b92bb61ca86c315fe0de492e4add81025654040832b15ba2d0c1448aec9687151c1df4add95ba2d0c2a3837922592ee6040950a930b26140408bb8ab5f1514ad743bf86560efaaa8c18b070250dc7128bcca95f52bc3a449658b7e171432e49078c9a192c0408033120e2594147896292cb193432580810066241ca4b828f12c9542e5d9828f14a53986aa88a5e8fe304d43f894689c7f15dc4f947e38fc62bce5798e608fc70d9c326864b0f1238fc3f1950b06f224faa85c7970f121e543c79497272e069c0d4950a95e70de41b48af2ac97373c367961910850c5e1c88bd724b903d618c831701ea079a71fc2b906be38fc1b04e6d8f121e04736550baa160c724c4c9871312173aaecc54b2bb14fee3ce93faac73064c2cb5627aa860842aeec173279d4fee0c693faaae704341b8943aaa1705cc1b254d18d6a1d7aa2ec57302a550ce0d281a9062d4fee1c185490d424fbeaee8592a5d716042a0871b110e23c2769c6090e05293e6ee8375021a55ca4c2c65f010250ca329c6570ca51dee22784328a3f064c3bd40818cb619440408bdb0b0600cc4c0898528c658e43c0878f14b6021c28f8e3b17a2063c3828beb01ce293c5fd83271da62fd40cc85a117824fbc2a98bfd15f62fc41c09437021e39a2769ca5b031e53443bd4a4f8f021e3c527477b8f5e0c9c285859712d2227228fc65b0ca202045ed8a5b010e58e431e878f17c63b4c28f8e3b066e2f446e8845517d61414a30451f8cb619440408bdb010e00cc4c0898528c658e43c0863d0f1e2fec71d819917a21694193818f0f521b44227877b17d6141c07389690a3e211c5fe961b178d1dee0cc85a5089e16842c194512b26123c1e18bf1086621a43bd871b25d54e3e2aa8bf0a2032bec1c08bfc979b1e7434f86fe8fe71154a30451f8d9e160c3c4863d12d2219c3f988ad0862042c28f8401179a2fc2769c65101022f8c32d8bdb14b6021c0198981130a518cb1c87810c7a1e3c5fa94d11da638ec19b8bd10e1e1a24287946128a22faa769c65b0ca22fd4a688a5b17c62fec28881910f4e165c44e88d70f1e38ec5e883270da21bfc3518bc682c35a642e740818102058476996390caa1964019878f2d461acc19b95f69da74e3cb1c816101023b4c28283371ba25b0a871d1010946438a9c7d63902c2020432c865b0f1e4e3c71d833727f637441e796c31dd20f14190926ea047442433291069eaf122c6c2408182c21e0404081991d9e1684289945c810358e432a86590cb600cc3c796a31d9e38ec77493fb0da21e94304938f0656020446d88810546503452a87051eae408aa06c0e709e9408ea28868926ed25a646b950b0d3257323f1c96912ce173a0b0c1610fc5379e190902282c358e432a865900661e043c796a302c2143c28a8ed31d9e293e19b86b30e1d058601986590caa5a8c32d865108da09aca0696390f021e3c1518193212e227444c887d106e2194b1381612c960cdca2886890e1d05869c781d506665a9c18b9387079e2954153868b0572084c1e28de72636293c774926d02c20b741a3562784d650340c99097113a235c3d596390f1e3b3c30496271c764feab53c1d5066634c2b51c2a3120d5a6e27e84f901ee0f4ab4cc3b3075e13e2b2ec1a907661a542e7564b94a22934a8f8a5492fb075444b497b92f625f42e756398ca2383a725ce4b2321))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4eb798a92905720ac17750ad94de2aacb7f9524a147428c13690acaebf0a3c0c7852318b230746149615188d28761bc836914395d76496828f13315d6e1478c0aaeb3021c0428c2eaeaf0a3c60c5707ae0e2b4a3f8c3830fe15d561c18cb6aadb1e040cc8bc10f1253ec2b584650ebe2594ab686c4aea71a843ce818f0656586cba8ce252b995d3e992937707ba4bf2ba6c29318715d261519748ae970a3c62b5749851e30eaba3d27d0de24a02ba2d27b26a21bcc9a6574395720a44534574198921c1461f573b83220a3c76b8b0d1602517c608553f832654fc0c98ed72e762a241b78a78a25b1e9c3c4863d0326165c44e88d72e2a521c34c912d0dfd5c563d381930b2e229442588992e765c52b9fc1932e6d5cf61bd8ed6ae773b5cb0d973986d22a8ab9bd71f1dad5cd60dc8210ae37045c1c38360ade70a8cb8d49a18b1a2b6cb7981930f5e586c42488a12ab2165249ac9a112692c2e1478b0a98b30a3c62c57338a161444b86953118755cc61488a16ae5f02fc24d572d8aae1d7a5e6c5231506298453d8a7f0f4e2f32b95c28f06560c9c6005729851e0c8460e55b7ab6e0cac1938a76ab6f56dc291572783321e0423285a4ae330e04368832722512a4eb8c8a92ae4b1e846c957238d421a8c55e5301961a4c02b90c28f0a465c1cade8b0b1bce3072b8fd71f06f60e0450c571f945a0de454449a1851e2682b8ec92b125a525a76fd6f31dbe2b4ab8dc28f18355c661488a62ae2f5c5c53056478546591ab8bc29115095c5653b8a7f151229e436885812c315c4e53a829115b15c46ac984390b495c3e1c09128ae175c34b82d70b14d55b8eb8296e2ae1b0a3cb86570585465c12b86c2a318895b8eb718ad0ae170a44561401d8a2a144c286828f1886007461c57098a2a144c2868ab7003a2b02b81d7031266569cb83c28f18a1569e2878509051e569a499c78f12662b4c49a8509292e143c562870515755c0e9c5970305461454b82c28f189d5c0eb81851515a15c0e28a96e2a7175c0c9c5828f18a95c0e9c58ad6ae032a145788a28adff2aac1e28ac0adfb2a0c1bc8a26adc70a4453750299e6a0f948b742bb8f1e0aec18c96e3292d406e80d826d20515bee7cb809d20a95be62b886c4adef419c1f59082a9a31e243c094d0adeb04cc51656f395a62b6c2a48a2aade31a24a1f53fd8526312a937d26f27fa4a12b62c7890f020e343b287610aea1b122b7c7890f0215bcb6256ef844601d2b76c7890f021d843b285670d895bae3d683a0add301bcb6a56e78f520e8291dd23b059e4602b72d15524260b5c95e56e3804e0b12b70d2bb0cca4ae2b6fd0a105b244fab6ecc0f2da65b529f9d3f30cd619947e653f39f9619a47f452458d160b0a8a0c2d7217944a63d49140a04744a481182d524894c4e98993f307fa0f8c7d953f39fba0f9499053139f8e4c4c1f5934ca237446c335866926e947268e4826d23f547de9f99188a38b47dc13691c4adb74bf416b921eadaf5b5c1f983ff1f195b5e94e83f51f354a66962929907ee3e5a922d2430cca4912b6ac62104694b9e7e392e707ee4d32a84c011036e5422b69c02105895b2e2fc83ceaadb16ccab656c980b234fab61c7890f021ad43b056c1a63e4dbc1f58fda8577076c15d5537ad3254da590c36906f20dec59056bd84c609a41c38234ad7306e42f656b7834e068c13156b1ad4e5ac450556a78a2a5a9ab5ac5130a1a30d41488ce0ad6314244fc56a78a1a27c2b51c26506c208d2af7c5fb0415555eaab8b38aadb16d432e555785222c1a64fc6d1193d53e635e89f296930dec5a4540d86f20dec5a04c9183160de46488af0a6032c041c08c10a4a70db46014b0586f20da45824f279db22c5c1b68c689db30de41b48b1e967f2cfc1488b0d86f20dec5864b3f86f20dec59f4e918f2e1e243ca87811d211f863cb87890f2a1e043f04e918422082c19887e09cbf23f421248678d9e219a6b8c68b287d2f360c9831690cf0f14219886710ca21f444c96c109e924c62a483be82b7056c04089310ca2397a5dcc00f0022026a5daca4108a228e2533c0bb06a20afa49fc05307a524c60ad9514921b0aa4abf42399e4e08e412691ff23d20fac7b1448b974214245cc415b8916020414d829915ae1e3c6a58e3b1526196c4868033127e24c4a3186d1064e1ea455681990f0218f454288ad06ee2b0c286815b12d2113c4238af129f228a2486c0810916352c3c78e3b0cb60a6414d8ad715262a145568bb5064e0ddc766415ba8c250340ad8ed9110522b63c0878f2b2616842fc8bb88fc351e40f5448b810200cc3c7864f0ca219343258e91260234dc1e7848b066203b4a19831905320a0c4868a6714d6173c1e282b90d1629841bb832b24e6494c3f08390891734dc328864b0c9a193c31e82990506555c3d48a63121a299c4848a6b0da2173c2c1850d01ce50344b4888310f622b441a88d30606573415386991ae21f8453a871b179a29b42458a688fc31a643f04e918ca2193c0409301050655b428a829914c2299c1bb832b1d21569e623801d1879477612691dcab2b142ca2f490d85322432ab6c29914dd555e14c832714c5542e28a93faa88b062c06387f0a82f0ecc1d684dea7df0fdc77e53e1a89e1b029c8c17506c926462ad852c931f26444c79496a6030a0c14c8a72a25b) (ReplayFast.packedGroup 6 0x113c46a838704ba0d9474e85cb099a10040ee89a1083200747ae4cb582e60d941538cb52eae307c3d381910d421654acc82ee996b05cc1b282a701c2367c7cf88330d422284bb287a72eed2686b838b0b18b22abcac595a11ba5267e0028673089e148cbad87a703223b6c28a859683bb056cb5b81650f1206dc46a825d01da05ac0bd817306ca3a742e584cd08020e1c1b380050ce6113c0dc81ab01f60c7c077864f03ba23644cf856f14362a4454b8a8b0a22517a4cfc9a12e0d23662ac852291ab03b407481732d6e09941b082230586172c9d841dd81da05cc0ad96b70f12077412e836527c24f6ca4484e5083213322b7c17306ca0a9c0708d9f1f3e20cc350886b14ea552c5584559950629fc28f8a7683bb05ccb5b826506c2088c6b89489276105960758e90800b0774ab6878102ca591c0ee8199133e056cb5b959d0ade5d8400296e904ca0664af48149020100169c587890c7a03bc07688d52e162a4c00285592af500162c0879d05460dec65a883f000915be9c581652c8e567435081dd0332056c59f856f07260994b7480ef2e1623643618ed891b31b3c2c086a10f3a06643c0863d0b4214dc2a982a3196a52ba2b7c1652c8e2cfc9c5959d0d4207740ad87890c3e2a4c2b786c311b2099413181ab036e3e7c0cc87970f2a1e042d285a1020236dc6d78021003610f404d4f9f864603840b98365054e367c8d182ee91b305940ee815b2d6e088c46a88d904ba3b6682d809d1f3d236631081990f021e5c3ca826906aa061476c843d0b4923564cf815b01d64ec40db8e908adf1e043f181dc899b05cc0bd8075276105960ee819902b61e5c3ca863d0f1e5c5c266977311aa15bcb8983730e3a059419880ed2a3a076cb74826504c606dc9ff813d1cfe23640c2809312c905969c587a92e2e56dc54982a9107e05940b18e5bad3a367a46ac4cd03ba0664ab6977327161ea4b8b815b0c7a5c4c1c9871d04ca5ba407780ed2e1656dcac68a92899b1e040ee8199133e056cb5b87970f121e54bb0861f099a0e245e0876104d209940db81b904465bb49d8868b06c2209e0ba8daf0201187e0cc8331273913369c597172e261a840ad96b7133e5d84bbc971f0f520774adb8a930da21334b80861f2e86031c2a593fb03560bd4414882711d2235472d874ea7f7098c31097271db357bc32e461f8f021f8a266d38b15261b44adb97172e261a84b8f87a903321e04423884511ae233437e85a10a6e1d243a7871b0cca155456541dda716056c266948327f656ec0ad938b099a520c9fd96e32c8e267cb5b878f051e0a8c1958ed9184e2c246e7810d108e210c8eb8831106e30ecb078a930662378ca8e81dd054e4f7c9fb8347189a084c30f96f98372098ab07c2a92afe367cacd970d01c256a462653fbadc6591c3c7959d2c1e4feab74c7970f2a188411a96e900d6061241fc6d106460aa447a8835107e367c1a5c15f0695583e35081910f121e3c14782a306f60cacb5d8c27189a1c74b9997752ec630eaa41c99f02b65adcbb0960f071209a40db81b92efa5be43c487810ec21e5c3ca96c30d160d840b481751b5e520ab7cc7810f121d94b7c8760aefb056cb5b899f2ec2583c1c48265044609a40db93b10c4206e43c493892efa0d840ba811b0052016c2fc865d0b9e10fc21c96c307821082bbec7810f121d943b085712b695d863c487950f1e065408b83872b8e052c1b0822301ae034463a93b12efa5722ba5c2b92d6e0d3cb6e81b704d14fee9fd96e2ac1f1e3c9c596e3099a4feeb23959d0d420a3c151832b2d762c249fd973318995676151974a899b5b8c0ad84cd2b3a5c4cadd97732e2e4e2c0ad960f2ef1187e3c4855d29a214b430f85ceae0b15743af560f86e204348eb97430f4e1e3c1958af1108e210c4148831106e583c54983312a3a0a9c1a3821304c606ac17680c30209583e36882a92b36583c181957f068e0384b82826d2b5229b2aced7172dc64e2c3c79761032a5dcc38e971706e61a843d3857d0c7a1e3c19581932c365dd44238843108a5d0c46b9619119a1f6436894692e0a2a4c29b870506625474ace82c4899b5c5cb71899f02b65adc3cb87890f2a1e3c26697132ec2065408b83872b8e052c1b0822301ae03449d88c75030a5df602880971bc625941615761a7165b8cbbc85490d420cacb5d83bf0a161444b82974301de56a4bb08aca899b1e049c587a7133e056cb5b87890f1e0e243b0876504d2099434c8537036e088c9d884cd0326164c44e88d72efa5dfca8e81db181d5dfe9c595b72ef55df618f83312ef71bfc3688a92ad8b1e243c083890ec256e434596c4899b142c2889705099a5d0abbcd73114515dde0c885150b251bb638e857d0f46165444c889b114a5864466884b0e921bb46e757758d3e14442a29590aee74e5454f577188a229eaa38d47128d153462ae94d0a4a70a3c929903c93170a3c4c5576f851e2c02bb5c5832ed55db60dc82689c4b389438051179c4a445aa97c6d11435516ea2d9043013a3dfa12fc1a70346097a618c79d14ca54bc5314aaf955e0a3c6184c5998b22b6abb5c71d0f3a1b4415488f110723772bb4c78f09f95d9e5158adb2b7a374abb2c28f18a5307e1478c1eaec70a3cba98c4d1b1e5c32addc38d0f121e04add5761852229b2b4ed69d105d5bce153810b06c1)) (q (ReplayFast.packedGroup 6 0x1e3c147818f2c3630bc424886b09fe19cc1e1877a9057008c28f975b0ade5d941478c430a1a5d4a28fc56f00460074002815b0a3e0a3cb95845f0c9e20fc5d881910f4e18f43c78c05010e20ac58084ff0a9234a241fc1910f4e193c6088c33010e20ac586871e90571e2431e878f032a0e1ca36811706c214dc9ed90971b25147e011845f004615bcb95815b2d6e001428f8bb12e560a3c327898b18121e4428594972e760e1cbb6451f88be0a3cb95851f1892268ca4b850b2eda0d9c81e456f80460074002864f2e0e56f462c8aaf2b16148c2b786ed8c7a1e3cb94837b1b9e212443592e48adf148c01180050c9e3164b8395bd051e5ca41bd8c4705df142481e4023803a0014327815b0c7a1e3c01182ef0662378ca8e82a727be14042b7891903561bb455587a915aa2a0c54e8ac10b060cac1bd86a10e3a1b3c41546ed800a1e3c1778de3003a008c339844f0ade193c198951d27be140415386ed107d246613482630726240e0ca96e88ddb193c3c4863d0326240c350832b06f65aec3ec8dcf157e29ac5538a9b1086023c38e86ed0a6e559a481c1930f4e15f453f8a7911ab142c3678f56907f2a245518ab106560da4766456f800a193c00e82ef00465c1c62c95bd0add14063c796c90a0115be3d08aa10a460cc43f58a2b05ff065408342ef80460bfc002864f0c7a1ea41778aab15aa2a445418a9d0b060dec41f42ef80460bfcadb815b000a00742b7955903262a342be87a90c9e193432587890c7a1e3ca9f851109fe0f0c46a83670726373c0ca88471092210cb748829114221ac1318595156606ac0dc85370a761a84618891905de54944c248d5aeda5c222b7c02305fe56dc002864f0c7a15bc54c88d506f65ce217fd5b72e0e3164539852306f62a8454a8dcf0e3a0aa4421883706960bfa011c0050c9a192c0ad96b70f121e3c0118a230662547415c8a97070e0d3c1a8826303725c742e7965d0ce60ec449c8915120614d422786a12bfa24a254bd76d0b9e1e2c49c8b491229288e51195b700460074002815b152e2b5453795591506193c55587a90c7a1e3cbb493db179a0e1c5138af1109221ac94a9524979b0dec3c4878f2eda0d84b8e811702461c145138ac9288a2ada54bd5b70046001454b8367158f556438f4ab394ea54945584a9782b65adc002801d004656dc5118193151a1934325976d0a2a55640c9973d0f121e3c49c85cf0e0a2af4bb4851127b63abcb9f4a8d8c9e18f43c78a8914f629dc530808f223e29f4ad484ff150219cc1e1853b089e5c92511d5b700460014327815b0c7a1ea454b8a23151a0e1c5138af110922a6443590ac951b288c5608a9101ce18f4002864f003a008c54b8ad506f61a845378aab2b6e056c3c487952eda09a413281ab04462a340c3818b144e572408b814b01360d8402980d92b6a5bfc9564a8d86f6586c4238849105259a4b7982ee944718f4002864f00462a5cadb864d0c96056cb5b819315322a341b383872dce40f4424850b11422b1c6e98a22951b5db45464a99aab20012546c193179a24945638a8d0b9e1a8488f96bb15662a6455f4bcd8326142c3ec97372e46065408b954c952f2a0c0b2ca7f0a162f32011c0050c9e056cb5b878f126a008c18f95b72a3a0ae40ed80e1ae965be4a4b40238a4631641bd97070f42064c6e788492b7a2284bb38595032a0e1c29b946c803b0014327864d0c96056cb5b80ef01da00740b2975f143624cc195815b2d6e0014325864d0c9e03bc076801d02ca0384baf8a1b126605cc0118367072619cc2278a968fb31e9c2858ebb0fb12a5e147818f0f525b9c42388491062228454b97572a46367a54bc5970b2a142c288853729d630d2499c98b1266173a50dc0eb03723a42011c0ed01d20afc07781730c9e193432596b70f125db413496a30356008c2e78933134319cc227899f851e063c4cf97652eae310cb0a8c24933f063c147851f0d42586c1bd8847207a20a428582ef18460aa460b451f851e307c28f8c4892675d6c3c8c28f1812301460084590a3d059600e80ed01de0014327863d2b6e05942b7879106ce19cc22788d58f5223545558ad515222a742c1883e91ab1ea42be97150a162b1c54d8a8d107f1c7441f47918c7a03bc00e80ed2b6e05942b780050c9a193c07583d702d605cc3c8814b01b203ec361972324e64a2428a96fe8f2303bc076801d02ca56dc00295590c7a15bc32787911556289c56a8a912ed62a723c8c515225915be5448a7906de2a0c5448a7f14f215f43d3964a82cb5c1c62c852315422b1454a81932c290076076817b02d605cc002864f02b65adc3c4863d02ca07741c3856f042206dc12e83651d3a172c266840111aa5cac31e815b000a193c3c481dd070e15bcb5b80ed02ca084412e81b702d605ec0b983651d3a172c266840111aa06e49f081ab06ce24cc339844f196a007420c9289208a4a1c8ea879124c524ce3c4815b03ba0d9c4cf48d5ae0e56f44d0456f82b61e240ee838706ce03b4077817b02d605cc00296b72b6e23540d581b7037209741b28e9d0b96133420089331db2556432787890ade286c548950b152d3b665418a891432565453f4933800a24cc76f48d582ca08420eec269036e23520b2c0050c9a193c07580ef07ae03b40bd816b02e6056cb5b87890c7a05940db81b90ce6) (q (ReplayFast.packedGroup 6 0x140612c94ec891f1a54b974347a0060202182d05704b2456a0b2c16515f60dac58f42bb8f1e17e4b4d96ca83bb1b3c64f416586fa0db45ea4161843a045c1c3836281cb1c6c08785430a41038e05b869681c3374c9fa8b7880ef0dec1b48cb880c31a84351828f187d008e0cc87810f1e5c4200ec1b7042100160029517000a193c325815b2d6e1e043c4878f003a008c1988de301da54740ed81dd2a120d1c9ef850101c205940b082bb00c20084b6694870ebe0d9c29b83052eb65d6431e878f051e063c3d4832b184a26544cb8c2f160e310c5788583021a2124421956b0f9a324443587210e46038c07280a100ee3254218430586621e3ca8e80ed0c9e378c9ef8501060905862dc8160860b0a3c22f81910c9e18f4182832b0ade17d2182c7a7180a3024043850b10cd0596070878f0046378c002864f01da0cc4a8e81dd27be14040ad801d0c9654240ed87810f2e1e243ca863d126a5c1cade8aaf2b1605849cb868b0ebe14dc0c8828f0f5e581c62340e182b6007401180ed03ba0d1c002864b2a120cc43c7951d054e076c6f187810f2e1e243ca80e102ca5d745418a9d144e5bf40b093970f520cac0c5868b07421d7c42488430a6e1fbc41b957327ee2adca688ac882cb0384002802301da07740ad81650fd60cac5634165804603b40ee80e1000a193c3c78de3066254749ef85010c7a05920eec02306621e3ca8e801d000a056c3c4878107120ae4bb694870eca1b1426d938481c3008c198878f2a3a0a9c0ed80ed1bc60074002864f0c961e040ad87970f121e5449a97070a4656f407087af032654241a387eb154228ac0b093970d161d7c29b85951132226c41b942127ee55cc56694d115750586b5b85b703725b741314023800a193c0ad96b70046077418286ed02c25d74bad9757091e525a1a3c195071a0d1a247c3230da218f43c7828f031e1ea46128c2f2a460da42c183a12bbe211c62588312afe310c247945082c3056c002802303ba0c1400e81910dda0a3cb95851f08be193432596b70f1e156407781610ade373c81e88430a2220dcb4c84fd182a3084acd9497091e30da2b7c3670ef62c122acc7a70afa18f42ac850b0a22308c60b8993186a0da4368949729a2577c62045598f4e3b5c2cb8369113a308c6098969131d147eb95828f0322193cb5b878f13163014a4b84590f221c140778c070a22494c76b8b0106ce1dea1a3d6e904c90c160ee8023000a193cb8395bd155e562c291863d0f1e0a3cb948c29183a0aa41b48dcf108e2124418886b2afe10cc7288c4683bb008c00e80050c9e056cb5b863d2b6e077428f975d155629bc5488a83153a160c3d486d105520da4aef8ac90dda525ca688ab70d460c14b8486fe860b1b443d488d3060a20b441b826d1b3e057c1a3451f83ba56dc011800502b6147caac81930f4e193c326864b2d6e18f43c7856f0dda15640b087eb074240f4424851110d613fc534901715491fae1b38a1d0ef7240c132456f81de156628a81930ab1147e327977114f2064c326864b2d6e1e3c28f856f0dda058453e85111dae0d9c1b6826512062862376c64b0372098c11a80191d2115be0c98a7f0a16156689683671dad147e48a80ef14361564a4b41ddab6e008c002864f0c7a1e3cb838aaf14e6148c5508a952b7a023c3d7819305520da41d08847109220c4435957f086639445624023803a00140ad96b70f2e1e243ca83892eda521c13481dd2d8a06dc011975d292e5b0c345947502d2209a011c0050046056c00e83892eda5b1428f87a703221e043c483890eca14dca438699051e5cacaac8595113a229446b884b0dda2bc42b78b028ddb1e9c3c48389290e1a64600856f8da2145437f451f804600740ad8389000a5db4b62864f2e0e569cb904023803a00140ad87890712521cbb696c503ba56dc011851f15222a0cb8e8a270f521a245789769108e5c244b48ac08a3f147c3c0815b003a00141c4976d2d8a064c01187a72b6e1e243b28537290e1a6454c8595113a145446b83bf2a5e1bfa28fc01d000a056c3c48389290e5db40ee864f2d6e2454a4b86892ee25da446c402382b6007400283892eda5b1432797070a462a54ade8a2b2e06379a00ec0050c9e056c3c7801d0046147c48c856f0662378ca8e93df1ae219cc280844f0dda1decbb2975b0d420cac415477b8c7a0644147877b06561fac350882b9f16027482547eb865630ac62483690a1640f23bdc7a70afa302460888d518051bb6b838c59051e1e842918c290fd64e7c585456f82b6007428f8919037206ac01180052d6e15bcb83975d2eca5d6cbab9497064619cc227877b2eae0c8c4cf456f82b6007428f891900460014b5b856f10561bb20b0c70502c120ae2748191037218f43c7828f2e565564415883f0d420decb0d96bb207a210c288898d28a2525c2478705186d20fe3c78c2b13460da4a4b903d0a225d02415d72b051e06443c7898b18023044a4b911f0e0a301a376c0050c9e56f462c8aaf2b161bb4291456f8046056c00e851f12320014b5b975f0c96193432781b9126606acb95856f1342525a28fc023003a0014327815b0f1e147c1988de32a3a076c07083b3126a262c280975d0adf0a3c4d189930a165d4a070c2b92d6e038228fc023003a00142b7851f2eca5d6cbab832310561dee32797590c7a) (ReplayFast.packedGroup 6 0x34a635886b70ca534761cc86dd0f31328e02c8ca28b3f06642cf4d0d8db61c3265cd38d03d5324664882eb05ae42c265ad1e123c60fac7ac4cb3a0be419c1ee9082994718041e94c9f9a0e0f9c6854c958dc613fa648d09505b244ca635d549058131962f1962898b31a7cae74c498d221a343cc467788d619da620c6870d0a1e621c2c189070a01e409b4c378bd21b1a61ac0d501ba52aa619c7a10a8a1a9438e958f0b2130ae36c86d70b9d2a6e3738a9a983b0cd447d459d8ace1672609c6db0e152f76b3593d9080d2f5e36e8e3a96d31eac5b44b798f621d7a5b4c19108c6165a585c63713620002563c6b110ad2afe36d84fe955b124c29a449796162da41478a4280c315b464181970b0a307c55f849700c203bc55695c90b425abc08c877f09fa30146bd80d7027a51fc2db83c1158e2cc69c58513161b5d24ba14aaf879e5b2c2e4c5fd0f310186b57806080ef3074022842480c315b40cb8c0501b215b403b8c8300c2065c60280d72a8617242d983cf157e307cb268b7880c301dc24b81970ada320c2c28061022e57240a680fb1825018603b85c9157e065c2b68c1f19060e440a88153022a044c06b80d9045a1b0c58683c10b6616dc80183cf058a2f745578b31271601845114b0d990615b403b83911bb2065c0a8811502a6036460f8abf161a08b48018bd717ba4a6203bc56d032e125c55f8c830b0a01dc2d08c050f0a30ac07d8185186304f41344c2b832e301406c939f185501de2b6953300ed30ae0cb8c1f186101de2b681970b922afc60f8c8300ee51046028b7901ae0f3c611c5b3038501de0d184970ada065c2c281b9036e0f0403b81192b0e109420993b1030a1e142d04077836e06e41e081970ada307c55f8c8300ee55845bccc2f1eb901de0db81b9078215b40cb959f092e2afc60f8c830b0a083c2d08785180a03ec0c2813d158e5b5c586837b00ee0da42868cb2958f1b0c586938b00c244822e4c1970ada11942cf4497832e15b40ba939b029a125c7e984650126025c635842318460ec463a81a304c6372224bc175155a172424b801907a12ab62b694eb032e053455f8b78892f15b40ba94eb032e053406b85c900d603449cd8367157e307c64196050b425abc3cd877d2af6125c615964d04c6400c5ee8acd1cae2b1c5564c2ba9d630aa618cc2f0d864e2c6148a9300c20c8c9444c2fad6a4e2a2e4cabf0136014c2b69605273617241c68c23032e05d40a680d729d62afc60f8c83185659341314c2b8d865c2c9c58c290a1a5d3c030c0612e4530a6b239716983b10942f58c1c96170a8c1488a308b9315b42e4939b2d5e0e422e4cc23032e15b40ba814d29d64e6c64183871dc22c2c2e48c29082e57ec39a8dc906ca31d424c80532c0930a6641856d27360e1c585819702ea053406b94eb18560f042dd85eb185130ae2b684248b9316d42e49543185331d4028820b1c1d308e0cb856d02ea053406b94eb27362afc61083872a1a16d43138c1c984308d4b3885b5183b0f042124c09aac209f432d96ca957f065c2b68c1f183a069c60480d701a216142d096af0efe1e046108abf020e4e84585810701d6069c2b78e2d23552afe13e80fb157e3054ad681d7067130860d38b0b2955307e3dc85a0983b065c60480d701a215b42d096af0efe1e04b09827b157e52aa60bc4a909824daa60ac0d701a20e6ca558185022a31d2609c2111c1d30262b68197180b512c0a64c01948a2e961518ba4979b069413f4bc1a89a11842298a7a976316cc1e04b79832e15b42cf84650b421e143be877f10e6564ca28893f00a616fc04d957b28fd2d26198939e961b1b0c2918a95161a325c58fc2a315112c36289869f161a4b241b78c64961b1a7c289853f26e52afe1d783ad2d322afa585c3b1075a1092565c46508912ab65618aad15962b641e284710a7e4c72583c5bf0d892c0e1958c78959b2b34151829917c52c0656b829917f52b3655c829b14a52b1e1518299031e2f1c5f58be317f60cac351975107412afe2dc85cb0d823d74a0b86ec956714144f544f58d9e143427a4ab1955e0a1614d8284955f292c1518bc6954716fc49f4159871a1d9a0abc15902ae396a1a5c847108620c441b834b06052a862b88766953703e46d593dd132a469a54cc7890efa19c254bc0ed063916960cc87b90b492a5663c82a314f92a360fd899e94474ddc1f59324943b340468685431671286e01a8d54934706645e049a18c925492248c6df0921267e2ef8d1c8e0b1b7c38249978dce34c24cac6011e85263e1c595b88a3715fc28d498d8afe5552412c1a11049262e3d38592930b5b54133496992d20964123912492d34094121900692730fcc1ed931691e723cca5284bd0946440a49ac1730a6124ce2a6888f10a501c6038852b024924a6289850d19c12466192832f194517ee2fd81e4922b2d5c1938b46920749ec7c183fd250919762fc84390cb92366b6b929891ab3bd41fb903e90cf0fdc1ef932a907f129c25c9366905712fc25b84a521fd209e26084a91fb11fae88e93ab1e491f362f091948f2b17649bf47918cfa19fc7b6477b8cfe1ab2390c67d0d591bb62fa89eb0a0a27e22fac50d0a262782245c48b0a1a14545ca456fa762041a2acc4a309763f6228fc51f25f64c2425292f28a3f147c25184bb26d9147e9bc84af26c1)))) (q (q (ReplayFast.packedGroup 6 0x347e3ae8c36843308fc136861b1a3e001c10c4ebd84a2500275bc0a1025a0002751c57109cd086e30d821b278a3d5a73dd0e1097e4c1a739c289053a29a26aec5c51ab9399614f8289053a29c2730d1490de24532726c651000939063bf96889c3b4f7c9f64e0581de37d636d84fc982740fc6094de98f6652ea6d9c0ed2361365604086709b171b9ca704d279a4e45a26aec22111f1159e2b387b50b41207e40a881f054934e621a8ca2991b179c3634c1d8dba3072636d3b91b3d26ee367850d1da51e360868375026d10262da85c50d8d0f1e14f82a3148d099ea2386c0839307246ae424589ae370a0e4cec3039236cc12c803704ce05f41cb839b03de267c3ff8807278a1f747188de92ce2596473941c99a7208b40e48e1d1aba3b0c6c9825d1bd205f41368dbb278a22d411b82452c8a3af2133cec31aba099c6d985df072e072470e8127072609141c782370e7218e445f88091bea267a133c39703923874093838f04ba35746f48e410ba63af2122c3970736186c30c8de92ce239ca0e4c16f02ee0d9c0e48d8b029609140968d5c848b0f1c1b3878d0f0a1d9420481c91b160d9c1cb839b1aba3b0c01a825b1cca09146d98267281259c44038e730fba5962122cd39045a09142c3c4d72c9d102612281c91b160b446ca8e04878f07246c58367072e05bc0bb8d5d029604b4156cb212c69091676483670f1a1e143b081c91b160ba40e48d8b06ce0e5c0b781772c6e35720e4cd39045a010c0e48db3078e0e5c1cc95971c0a091476482d306ce1e343c2816f02ee3adc3b1874318da0db40a88b1a848b34e411681c90b0e36ca0e4c3970732565c7028d39045a07241228eb7083a3b0c6ae8e730bbe00dc20442459a7208b40e484dd0bce0e5c1cc95971c0a0b3c3c6878502de05dc29b85a1055a09143a28ec2855b0d9c3c687850ec9091629b86c718fa324c34485390a6232320e4cec90bc60e5c1cc95971c0a19fc16783670f1a1e141cd8ec30ec235743a08c6d006e375412289bb18c2304415687ff101207246f44e47898238220fbc26d03ed091612282cf278a1ffca044e41848e05f41cb83930e72394c45a93c51c6309b46dd4d399a720fdc75e440980ca096c30c82cf281253bc3ff8807278e1f74204807f0a2e0dd46e68e311d4538ce15492008b131624aa74e29890a3982163d549058d384e3dd86769bfb19f405596489bab178cb434da18bca382243cc8791135360639a8edb024654426bbc5b30b7e1b1a0abc37302ad354636e8712977b177c5de4d2b829209a2693c1ab1922489416a90e49a47556c0004d138bba175c2f0937e8f9b175c3e64bcd894612ec83f4bbd806e096476f4bb3834e2f325d7c25921c52eb62b68d80975736ac4ca899692d30e6c3dd86510f310bc6195837b0d420bc2309d4970ce108be4b491e522ce0904831422d9a2608bc6ea8e471cf636ec9e288b50c3608b411b8612845f35445d5822d1aa25a4411b822f1a5601ea117c22f0faa202c881422f851235441178bab813a348a50dc035025a01fa309d6451c810cf62ef8181133d08be6a8839b072e59c4714822d046e391c1178da1133e00dc157cec7100d08be1cd83972ce238a47238d510c3208b411b825d1c260abc6fe8d2b045e59ac72687df117e22c2157c397073259446ca8d271c66393450d8d76845f0e6c1cb96711c52391c6a89691075208b411b817d033a348c69580492cd61f549e387bf1b3e02bc05485171c6637346bb422d97560a441cb839b067a08bc2e28399045a00841638dfd1c8e3544129946b1c520ea4309817d033a1e5c3c28e410ce217dcb2285d317a22f5415788b497570e6c723833d1aa2094c1cc8bad072e08bc2e2822d00420b1c6fe8bbd175d0cf6723839707320e6c6ea8e7b047e2ebc5d6833d1756565c1548dfc867b0cf4709839907362eb41cb8baf1aee2ecc6fe8bbd85522eaa5d9c78d072e1e141cc839b2ca236547198e4d07220e3c259875f0aea2eca19ec39b072e2ebc3c6878506ce0dbc19e8bbd1bfa36543b0510382fa348c0fb8e40a1c7438c88492fb09624d82871d0e3097a129c97950ff936258f2390d695019906ce2f181b30e4142b63d094da89031ae442b434b8cfa12020abc71d05520c8c368834b02ae50da84bc1990205055e19182a902ad42562a4818d2b21416e36d84f8a07f1aec35985ce9e0b0e6c32c87989ddb3bcc78282d71dd926460908990a04b03bc80bc1950201401e3a48c7b2dcd3f4e3bf94509f3f0c9caa84f57916a37ea4c8c11d0051104620889909e870664b004f258aca32f2543ca87074116763da859c9dc315942cf4edfacc2502276dc1232a413b6639687310b9d3b5e3d986749d9b08dc6c94ebb8086134c1e04eaf89823ae22a7cde7025e217c448854e9a87379c023c04710c534ee69d8ebf07f6350a446c403111a394269dc3f907fa34ea74ec7b718253a46220893e9cb74eec35294089bcf160c2bf8de69caf133ca3f4e518afe15f472b4c5b8afe160433e847a8a9b15fc2c0867d0956153462d847a8a9b15fc2be873f0956153245cc57f0b0212bc33e8e511171395e39f854c9ca3533c23d44038b0615fc30c84029bcf01942024de3825e153a6ecc405111b4f1c4464dc98f764f520acc57702b1367e30c84089b2701149e04d558f561652698c19323e5) (q (ReplayFast.packedGroup 6 0x30c1b3853706561ea40c583a1108e212441487ef05e2251c419850b12de3fe4502401fa06a0d9c29b83b10766204c18f88e90186052400f8335129a07bc42487ef2946251c4ea8edb140507be6e793e915e2282c508879b1345007e0a480c3063e0d9c29b85cb003e17049d68941066e07a42b48955128a20cc3f6882903de0bb2419c3b10766528c4a389cf1db627ba2b4c01f0b8207a485b85692afe07bc4a94569803e17040f483670a6e20cc41687ef1086373c4b78569128e24ec0f7c1fb03de3cfa4b7c3670a6e1d6c4d1855d129627f44a3c18b021e04d24a0c36713f225344e490b7031655fc419882d0fde210c09c81352946586c125896f13aa0e2450848e990260c7c2e585b929121d743608ff7295223a42b4c3671ff227bc50289c32afe20b44218dcf27d227f42b4894691d340d440994890d321d742e585b90d823fdca54831f06ce250447489fb208255fa474c5372d76403447488ef1062212cabf93e913e215a44a249418a6e272cb5d900d138a23bc2b4884b27d22502820c537105e20b446688431b9e40342b28a0ca01b1c6c3d187489ff30ec41d98edb0abe0e4a7fbd4890b9616e43ae86c1004e54fa409d0351b620d9c2e58027075a0ec41d98573226a0b0c1628edb102627e44a289ef225a1b744fd8ff729124fd434c819913e25434afe4ff793de251408783ad0762030c26d870f2bee1e6c4f8950d23c9204e2e58027058a0d3c19d83af201a120c4098ff920da41fc854912b20820b7c7fb50a9875e0ec487382df24d541fe8e982df215141b61d683af24be0b7c86c4ff9875a0ebc8af83f322e1204e1d683b309d644e440983ad07620ecc16f8ff921b643bc89590aaa01b172c01382c5069e0cec1d683b10766403483684eb266641fc8c291f522564bd2836c3ad075e0ec4988906d25c245d48f5912b80ca00dc2f282410c3a45841dc500d875a0ebc1d8900d2256178c170926b2082474c92f80651c12090430e9161ad1a213a895c3ad075e0ec48af916b224e40242f08e09109e4f1411e9448a01b0eb41d984eb22720b84409d161201a44ac4099182a2730eb41d983db24c144d681a83af0766481489c90b709b648241709134a4130ebc1d9923f09d648ba902d03513f252a44e083ad075e0c8490183db240944e61d783b3216642dc16f9135a40a13ac90450b7875e0ecc89c84eb226942ce1d783b3216e13ac85950359b6248f481a921ca45315944a5521da89a26a281ac5cb004e40d4161850d0a12148c4d583350dba57da81ad21b075e0ecc28683db226a48a481a922f0bca19f4a5e8e08a4370eb41d783b3243a13ac90d53eb875e0ecc9f580ed13c2040c0cc95118a12279291ec5cb004e16e43ae84830d8248f41618335020948f62e585b9075a0ecc36094a513525444275921d07e648f2a88c3ad075e486c1f9922c9b63127c01383ad002e0ecca888db111e5544624f85cb0b7254420bcc1790f31120e26d9532881716042bf8482801b0034431840a9a43179469052f78faa4a269e383a696434bdc98f83dd26dd26961b689a4855b0ab4590520ba4160b5c944554d81b21382a9fc335058554ce01380171b61060601885df030206c2a97c31f020954a604e87d780ca01ec3e2c7d70f8a017aa92c2372769548e272875d09c1548626d8424aa231d7436354ef86620b0aa76c5e5036150e63c38760a813119c2c944ed89da14822c9c3af076250222a0c549031a1e8428185412872164a4a7d4ed29de253a4bcc577084925be1d883b3021e04344bc8edb12dd54362278420a9df53bc50655098efa14b2a77c53d14090ac66e99049056153b6a7685430a9227f2a76c94b0a76251aa70c21d04c9536e1d683af1eb953463dd9528a99f0664af354b7818e1a94aec54af8332307aa52c6db2d31505e35c9416a91b196ca46476f878a547c284876ea91b0ebc1d880990899520e2e585b90d8d51fe9af92f7095e4dcaa26c3af0766511e07784faa88b0ecc28785130a0a282c70289f0a813193c222476981321da289dc2e722755006b6693df01764f3a9fdc5b30b7e184a9fac3352aa54f869d79582a7ab2d5c1958b44a7830654ae442ad87020ab2590c2ad164259029d5c1952be14e762338ca2a72f4e5c5d08513171d4e5e28a850f17254e4e1b7977485b74a048c082db25794e36651936d88ce19ca9b0c7b729754c76394848109354bce009801102820492972ce0527be52a2956c36f1a614a6645095e2a52b08741c98268a4f72dac1478a44926314544985273ace21092929c45f244b1454195903ca4030e1ca5b4bb988762ee28f9c11f2ddd47960c6853d294147861b7960c9a4f15240c6948c86af18941ab82349923324469351ab947a0a8c8d551d594660a3c5ad51ab972e0a7456151a394960a745a24f57a3463d5a8d3c6890d8d3d5e7ab8a84a137442c84d82d72171468e14f82a31465459e5c2836f1751453614e8ad8852b291414a8a5c8d2f1df434b512d8dba57e2749ca5b1d262fd2892c5b52d0144865c48459173d447e514828f161144762b093ce849b093414351098d621adc2e75103a3121bcc8c650e3881e0f5a7abc29d16ed2b5e56b8c009d9f065460a810295af0a7c14e8ad696032c0414d8ece9dbf2ae414e8b909da74e4cb704ec98a22140c5cc4ec787260992761c25d0389) (ReplayFast.packedGroup 6 0x64c9c94017802e536a241c195029511463dd9414876715c421243b18f6a268a1d6c7b3062f3934338408b86f60cac6e740278c920c5a00bd44d002e0eb41d9808b09d6129ca57894b08a2137c27084830d32030c4d58a0d0706009c4a789fd128e1fbc476900c804f13ac00b84a7295e11442418a0d0116252c4d5838307660eb427080c309be1a642e5802707623b6c29689d1058a52a44e282a91bba20ec4148a0f063e5162228c4eb002e129ca5789e50a0a1142253c4a70dd913ae28484508907005ca0b44518116005c1d683b10766251422889e109be138434c80c31352120c4f8818d09d61ae44fd85490f420e0caed89ef1db6273c74b8a4f29520aa44e044eb88a22784253d6b109070ecc00b83ad09be172c2dc8199183e159c36044518116251400b85cb0b720ec41d9849f0a1e27c40cc85a1183e1e6c3be87b5031627e429689fb0d7e27bc1c0854b0d3e20fcaed43af894e4bba045c08b0906005caf984510a0a005caf984832a21022e241808b075d120e00b83ad076655321d7c4ef00c227c2126c4a121b5059e190961a81171434559401f832a52040a54017802e513427585090115005ea26808b0b1a059cb5885cb004e0b0c00f85b9002e070c2768333020a136c3884167a89a022c12681672952142427889a8849b5134045858d2d620ebca2684ed0906022c2b4824d0a1227ea126c01f090613b41d785690b260e0c1264593937a0e0412645698f621ae4ae8424d8b72005c0e1833704990ebe241801f02ce16e400b81c3066e09341bc89a4849b0eb41d7824d24a113b604584ed0ad2513427745698a06142c4f544ef93c214444fc44ed81161634a52850908a1120e045801f090615a4a26850913c1120e00f85b9002e070c0b383370e2216e400b81c3066e136c082416781161634a2696b08117022c2b2944d2d62059c00f85b9002e070c19b84ed09061c42276c5b9002e10b60e183a3866e04120b3c08b0aca51344f8816707460ebc126c3f307b64aa20b3c08b0aca059c50685730702252a0b3c5710117022c21684ef0b2613b429b856b0aaa27b44f1871b021e14344f585a5070211ac232824d124227a44eb818b0f5a059a216c59309da007c2e580270b72005c6db856b085a0b0c0e1833127d513be27784ec8b27141427645698b96009c1d683b31b6e347c47944eda89a1702045d44513c9007e04585090ad213b404584e9003e0a9c1d683af2d6251143db89e5295215cc2ad89c5129627f4073810f0b8e164c4ee83c50bea0fb41fc92dc8beb0eb41d7893925a9171e2c0844f08ce277449683c50312021c3fc8869134252ec4cc456989da022c00f85c70bea15a42c084e9054e14dcb5896a7288a2794a5485710ae6156c4e28a0d129627f436a879f021e1c6c45788f10fde210446685210702062c3cf93d3026e04d4a29803505b237f22fac5090115171e276808b0a1228222b4c63f0c822774a46899889db022c00f856b054e1594216c5050a1a14dc4f589ed0ada1554a5485a509da10b44df846b08ca043c38d80e7124227a44eb81890f3e059e043863f02cd022ea26856913e2022c2e0c9e10a2627e42d2846b13ee0a8c49245698116143c4f044f186422702045c08b0aca5ac2045c573128a007c29b8569054e26a404594a91381022e3d1838107620ecc1548321139e4fa476d8849108a27bc3f788cd0e36251c16c8748803f5134045801f09d725142b989e10ada511200fc08b003e13bc27585730a12252a275c5cb0b720ecc2e084f109d60e8ca8884bb09461b1c96045c18b82140c2bb89428b8315dc4a544f1941a140c4f644eb86f626ac28184ea89df15942b684ed8a0a250a275c37b134d10b628289e28117022ca2696a70aca17d2045d44d003e022c276842d0aca2782216c12709de127c01383ad002e10b427580df219513be1c0856b13f513b604584ed09de0df41c0836d0a0a27344ba8ddb13d913be2b2808a89db022c00f8565024e0e8c2758027002e27ac2b59483134e037c41944eb804e005c1d9849f09d9022e093944d003e009c00b83b30116114427583a32a2213b621684a301be4342275c4eb06f2269a275c50306f226aa228d44513c110b61d683b3094e12f494b408ba89a14dc1d883b3011610b44f889ef031a3b6c2ae89cf13f61c746ee87a106ea293c41b80c311c6522434c8748885b022c284842c87470eb41d783b3074510b62ad89fc87474a5c27592928117022c1d189dd291a2664a04829114110e8e045944d0a122764492948d051e264a126c3af076613bc27892a48117127ca26801f0a6e15c4045850913f611441c087af031a043ca5085950186226ca4488cd0d324032045c10f07460eb41d789f111fe283438d818b07021fb412687ef1082263409a81370a4210b401a80ab22a24a4c045884f1b4109361c087a30b9616e42e385c111da1d2c134824d12f5059e2bf81670fea22bc44384ec8fdb0ebc1d883b3254613ac957401fa89a40d46d885cb004e16e400f953313c21fb44f588130d8e23a4161833527d523a685990b705d64822419c5cb004e0ebc0cc93f50586486c1ed8d0a902736c400f89e10ad654423f6c01f0be907be275936a803f172c2dc801f0dd607bca44875d0d8107be00f814903de2514285922883df40d40f7801e8ad315c44fd41ef8292))) (q (ReplayFast.packedGroup 6 0xdb454394a293fb06546a7810293f7000c4cc83d293f3198ca0149f7870234c24fac463170d27c62848ce293df043c8f249ed841e51024f5cec917411cf69e3886f0e7926fe4df85490a762c4a4f4c03718c90d2e6cf800906951dee2f182d70ef527961738257035e201440188c127f2278e35685af1161278609789df813a5de24eeca2d144a14ec51349db87a2180a0bfc7e7117d000e0bf800293b3143466f49d78326142c367897093ab2f9c29d8bde8a73151429c8bf2921b52fc48649d385222c124e8c9bf1925273e3c79610939b0cd46a849cb8ada57ca4e4c6a50a961d2233ac9270ce9271e496896a938b5b7c175914093870a3c14e8b66938326546d5481f8bd6550a079c81f01e613ea4dfcb150a86321a4dec7bb0fc526ee367850d225126ae20393b9280926a6394918a934f44149c190de92f70654a7580d9290124162a1897a8abf394c9dc965a85075adc2af8283120926961ed906893470b84291499980ae34d24c9c951029926460ca814e812f025c014498d83225dd24c3c3272dcd260624295a90aba57724bdc10f29724f9c9f4497788b64862157c24b013a00c41578a8c903f13e46d586df058508f611e881f1b7525d63c787810e1925ce2a985a102d656a22fcc25d1b2517262fc85c892e30cac88b961a802f005c767496f802e44224b6c01727f525ae00b958892d3005c6ae4967802e304a4b1c017207d256600b8ed88c27005c3094955802e26424a9c0171869254600b8bc8929f005c615494d802e30524a5c0172a4d251600b8d288adf005c2b744cd802e13324a1c017181d194e00b86529283005cb04493d802e38b249dc0171c4d24e600b8c74926f005cad5492f802e570a496c01728c524ae00b957891ef005c47b4927802e525a47cc01711f1249600b94349247005ca124155802e0552490c017283103c600b80f0923f005c9d8491d802e4eca014c0170051173e00b85ce8ddb0e049f48c7b0dd9246e39f8636868f09cc1318346922f16bc46f49118792382c2c545f58cfe17d2484d3cf072505e635285450e9105de0bb81788e9b0e043a645c7896e171a483c7a323c124061c4953a91ff1e944dd48f38e525c12011c199004500fe01f94ec91e31ebcb1c47cd806e37522f0c5e11c8d17962f287cc8b0b16144b448e9823a2ab2457c6d7158d22b669d8d82913f34ec71748879a7634ca434cd3b1d2920fe69d8e8e907734ec70148339a763792409cd3b1b591fd669d8d5a8fdb34ec74d47cb9a7639aa3cdcd3b1d111e4669d8e9e8ed734ec74645bb802e09ac04194aa8b730634a50451b8a86576a011c0231159009e284802684eb1e7413a42fd897e20fa12fc18b113d08560d381a30b72020c17e825f042a146a12fc25f0abe24122dcc2fd06d60da412f89668abf0a3c04142fd850606a40d382fd2936097c4b6451ba3ba448a17ec2fd05070a0c04144ff86d20c8471942fd8352069c12f898705fa1f2c1c0835d022e24f217ec2fd04be157c19b85cd0b76259c36084ff0a35157eb5482fc8a37020c0d281a70a3513fe27f8083034606940d382d7224609b488a451ba35a09b48ef44ff810606a40d281a723a209b48cf449b9a76386a1a2c1190abe53aa1a1c86b2a950bf60d181a704c2254404142cb81de2afa14dd0a1059644fa041c76b0f22126c041881308d9020e3b5834301061fb41a28459102624ba041c3430ed613fc0d481a5034e584ca0582770f1e18f43c4892f010605d40bd890706ca1eac17e829b12090bf60c9891b122e15f428d82fd0fea24dc48885b9064234c429d85450f351fd60c9838d1222240419082a9021a34c470c85470a7a248c3cdc91f2b52249a17ec1a9034a069c90991db05fa469228dc36704bd13fe1a187f50ed620cc151833b0346069c1a2881312b213fc1b382610f3513fe0438191034a069cb0982770f1e18f43c4817502f6241c4e384ff063e5aa227fc7af1b9e34c4424853710d610cc21883c3080213fc29989f513fe1b54073851a90671dac15181a9034a069cb09940b04ee1e249c889d2868b1e440d281a72816277a1a1c49b0ed6204c50382a312550bf61a1834505f60bf4a184813834a069ca0547f58ed606940d3940b0fe91fe6288949e8feb1dac3c887f50ff21fb4497845913bd1fe60d181a522311fd624d8a07054224aa3f6c49b0ed61e443fa87ed12551fd624d876b0f22118c22d89da8fe744dc8a282cb21311fb622b891c8f970dbc4b6479b93020dac4e947918132196c5d9449b8ed6584c0d281a704ee05b43c085a10ed6584c0d29583034e09dc041816d0f1e241c3c8863d0b9a00940d185c3034e155480196b709365a6c482896b12e625c44bb85050fe51e463c0956e8ed75adc4b1829912111d8e22f8d308e9f150c4a3474d8a864032376c74f0ed61d3235fca45147a142c5204495847e1252324d4990f9519063c88f750d063f622fac2d718c9172e2e583e907f64c522e5cfc907c23ed22e3c4bb094a4bba2e0c4b7096a128497a444587aa11122dcc917122224dc48d96151245125e73284968b27164c1bd8379165d164e63e8381162115a676f82a3053e28ea2b3c5671f1a0fac94e456787be0f747cd44f3833215ac60f44f18f6e1c32277c7890ec513b61fb91e682bf13cc0af94b889d71e9c2c844df8da20c9c37f44a78e3a) (q (ReplayFast.packedGroup 6 0x24e44dc8207047116262c486e30b9d209684d882517da46324c4c3f3134909260dd8de904910d561fb83eb25ae4b8425592da849309240dd826b010608ec11b94bb072a0e440ca822706aa37e449c8105047608dc1ca826b010606eca5d81951bf224e4103950527a125660c8898d0ee6369228fcabb064e2a2a142d6f71df909260dd8de90422082c13881d703760e6c11d8237072a0e441a7835504920cdc0ca88731b065584a5d87bb1bde1b0c9d48c9f106906ee11b8e890376368413580830476256410781d903ae0a1428f827b0f1200cc4ba892d13121a2c6e3451f93720244135808312710a1614282371b26147a11fc4ed047e4b7a6d0c2371d12364c0dd839b04760e3c1ca872b12b24e1c10781d9131209ec142817506ca147c3d88243016a26e228fc23716020cac28f498984d6020c0ad865512f325bc4ba4959846e3a240dd82071cd609e246ac9591311147e46a82531dc906ee744823b046e364c0dd851f071651ac4bc451f8a3e08dc11d8391041e089c28f81bb04d6020c0eb89390209147e0dd8195046e3a241358083040e0cdc0ad827d02f602544a6810083773a2428f81bb041d2f363d889a883773a2428f823704760e3c114834f072a0a141358083073607641398bcd008206ec6d085cf16020cac7678e9e979b3a2428f8237050a4ed42f4871116020cac74d451f846e081c19b815b04fa05b40bd851f0082040228fc207046e0cdc0ad827d012a05ec0b68b0104760e3c11382851b2609ac04193b512d617a40808937016e2b3428f86a304a641945e690869d3f3a7c9334ed9ada215842134e9f9d3e0b649078253205d3b3e3ac8a869d931d6c3cc4e9ba4ce3b241298e9a9d93411437890469d3f3fcc12990c89d37575c9434e958b920f4a1efce9521c23c7c1ef90ea9d2b3a541fb83dd1e253a5678883eb21b13a3e7bf927d07d649b2370c6e50dc2173a4aac9550a653a3613580830cb219544b186669d1318ec70683ff275139c616a920e8473535465182389cd70cdc0ad4e658e0e1c243cc4d8384d6020c13882271b05386e79a918907ee458a34dc3ff07ce3bea128c0c10b7509261358083073603ec07e894d030a0d541c7423b846e09246c9869b04a2093c11d469b8d36386a723ce7120ad08ee831823b211938ceb088ef09c5b01ac04d4dafa4a20fcc92b4d5b9c5a356c96886f52589356e37986f925911e5e3c287970ce132d6a5880ce89db32d46ad84ed1eb5356e1ee83df1ec11a6e6ad82530d36415a6adcd5b259d159e2b38daf252538be84193ef20bd235646a90469c5b497492c86f124ad389e20f86729c373e741298ef69c07380c8294e1992ea5842701c0a1013a3e4a6fec5b303d1379616e85229bb71ec43b04dd58ce633526e2c7870efa1c326d8cc87213136be95483f71f1d21ce0ca88729b5b03440a74da1929e24926c1c91f155d35769df81ca850f2a1c2e7424984920a1a6adc3f7253d3546183966492a325440c24d45816a00a269ac5e709a2469a699d4672ce934a633293549a3b24843af4d0b923e4ffa671c5c50581337e8768999177d336e211807304c532e69c5850d2e15321e16f82e3230106b6b2981ac990b1d143a1935c8a6b14d45444c7f851229ba63dc26306aa09a263bd41b123511f69e3886f1b3e002423e4c13806e4e9c5dac0372cd52e1e36d969a91a7096430c833c906b20d4291413b8c3204ea454d17b26a20b5c91b4883851e2d8a381ca410a1228f2121ca0905850906381824320d609048f442438486096481346238c46105a43dc6190752176c33e940f280916c69ef94e72d650d2e2ed86190752146433e88a90b6221743e3834a8e4300d4390966a906b14542868c7e904b426c17582d5248d1c3e38782df059242d2387d0c305aa481a381d00922e6091c89346d7823e046c01446458e1e1b5c1614643976a115422f8b868c0f3ef41f5930a867f00b4b1d430388ba23c2056c6cf0f52518460986d3064e039c3228643110621ec41a884b11a60c0cb7395cd0e0619fc056833f0c0e20924dcc16d2a55248e1cc80ed030914d614e82a3051e0a645bd8c9718222f2c29a8e4d0a46384c3d48c930a2a117caf1889d10fa31ec64383671c26324c28a839b137238ec63086730ce2119ca6f86c918ee0ab43698195190a09a407781b7197209f40eb89229973065404a894d2c2d321e3bf94ba98f71c7c18f832718c231d6aba94ba8a6b0a8c1478c9726c23042090c02102424f8c29a4c6b9b8a0d7a632c33718931ee46a840ff929a03fa208c48508213106ad294f1297130d6113811f2a0209ea615c34f27bd307e3da85570b4114a627b85270a5218b63cc80030c5930563da856b0b41304e2c1850d01ce35143694c0f83322fce0778102979316ec13f4bb380aa01440c24695817e1a54ad94b6f8642373a597c06f03092c4e13996d4960b177c0d74ac797022dbc4ccc3270a45000e00189988b93000c2e44ab3800631aa557c0032781005e0018016858f000c1634aad80063c124a6c00312992a360018c48950f000c6204a4f80062aba508c0031971283e0018d1c941b000c6d74a0b8006336a504c0032a91281e00195c8940b000ca3c492580062492399c0030e65280e00193cc8cf3000c33c40b1800602c23ccc0030f310616001818493d727ac5c949ff8316) (ReplayFast.packedGroup 6 0x4456ab084f9a7ba4ebc27c84fb0bfe46c207bcbab03c626540f280f7192944267c2873f1f11269e67682c4875f43748b182d5243d09369c183af097209321d7d383075e269a39bc709150e1cda182c305259d419691c82d522f940ee7fe82d5207107c60f881aea06740cc16b9064a02b4c2416b92229d3f424481d901484ab095474f825904b6455239bc7371cc93b6676c8420829705cc0a54147828e05040c2423b8f1e08ea883c5b3298533b605c8ceca1df193430150ed9c1e4f44a8a4d8f8f0e363a854d0a924dd43ae863914905aa4832871d29504c5188e3a887290c4610925c0d2450d1602ee05d80b917020b02386c7b10e19437e16b9238a1b7098c13483892ce1436634586c6a1a3188c6a68a0ea16f0b4c1739136934b283c4d250b58d721c42859c6b71249189683182c48c4318943108e64a157418cb6650a9a15249941ed9270a1530f9c1f9925e9b430e646d050a1a7c2570284dd081025a441275bc2211d6d2c2e3a2813316152ca637286e721c61b824fad2f9220e131c9bb470b8f0e1df43854487890e173a254c4a926c511665948a2908b22ce24bbd25b2242496c4bb89f4a13324b413e4ee5ab5a24f275bc1e10b9d2bce370894a82d745dc91882d521e1052e0b5814a8017163400549f98ba627e2264c54b099127261c189c882f31e840bc47258e4a3ada4a6c19512990d8e1b18af29c8b0ddc772436386ee0d8a26fc7a909bd25aeb09896a9b2b00cc6ca49698b6a25a261ac0391c8924ee019964491f30a0c49d4693850623e2152c033054917ce02085f286a71a4c1a94731831a504a208c731082123a60488c348e5b1cb4474507f869e16dc12e85b52da608ca502c1c7140900361d4800ca0bf0e0ca5b4eb78f0e4c72127c24f1d6d0cf612c833c98670dcc6194c05832a30124a1c1a9128502060198080969b2d3414e8a5284970a0c1254e739ce6417a836cc872c15417e51d828f16c13ee63458fb8962b417c1bd8381162903c618c943301e131ae63581a5062941ae1319063046917ce2f98e7ea0c7098c1a78268a0bf2cf41bc8c92a00f1e74803494ba866252a82ec38927be548a820c25d2db13dde111836499db02ec0c24cddacd626c4a0249d993b233b20c1c021023e060a612d259040a3dda24ac0490bee1252605c26d0479124615f849105812e8e66e90d322ae0b5490a47478f461d1ca1b4b7598a630646288c0b02ae309237ec79d0d421bf2572cb7517460e0c572503f8d7a249a81ac91d09f9092e493824a92db1ecc4b686710c9625bc333502f80de08d24f8c50f0a2a27c2814c6db1b11409e34580f48b1316243cc500b8f6e25b2712c6a10a2a38940454f8f9f1e2f2a804c94f09013fe62b88ff78f661d927dcc68901813e7e01987b71b290d4e1a982c09f2f2ecc0f34db1865236c27c7c38115dd3d6e3d98ed70f121d92782c7a90f462ffa77dc3e31f753b961bd837915fd3b7e7cb92c507fa4ada767d69728052f4e197832517a528160be8a04938327046c54ec98a7e2fba587c17300ea03c21b5c37706fe2c6a1b1c36b06fa2c3a08dc3630236090c1af4dc78586371a650c5492159246648c85150a120c94650449389264f3a5c0c39703092b1e5c08ac68ec308544b7876084ab41e48bf825525753a7e805825720a53a6e98c8e9b26520ff47dc4e9b87c60f947f44e899d1245b48bd83e91e653a2681483fb07c23cc2738c043078213642114e6b8f6e1c2c3c987b70e163a743c38a4e958f2b1c6d8c32f0a4514762ea851c99330cdc1084c879b62321c17090fa98d71b8418c4b358dc2547231dc0610729163e08b839084a713dc3cc424b8c52173a005c00b0a9214ec59a423b8f0e08ea11fc94f0e1508ee31486e082b71cd489740ff8f0e18a2019c23719320a0c33980ff0f6619c4019815b0c9e1934325896f13e6107c11d8e8881ff326414182371d1203fc3db896d0ce200cc3278d9304774ed400783d304a503fe7448c990ce603fc11d82372a2a092c10783911b26163c9ce823e8b1f08dc6c980ff04760d3c7358252849703fc64c823702b619c4a8a877d1d1219cc11d83911b26092c635823f08ce0cc42c7424b846e3a246c98c9901fe19cc3cb863b04a608ec11b8395032a119c1e8824b204939aeb3293ed2ac1387633887b30729092eaa1813d049537f670e93dc9bdf2a1ca1f4da580060f5204dc021013527ae54386c50b661ba2324c64913d5352e5d981e2993303fc6a547558b66550a2c7c58f276a003c0098c9907a5163e2d985b70b1e0f4a31dc00f003251949da4253a5be094c1244239acee0b0a0e0c6d11f3d06ee3aa8ec881ff18ec07f940b01fe53540dd8237194608e40e0823e9b431b843cc4a8b873609e413d80511349262649b8100849716cc4fd40ff8c7652ec3d9877f047608dc07f80ed072a0e441a78a8b155d03fe0dd863b29761edc3d9865104d6020c11d8237049609f40b6817b012a0e5419c80fe849706ec11b8e8903824ebc1258249849226247ae4d83a29639c486448519fbe4bec1fb93748c7708dc0dd8e0e849708dc125825325be070470688510c75327e3d88a0e97db06f40df800f1bf92a2e138831c934b28140f446e3831a06245204249a0ba41841f58ef881e74f6c07941bb837637a40dd824929ae502c028809104d6020c11d8237072a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec43b049a797f22fbc2a18af89233246459d8b410a762cda231ceb317f91166749938117b105ce0b9817b134d115e22c916d08c6116422b916c835b00dc0d640dd97962bbc2a48bc481ab037406a8028923324642a4853d1a1147ae05180a11dfd47a61518a14a28b29641518bf4932f07544cb5121ab5a077c3c7894aa1271dfc84942dba2420b6c16e82e122a93ea6ba28fa92e8d448616d912122893ea637a86f926b5012e10e804a895312a47d44253899e094a8f3c0411419479667682be8caf195c76f51e1a81a148a32bc3f907f63e6a03ac11500e9111e40884470cae0f528efd2b725721bc495e51dda6ae1bc49a941e3a75e1da40f1514d8126194c40844539572114c5525105878e45345d344b3a20a4dcc259935e9a2334449cd805a9447288c7f04d0f83ae343a49ec1d71279476e65184491cad474e49e81ea99f74d2c9a884ab2685259667d833886a30d441c945e5802656cc2df9656821325942f28108a3a3024c22551b1a1960bac95051ada35a2a1422f8c8ea35b118422e8a82a34f0e5c15f51a5843e42e28cfd0e105aa48828c5caa32cc94616ace9712954753545514c099812025404c83d0857b1a4c15e90b8a307328c2b3517f83ae2532810cfe303e6472a551caa3194616cc81051759f5e0b5c7b3448d82da1682128c48d04a112be7f084af1fa12a465698a911505455e097813321a92a7654e92c922160b44923448d8d26123485cc5bb04ed343e139893c86e70dcc1b89754923324646874f5383ea08147a95075831a165a688c21522ae301254eca9d05d20b6490a4a9da1720b4c8694a9195aa2a440ab8a9c951b41d404e8fc8931306644c4409ba7ae283404d80de84a72a341294adb9a220a8c56d4b3f967e30a28b9c7b9047d40be0cb815128da40ba199c20b0666599285bc2a3191d3e8e18396789caf55849ee96649a83082c198966495c70da457149d393a63c9a67dc6e113b12a8ea6a8ca30d262a8c13b45fb83aa082a128c27702ea05ec12840e384f21a4c13b878f0f1216ec05a80e287df16ec13d43eda8a21e4c1af435b87de0fb41ad83f307fe3e8a1adc3ed25d20fd47e5417786120c2c1ad81770309078e4ca81e30bf601442264a97a7464f6c2704a1f88be117452140978ae65612049c093012d13be3c084ee93e31334080445788ae287a4ecca970671209e4ec89f10a26141467d422d845a07241fa83f31a81149e85b96e487db0fec1f683f91f5505160a2813f0309094e72b852704a6209a808cabd070228824d3c07512390d6e0c2835b134d32c659684611441305e096908892cb1794a16443d857e2acc1608ced087a2592413ca8d28ed1a467cc929b07ee4b2a2e3d5d3174d170660b85c086bb123c1ae45c1a5e212ac9834589a6fa4bfc25793648953209c7d284ab1f5d128e1bd83691961123e2e0848f09824042247c5c109524bf21afc0ef09fa1dfc2c4404bad5a123c025435da8fe171c98184a326cd012e1af835d0d22012a297c1190a5d16263c3878f0b11455e0a8811512712c769d682c301d20402038c0bd00e10dce59e8373163942de85b923aa277455c8b982d3227545ce92382cf2319455e964921505ae455a8b6c459144e116c59350938f0e1e3c3c98588817702ec16149d993e22762808c4ab25d939fe8ac9093025e40126d8cdb127a92cd62d985bd0b7e39fc59a4b7196e20db45704867a022219c97083eb260d45ae5958079156d45a654c94868b0b083c2c2516391f62b1a8b0c09d17b9457e3d789eea2a31e9c37d504d9f1a027482649fb800606144fd80930051450e001818500d600a2701ce030142028c77b51298dc223ea828d0510c6d2cbe0358b2e960b18dca0d8b049df31b6c3894e2f9c5e44a478083f31df144a61fa83ff20c13d6e235856b1eb5218643094029ccf1b6489449798506192c326897886ff0dfc7334daf9b5e49628a0cf5104da3d8a89fcf1b098e3f8289cd03d148144d6ac196d0a26702746054df1807237c2876c61b1be12c3e0bd8b0e92a705b44a9814c86ff0dfc1bb8b7a9f2f054caa287669233150c681483582e605d402d45858b0a57fc3399133226a55847ae4585953257fc89981c702fa510c2c2912b020a43b4aff96a50ce644cc05288350ca2544c89a848b052e17cca8e89188b0b1eec0cc85851f2d44d69ce9592a26757fcb5288fb158e44be87693f0a23334c452050eda1da49941ff8f78a1db0fcc1fa8f869e773e2c1758f0c859b44cc16691689e533cec17082cd1e513cee7ba82c91e753ece901914305ae49a25b5c28f16d531de328896a906b2b1c5d588350652122a5e9c031122b177c63b81b0814b0294707445197a62452052c0a508d611440524f97940a3e5a18dcca306353e8688c920696fb010c5064b7396fa0c845b94d6187fe3e82052c0a51c1d2e56021856e814b4db4aff96a5225635840828eab21da328cac9848b275228bc0529067013a3eca5c7c4dd2a412e365c68b950a0a2e3a5c6c5090a1e2e32895c16d293935860828eab052d0c6e4cb83cf1ac217f418d46af8cb61aba894c6db07a90fbe97391291fba0fbc7d3512987fa0fc497c5127a6ea599c7ef51239e6a0fac8b746af813209fa125c41504951aa6738842086b30d6409245ab8d5e16ac354512185ce495288cd28105ae451288bc5431591) (ReplayFast.packedGroup 6 0x3dd41ff92469003267c19e88010b5a5a0a8cacf531fd63ebc1f98fe09ea73d4c1fa83f726ed3d4e98383ff25f92b861c0837b15c13a867a98ea0a2b31ecc707513da7be362a859c77f13b1349e38e83751a4d0556a8186c502aa1a2481a45898b123e7eb15815896e71dfca1c47838f062dca2c4c38d0b11398e1c6962f02b253242c44e618d62184a143cb070bd20a1a13fc27f0ed116f62de85b52a063472729c4652da137166e2875e846700dcb2f82329c6758f44d88e5295ff127c57f46f99cc21be437a919495ff51cc1ae4afd838e05f45a48a1095f7560c2364af986d6356a0bbc17701752bd62db85b31cc52bbe9ed95fb2b452856aa2820c829703ec0a54967810238ca440c1c702fa0694859467792ce2bd457f8af923d22bec3dd80810ced057e46d88811082057a4b3ca1515de3e7c57e89bd12cd2bbe1518afa92cf2be44b3851515dd4466a57875d0e213dae0cc8c1495ff16344b3850f15df28540c88f6b15fe4564452884b23d22bec57f8f9f15fa022c5774f6ba3d22bec3d98d94996b19fc0548cb492cf259c57c4a398d861d4c7b54a3588ca16924e6c6890575259e22f8a148e971d2c3d5913c8e972e7c3d28ba08d57143c61941af8bc606bc40288c10d56588433e9234811f1e8c3a54027850657fc0138a3d2a2e29044e68a450f6e2d04338864b12ce28ec287896d2d4a0c7c04749cd939a28eca8b8027147a19ccaff80ef2b5228fc91d8a331482113c6bd8a1306f214f488c49cda47628cca8b8a410a22545c5208673089e44e496c922f145d023e5198a47147656bc52040278ce611ac0478a4514821e9c4e68a470f6619c4a5d864f004e28c24e6ca41011e29144eb8a32811f1edc33894bb146248fc523808f14821e8432780279472064c013408fa4661edca5d8a310ce2193c51c808f0c7a19cc22795f514761414a3089cd146948ce91f87b70ce2193c51c94bb146219cc2279233247948fe141896ca47b284c52395ff0f6e4fa418f8712a4770cac5195233909221ac1e289a0a45f48bc523837b146548be3d98a330ce20de4add8a12972b04140cc8b9492e7154c24289730b421e1ca37522d8f320c2c5594233806e06c2118c1a7123e08cc11885bb155d0ace16c82b28b1315dc0a944a987ea12a2060c175018112a61ed8fb686ab12a41aa8588a2e340f45fa4fbba45a0f9c1ff8fba9d4f35148b88f369c171cfc2d58e0b27950736982937507ea3fa203ec07d039939fe7538e7ea45b4cac1f48feaa45302d412152238aee1d9a34bc77f0d2d487e2da9542a36308ec18e509b87d20ffc9874ffba3623fec84d51b1a1a6415409792c2a29f46c48a742398b6616dc11c521da3ba4d2a77dd21d07fa3bea90ed32b07ca3faa90dcfcf26b60fac98d517187d245c2272c4e3083e1392820d2cb25860ffc7cc455f8a32157a374d04107291a3627b85fd0d1a1ba233cc13d0cf148661a791e4a42f128425b9348a42b144c0e0423f8bda08fa280c5df0a02267a909c7111b121b1a310c5e70e12188414352118b920f52907c3f507e63cda906c8af163948266c595ed07ad3e962528fa48eb71d6c3de52079b8a376a3c1c3290f0548163958dda98470f441e7800f1845480e9e380651b3d47d61568566a32f18243804e8786f22f0a5e5cc591d0e2f2a4e2c9c5249e465c16a91129f1f069402c80289ed727ac3cc4d139a26174c2ed9306960f16cc5834d659fda0ba47904ca58bb635921b5ce4506d52ede190832b194926664cc8c5c8fe73f3c79982d71ed51c3e6048d4086d70dac7c742418e1e1fca117c241176e0f6c1174f2fa15225fc17088668d5f3cbc1ff916484ff558413f86af2d9547ae3a092de99db15cc4bd4399923e24dc081406f8732248c676806e921357ec484518fa31e47aa67fc5d519fd3ce67b98f3905ae3fb28c7d18f23aa0fa48d451eb944647ac8919188a3d7351416b8f6f07d648aa8bcd37f05ae492a1acd34122f20b5c919406f80de0d628ead4ad1fd546a68b8932b05ae48b28c7c3e707fe35147b482d71f75461e9bb912385ae490a835d18f26fa0b5c9244f31a4824dcc16b918699c7418c671906a9a8b448c1ff83e71e611546097855099ff1bc43534af7872a418c1c949d18a2a27424d3caf7134d33f607681008cf7246467f850d19fa19ec67a40c182f603040494d099a8a34228d3d2a124220b64865516d92e21dcc80351598f42165a810cb5116a614ec5ac4f4d82ea535a6d5d021040a07d47a644898042122481a40f39b5603ca5ddc03317750df60ea958286d70df41b54243a34e090a84cc0332d1540de81e8bc4a06349a416b92029b87370c291500f9fc23dbc16b8f34a017421c81b82d7201d33262be85810b063322759c55b2af52ab64b7894f15593a4e50281ea9cff3e6c0f991a89c4b0a245354dc39506142c53f42db9f520b6c2914d45853a4752684ca3305122982546d1eb151930461478c10998707f41028f068b8309c471645898b8216220b9c17309f52aee55d8e7f025e0b548184abba2b20b5490b445b99862aec22d8cf0892b07cc24a49e58e82279210cc1f5043107c62ec81f089270a0c84c411d823a124a5ecc4db1b852d062e1900a92d30a0c4b44b3b83523512056c50d015927ae3bf89ea892b199424a434b89560d2a4f2c5db13c92cde1958e248ec3)) (q (ReplayFast.packedGroup 6 0x54c4ef80a2809f364c026825d0256088ca20804503460c7c027807f0d3234d4afd8128825704c486b8fff02664432094c153014602745168a250e3628b448f81012e3e061c3a340a3a11a0ffc842407f814604c403f40a39ffe027488b407f82a601fc82c92d3013a286451686a1066e28aa03fc0a305d201fc50c809d2115028e84880a1813a5c7a03fc2e91635013e6c9804d04ba054c7ce8f211fca3bac0278fd71a6a3fb46b28b1a809f3c0c01a8d93009a09747ce8fe9095a013c28e8fec809f17ac6c9804d04ba3e7410e81a3009e1c2459f85930d66184a027cd711ee60b44bb78a18809b364c1328389070e0d9c24e80450bd60af419d823703560c7c02680c316f647a403f8fe51ec645047818fd7009e028c0508fc308323f3203fcd9304ca01341c4838706ce127402285eb057a0c7c03f40c589ba1b0a051c61d28924ef41d3407f8676364c11b81ab00fe473480f919d005a1f2203fc0c3067608dc03f908d205a07dc136880f009e205c0519449083241c203fc0c3013a013c13691ff07fe4722027ca1714c229d49f48847109220a43f782ed054e056c3a78a6c809b364c1328387093a01142f582bd067608dc062804d1e4242bc8538fff04da07dc9db8216809b364c1328389070e127402285eb057a0ceca2081ed046e0c7c3358d491ec63d448a08f030bee085c0318035103220543ee880d039e0134027812901423f3420f807f025e3f92094ca1714ea04ac0948e6927d119ae33583ff23f519ae24e80450bd60af419d802f1b2608dc335901f0f9302741fe8d33237e187420c91b48cd709b40fb880f102e085ca249071083219cc83c80a30cd629c2062d10f1fd247348ff908d005e012404e819d04da018c50b8a611216085c06287c89f5b3eb41ff930496371d0c58d4e839d06032a7a6cf4d0dd1028e04e80a320f149260138a42a437142c4c55021897e00bc810520d84b6186403288b11362286a098d20d026204b4845520da0b204bc96651e78cca450e04e8cdc982f305c098812f20ad305e60b92ca9d93109c21284672da117362e685ce85fb3b2417e84c5095a4d8a652c56918ee39ca4f1c7410bb6278a356c6ad0b5e329288bcfff21ae08cc886876702a61d0cb7a46ad8bb61ab4a5988a2a2273c7c7b882b31fd544462b3886705d20f7a179c2f505e60c7cab4510b889e148c2d291aca1f7176c66e50f392421d92810c0a90cfe5afa7bbc5891b2515663c785588277177c09d48d58bba501213fc09904fd122600984888b9b173446a4d118f6a4082121c78f0485047e08f8f768b8301442e04b35832a3442199c333042127ae0d3914282370e5c08d45598f2627aa257c559095d170e2e18b3491ab16fc46a4b0b84b62c2a75bc1a71d6d43964b78b78a06f1ae45bc50218e525cb2800c1992ae11d7e54c82830f661d7c35a86129df71b0c8ca4b7b8086134ca624aeb9df6486a1f2caeb24e20f947c34aeb87c60ff47bd4ae195c22dec1bc8aea89f713f427d85fd07a52d360198b4c9e470bac9834ecf881a108a764c2fd096508ce885823321ca0fcc8884e2d84b23482280c0332a5108ce7168f22827701944cf813b0c32096411985430a0138b68009111222619942e9809d005a00cc66e90f308320ff487d4dc78bba3b3a6c2c26b1cad323694488b498c3106c3b44c1d85923dd218bc7bb062d300e1b78c02982330445444c0398060a3c53c48d58dbe23525f6c17502da053258eccdf206d28760a986768f131e246c28d4c8017002c50e4a158a92445a505c4890f0e1e3c3149092931f5d3467540ff81fe13f238bd6e32e16142c9c545398f2e0e6c24b42098f2e125a0bec17d038e08221bfc5391d922fe20bbc523064e31820b4c39702d205d408b91e681d30cdc388406b80d603a408240eb89ae3232074c19500d64fd4074920d131d03a61bf819500d64fd480b80e902ee03ac19b92411aee07a43f5437f80d62abc19b8e0f0e1603a40bb806b066e06549fa8117072e1edc50587ea81d301ac557901701d2541c19b819527ea045c1bf417780d62abc80b80e92a0e0cdc0ca93f5022e05dc1bfcbed037e53f42db84830e16199c1c58dc704fa53720bbc06b155e541c19b8195072e0dfc333871702ee1edc707471786fe00cc50a437f80d62abc80b80e9066e0c7c0ca93f5072e1a64922898f06fe2c740198a2f16b2063c3d19437108a233438b8e650ca25a1238bcb590e2e1cd43a48537295e408258ec33700d6383c557c1952401285619b806b022e1c2c1b08387168a060e8c88d0707fe2092035c0d101ae01ac19b80fb155e16eca8a806b022e03641c38183131e0d84397870b186e09a2115d40500ca58fa0c1c335066e065458e85b7285e09a2035c06b032a045c06b856f273e1c44a2c944f030501ae0ca8397022e035c2b78c1d01b201ac113822b0446572c49180a507161c4450a8d77142115be141856e983b045c0a48c1d28b20d849d18710983b035c0688117072e06541418c1d12462ecc2dd80931c5a5164ae3524798125702921c3371c1d30962da9622841b08340524a099f160b5c7b24177941205da121c77f0616090a101c29f15a10806612820304023e6a4d2d4591caa2692920c0d92b02405a91ec0f9231548ee0968676a46b00ac919c6f11c2148be2148df2a3d31364b274f75a49a) (q (ReplayFast.packedGroup 6 0x116e10381b9036e05f222bc129032a2542229c021234910ae0cc892a873724f44b5439781da005a159c54913ed0a3600982b701e1093e84f8f1e83e71d741ca821d0ff9074eb388264819f12ec25e823280fb281c5f2400983da1fac019842b073600e422981f3001207d4067807d0cca228cb55884f21da3d1c4118f3d04ba3aaca7e81bf28d63c24750907f06760acc79f40cf801207d421585d703e6114c1cd803900661fac0f68e7f00fa199445196ab10b221544298f470fbe23049fc83970c6e3a843a294c91b563c24127841b1e9100260f98453073610ac3f5845728aa39fc7a78039006607b4451884f10b2202c3f387df051a3a84a64961d1e3e523c0098a1b0002001c004828b0542033c6f882d10b5a3dc40e982f724890a36451885327f2215446088590fbe213c4058039006607b44f184931d7a22c41698f1f05420a342d68f71285e01ec2db8007275a0bdc0e944578fd607cc7a78453073610ac0f6807d1146213c9e288231c623d8412e8eab29fa06fc0de85b520fe0044b4f911283e7114c215839b007200cc3f581ed040a02740f9845b1d4253f422b825d239a466c23988a288af08140f9809d08ae42940198e7f025a473469188a288b708140f987eb08560e6c229809d08ae4294019845b1cfe4734249c2e90e821ab222dc039239a228c427885910461f7cb3a966b233646cc12e946b06760d3c15991a088af00e401981ed29923aac8e68ea11146216442987df27f259d4000966b233646cc12e8e7f1d7a04cc3348dab083646f2229c42b0fd607b4229820503e6115c85294c91d4212ec8e34457897a471a229c42b0fd6114c22b8f1f097a3f7222bc1ed29923a8425d8fdc88a710ac3f581ed03ea114c78494c91d4212ec7a54453897a3d2a215c7eb03da10ac10281f3288246ba215c7eb03da10ac0fa94411e8910ae3f581ed28823eaa1cdd4571e02515c0fa8eee872f1d0445886370b5e182c353437d84b622c21afc9272c210bb61038af503850af609487370d8509b69e3922e845b174c3798e0a842f435411690cf1fea3c3c86b85d30066085c865802d0832479c866422d87f2434a112cc09230908669e2880b0431085e86a83f321a508262c2849683ef130411941c98fa2296a0bec21d057900f6a8b844f00c23b8465881c9089e53ec770803d08c233ca01ec1c9031205f422785a51dc207dc10b8cf10f3a0e041d08569007a0df4104421788c207220fbc1c902fa113c77081f708c207242278ee119ce2804104c455198107de42288cd109221043f78843089e169469d810f0e36150ca7980e5070a1004224845b0f3a11844f38cc107021d3421595a511561b3443d41c9889e3b840fb8ab529f62af40308a2102fa114c565840129ea222c4258abd144240440e441f7889e3b8450084528393062c22785a5286e15a428f837d08a5023e2a1871b021e062c42488450fde21044668947026e53cc290808f28d202ac318872082fb113c7708b0c82df53447708dc9185904c637c9103228d04ae20c844c82530e6c104812b02520e6c19b81c90f2e2cc2095c129045a1e140b78793073614e419b81c90f2e4e2c65c851528a259b4b714129873608240be822d02521e5c098964f07361e143c987e30e265b8c095938a82630cdc1cd938b045a593c1cd87850fc65b8c095c515039104a6a20822c809b22dc308400b809a002c35a964e8017013400586b32c9d002e2c3800b02520ab41c98f9d259e0ffc9634129818a301203fcfe526f60ffc9b8404d8bd601342f5849d2c9e137403f9507092501fe098964f0b3a1ae426e84d10b0e364c2c4800b0bd601140d18129136619cc0fb8265025601fcb38845700424532094c1312c9e167426e86730b0e364c09485890eb207dc74d86730bd6068c66a8423081e173c6e585c883ef43e47e6935513c241e2098d64f089e04a42c386990bd612740228d9303460c7c26884dd0d7207dc098869312d2271c496958304ba173c00d89b313b504c62f5875f07621c5c09841f79b26372c2f581a306be51443c789b3083209743144131adc64e2c0c987a70b2e1f6444e970b11ae4f74bbd4129ac9e12742f581290ea6161c26e8727034640243948d930b122a6400583b1026209942118169a26a59c2098c44f08da04acac19557271630a44e99224825317ac026c57b0d81002ea2081290016364c026821d0446089412e85eb008a068c20f86732c9e15c42b284cb042e013c19b87168253002c2b9964e81431a2c075404fa12640d2005cd93009a09740278129043a089400595170261002e6c9804d04ba013c0b4800b2bfe364c026825d009e04a40b495fb03ee02841119441008a068c81a83370cf6085a050cfe5259a02848454217a10a3f7c05092c683ef364c026825d2a8d05a6aa38b7a8263364c12e85eb0346593c26e9173205e2cfc614918528224e2a005d441066e57ec6c9804d04ba013c094821d044a17ac0d187bd02621e1c3c786e1212648a41b08117001504c60278d93009a097409495fb043a088c02281a3206a593c005811729d5002e0988919001619ec56e4131967e4b32094c0451b263e7c3b384dd02e205a4a3a404f9b26013410e822304ba0e5c2f580450346013c39589b328f61d943b38ff71cca1ed4051807f80fe40d438b8fde81471344a72407f8256) (ReplayFast.packedGroup 6 0x394444888bb079220cc2fc8767198a3b3c674437d8772204c39f85e1113e15f42628551112222ec1e4883306fa0ba46c9825d09350df626289330f961cfc2be8551112222ec1e4883300e6189c44988cf025e00d42ed88e1196a16bc41d88df06fa08dcb3e849a87731dac023879b096e394444a88911126202445d88cf0f9a0f243bd849b106630ac41d419f807e1e443f6876b033e227c1f98868833f011c3cd841d09961f2c0cf8583080e218c40487df008e1e6c01b82591112596420288ac808f011c44f83b90f96153420e883e8773011c44f8583080e217c3e38c5b093e273c0cfd64f1025011e01c88b8807f1e44023803f033e00e42ed83b910aa224472884c108363ae41f98ed08983176c42d8e750bb6216c1f98e7c833f00fc0238791033e130431a8419083e39e439f8e511122224c45d88cf0792377c40d8e751cfa1bc4b2a85ab1c020ba46158e1690371e44023803f033e130420f84191cf2394444988cf112222ec39f86351afe134cb278e7d1b5239d412c891719fd18d6260819f007e011c3c886351cde316c438888f1ca2107c73c4635883213060cf8791008e38ac260819f1c5600fc02387910b06160431a8e3d0e7e394444888bb0792375c40d8e531a22103466684851989206e40d840d131f160c2be8cc9090a32fa40dc0730c4e15fc2c0857d299a33d4682948b2b2518d60cf89da898338d42a689aa833f00fc3c880470bb6160c30c840710c64f1c3ef8809116a067c2608da304b22ed44cf82a10c69130601f8791008e160c203885f112239440cf8e3d080215fc2be881b076615cc2ad85651a0a2ccc667874108ce385468084c115922fbc12e94d527f9206e2c1857f103615542328cbc9037160c2bf857d197e3394233856119d62adc67786310e822f8470a825d098f53544c7419f883e160c203885f112239443e38c5b0bb63aa42638db92c9e134c6c88035241a38846c98583080e4f1c45a88631036186411b825d17ba18d46f68293033d131e2c1840710c620243ef803704b22224b2c8d91080b049c5bd403f808e1e442c1849f080a00fc4d28e3d2c9e10646dc89cf1cf100fe0238791138e00fc263841f016e274c4edc41b1c55274e24f85830c32101c9e388b5139e368c6db837d1c29273e20388631012176c12c8e5a898f00fc26384bf083e35e2263c41f1c7100fe24f85db0b0600e426384bb1b1a02dc4e7841b1cea101c9dd8bdd11aa218c3a082a11012387c01f8db71b69273e12c825b1b6a36dc70f49c7883e271c01c84bb11723a924e3ce39094a38d2260c63100f22b42202c791008e12dc260873f093e176c2c18e392c9e10646da8e7504b24eea023c5830afe271c72489cf093e593c6e084191d023b740328047080924ce03285830afe376449949cf938e392420c8e81139e17ac76e8d431b81273e03289c71c921e442c1857f080a217c3e3889118b63ac475d8d9b1266107c76a49c79d8a0fcc76e49ab883638f24d2c4bb1d5d24ce2bf857d1bc5153e2bf857d1a5a153c69e45e18afe15f42f084c11265216e6f3885b1c111e463c88ee692a300b401991608f2335b477185d3006619943c88e4f07e63b2a46ac407277223523c8c7910b0610644d58e84927b00cc6a34529a8a2564c0cc87b9295e14a42d2477b8e7e12dc3bd49359a622fe2251c4a318c60dbc63e403b85be00ea495c90b079e1d3c08b943c924b0364a3b40c9a9c6405a01dc03b0191247e14185bb043e247a15ec409057912a62548f5c923f247c0c244a9924a0fcc2544925924a0fa41f38faa924b358496e490b80060f420b7c16f12160cdc739490b82de249461d87a7939e5a920b7ca6902de30b422a8c3d121630e43d381910a2a165c452884b161a0a745b08e4d136e30fc0458c069217545c586416f961a119c0b78c3914d230f422f890b244a301a485c64f1dae242a0b7c925187611a4214816e924b0a8c534490b980e0dec61f482b98f21cec67847b58f6a534a255c9b30c0643ca17ec4ab05fa20ac11948b785aa3dd2445c09d11c912ce0c5867689570bf42598233095643f21a9c30706a521ee6368636825304a4597428782520a1a439c1291471219e09489a490b304a491648538252484233cc1290cf1205e0948b7c902b04a490c462182521882407c12923c9094e0948252828b04a40a2409b8252026a21ec1290879203609489ea8ffb04a44fd41478252051a0ddc12903751fae0948da48fb304a46f747d182523a523e4c1291cc91e660948d4a8f2f04a44394529825214a23c9c129176518b6094862c800704a400145c9825217223c6c12915650b1e09482c68f0b04a4543474f8252293a3a3c12914211cde0948a0c8e4f04a449247218252280a058c12901611be60948798830b04a40c246f38f7611aca3e46e187fe501a1f2c3e51d1d1b36ad4848512691ace2a4818d1ba6508c3c641f7898607da356c0c70d4608ca353c2c905be42ea08ec0212a061b1408e84168cd70b84119437186e2085a30ec129165e08d2305ca1f148211845cf4593a486362223bc01108ed15ee19a86dd2d4a15ea2c3c39500d60e422bdce0f17ae3bc229cc40d0ed1148619a8c488a3f0a7452f451d90ce47ac2b342d385a23dd417490b11e160fdc85d42d185a20b4c1194493aeb62a0a239c01100420e6a229c01108a5)))) (q (q (ReplayFast.packedGroup 6 0x1de43b884671592340403c82a10cda0a4c5f78d21033e312c6d48e1706e70974a6a434d8792011c2eb83f310b639d2155c407008e00fc34c87770b06058c3b8857d055614dc20d855b0ac20ee476d837306fa32fc677847b195a119c0968ab70e92238c41b834d0426131a1bec2ab080e106c09a804706fa35fc6cd8de70c324f1c45a893b1b2d0df61dc83c9096212f4752437387720aac2b0855b080e106c0ad8047079200e42c1857d164e2cac59e837308ce2ce4318849b06fa12c473743b9855615842ad84070836056c1e485830afa0ee45938b2b167a119c2018b38877300fc34482ab0ac2156c203841b0a6e056c02383c900721a6469d87790eee1dc42be83b9131e33bc2338ab722d633ac1508d2108f604b43a488eb118a12e40cf885b0bae19b225cc03f1c2e347c6d4447b826a011c1e480391afe067c6cd43b9855600fc34485610ab6101c20d8135008e11ec6bf8d9b077230dc6b7447b879212f4155803f0d1215842ad84070836130401984b908f5130661b803e89731304023447b808e0f242c18da91b8223543328dbe8557132c32f815b026a101c1e480470b0615fc2c0857d08ce2c9c55580790972154415588a31be2213c2d7886f08f6361c0978ea8855715442c1857d02b6132c2038467164e011c5558079097214a432f8135079200fc34c877702c605743b882ab19b257642a584b11d510aaeafd85830afa00fc39c863718e2500445a80c71aea21bc1558d868aa30f242658583080e119c2be815b164e04d44c78c71018e14ae6cb83f71a3114a609a8047025a04cc6c844b9826a12e402344cb880e0e94206846c8973366c0978ed4874b0f241da842482b7056c2038467024e0f242bf857d074a106c2b185770ae634046828ce50807126c25e8047079200e476284031ce9126e09a8047079200e46bf8d9b080718c41be43a5880e056c1e483b5084a10d42544373826a0f246cd84bd1d89056e0ad857f0afa160c6678135080e106c9d5415b8afe15f42c18ccf07920ed42b18424826b14a4265849b080e00fc2be81350d1251dc05b83a5186e100c233828306e612e41ca90ab072a0e4c0ad821d2dc512e6265813507920ed401f849b0d1214a4a3b840305060dcc1d2857d162a23621b9c0b702320dca201c3a5093612e41e483b50b0615f466c84250afa14a424d8583197e132c3bb816302ba1dc42b18b2720be31c21d2c4cb09720f241da856108490dce3cb80d7012504d625c83c9076a109426584b91db614a424d8407008e0f2401c85830afa15842b18135165625245938b3d08ce2ce420183c9076e00fc26584b91db63a5c1d28e6f1d02380415586830c5621d43fd86051cf904d626585610a6e14a424d84b90186011c01f86990eee058c0ae87710afa0dcc09a87e90fde20dc4768749196e0d3456a821300f22fe42b0826304ca30dc3968db686e7132c2b18561093615f41b98c670936132c2b1857d0ac20dcc1ba8c928a5312e45c7803e899712e401f8b8f093615fc2be8ce5093615f42bf858119ea00fc6e68e051a0612e402393dd2746144c73a8ea51c0e379c9df82aa893700fc2c1857f0b020664265849b1b9a331c70294510efe30543f186c2893700fc25c85290332126c3449477098a307c361449b807e12e429484cb0186155476d80612cf614b424d878728a114a626d84d52a124002265c465080d131636d85288973101c26584650971126e01f86990eee160c0b1815d0ee2160465d8b23199a126c65444b98996131425c803f0b0615fc2c085510a5658145538cc70de60a8c665455180c24f5a295d4af160e0f4a265c4070aa211b42d5857f0afa160c66784c5197e132c1e483b5007e1ddc0b1815d0ee231c42f08cd90d8635dc82f8b87127e2c9c29587968bc334e43d987290b921f4449f93d70b0a046439045ab899615442be84c50b0632fc2c1857d0596335c2898e5908163afa2a8c03f0aa210346e64551880e10d4a2384ca8a9f010410844c5880e00fc26a84c50a9e154421a94468aa3101c01f84d5098a153c2368fd30fc510164b9877f0809153e26584070a9b160c2c0846519960a8c55344cb8afe16042be8cc9081a33d2262c407099613142a6840d1991153623584068997101c235857d0b06101c233803f09aa12e42bf8ccf2bf632ac20893dd19360a0c265909315321b32265c03f0b0615f435d86bd18e2335c0ab8cd8898b160c2bf85810afa33d42348cc68973106c203449b86ea5762205c3dd0793011c1e4840b080f101c3b5440b883e106424d803f2c56102c68c83ff1b19102e20f84b9081639d44998eb88973127cb2784b91cf236e41dc8ed4897312e46da84c19cea0ee4762449b807e58ac7688d971cfa3b7449983b9093e593c6df440b807e58ac1ff8d190832153a203c88707fe21a21e4c3c91c8510163be86cc880700cc1be43c99c720ffc69243b98b06101c9e388b510c620243ef85df04b2267c5da82a128090df66f393d92cb10aae34180af0815011e6af8d1507fe359a01fc37d055600fc6b580470f22107c20c8d63111a35621bec2ab007e011c3c8841f1ac612dc6af42ab807e354c01f8d5f07e6359a0cfc2ab0805011e3fa803f8f2200fc0cf883f008e12dc3b54047807e1e443f680470f36067c41f873f0bc2227c1be88ad09a60ee440985830afe) (q (ReplayFast.packedGroup 6 0x126e2ed861111664fe4a92891a83e318641d485d50bee067445392830ffe1a940f84499808230dc0a780de88f71374021868b02e215dc07544178066222a20acc6108d9104629d8b9c8817063c74c4407866e1e9a201cd3f0ce10f767d683f507e63fa21edd20f0d5d0f363c386db10a50f2634d906907d23c021c5c5fd079a1224014431392d22bca188c5db228507de0fb85090a2a2b141478c46861700ec3c541f783ee1434b8341f795820a3c621417f83ee3482066c17f01990ade39e87d52cb10a064ee8a15159e14f456a427f86d6380a126c2df0cd5092e77e8fbd1e6a3f7c09d8fda84771064931422f851e2b4a106cfb90d810716151973083530a745b5411d86ce03cc04f829f1e4d03ce7078497043a098205fcc29043a2ac204fcb7106f22b8a01dc03b013e02fc1c4857a817f02fc0d4868b00761adc3ac8753013e283c329875d206e0474212409f80761adc3ae8753206e1a2c16180130782590c1c481c50eb2006c9ed8e771bea214c1a78aef2746053c1b394d3013e09341178677179e294c5ef8bc317c20c8429e8762813f008472f87c9013e42a201dc75d0eb21a2c0d4803b05862bbc010820d0d8a16f42f38425299a23f40798872841b00ec3ae80bf152d00ee11d81b506160c4413f85e90076083204fc97f19662c84a1582df025e2c445d7867680771a2c3ae824b04fe1af42f485e70ba208ec0da831306161d643a9823707123a5c16280a70036214c0818199104e027c4bf8cb3164250ac097803a84ff02fc11d81b506220c2c107868b0d8a09fc11d81b50616029211dc24b0d1602fc11d86c504fe020211dc0bf0d160a043ae86bd09324f3c11d868b058a00841c5842484ff0e2474b905c84971b9c0da93dd04764f7a08ec75d0eb21a2c1629401023908ee1c48080817f02fc11d87590ea6216474b8104847708ec34580bf058a00843ae9401049508ee34585e70eb206a430940bf817e1a2c2f381a9124e26da05fc23b0026179c1e083c9036a1d7411d80bf056e02e400d83891b260d3c2f3836703521ae413f859d0352108c1ee900319be07245f483da87bb424c20784fa87b7446c8b8427f80263dac20c846d141609fc77843c98d160a043ae823b017e4f3c010824b8bce06a43298d4d076e108a11dc3c90d16179c0d4823b0ca60edc125423b84961a2c161834f0bce06a411d43c984961a2c161834f0bce06a4493823b836a106411d424b8d16179c3ac81a90cea1d7434582c30846092c1c485e705020f241c593cf0af6028a1e4c75d0d160b0c1c4834f0bce1d643a981a9141e06d46d085bd06220ef45e48ef08497179c345875d0eb21d4c0d4824b140a0c442e781b50e66194c1db83b884970e243ac87530496172437280810c05092e34585e70eba06a42e7824b07731054211424b83521a2c3a985e7069e092c2e784150c52194c1dbcf6b08d9092e12585ce874b28140f3411d8042105c86885b502390e2e34581a911fa35342f38652858f0c442ff81e900360b1a1bec283124d0a8613580831259053e0a782a0869b03ec4a6403f807e586219fc03f0fed0c9601f88f4846300fc45541b58eb21d4c37c414f8aee06540ac814f036a55142f48f771f2e27f40a693ab07161d6419b820702ea0454a9682310ebe3bc2118c2832a06397c14341b58aee30140ac808102b2034406b821101f6053c06c83372a0606d41f78324836b0654094823082b306542c4838d0aee054c73195bb2b3e099421280d101ae0e6cb38414f82b2053a078cb3b01e1053e0a7834d1de1053e0a781950aee0cfc150838d003a13bc1cd81131b59053e2bb833f05420a0c4f9814f04f209ec0eb817b002d053e150833f0aee053ca3584251b2608420a7c1950aee0a0c08b89b50716089c0da814f1bf224e20dac72b03690cfe19f8577180907260e4845f08c22fd21a6c7b31c7e19c219fd223028615dc4f9815901a2035c33c85bb064b26dc778415d9b6205742bd832906422d1a155c1430cf10a86731819f9c1e45646ca416394b20a745a9415d968a36c4192857b177d056e2089092826b41dc3329078825b13ec1e840798f6e1adc1418e60808f00cc19f403f807e101c20d8079008e101c2c1846508d604b409a8405154a0a8c660413580f2101c235854c825b101c03c846b08ca160c2bf8cd105462aa2023c3c9008e04b42618eb8825b011c09a8d8c808f04d41e484bd096a364201fc3a500f2155401f8079080e160c2bf84651e4900fe01f8079080e160c2bf84650ada2c9201fc079080e00fc3bb85830afe058c0ae8771008e1d742328cd320be31ba023c135079214ac1e48047025a12f470f4079826a0f24023803f0b0615fc2be815b05562ccc0cf83b7093e2b2403c82a1069a5b3c2bc873906fa04b46bf93bb1b350df62c18e232776385a1a6c3a505430aac2bf857d0792067c0ad8b33080e011c20d82a1025e12f475c42a1855615fc2be83c9080e04d42c18ccf086a35f41ee8d96833f15fc2be82ab02b62ccc2c18ccf026a101c023819f086a0a840978d7d0816365a0cfc19f08f50a86203857f0afa160c1558ccf086a0f2420d8e5d07b63ae20cfc57f0afa056c1558b33008e04b40978ce507920ed401f86990eee1dc41a683b3033e3414a6388c2833f15fc2be815b05562ccc2c18ccf080e011c1e480391a76) (ReplayFast.packedGroup 6 0x9a42588635002a004c00880d701f603f433a821d044207641388393030a04942cb85e10b9a1d742128d39084d19d6b3284a88b2f165c3878539248d1736b5c85cc8bc3511cac9859700e2178231ac613066e07a2309c54f03d309fc0208043002a09a413181e90c260ce406b8497043a08841c985290f6208fa309c1e9092e010413f826304d2010c10e82210c2642a456386750e21184e13f804104c6088410e8269001e4ebcac186130c6a19e43ac87530fa119e600a8011001e0e4c06a86c28c6b005431a4675802a2b1c31ac0d707261ec43a986318d6e2ab2309c01304fe0104131821d057e184c5638975225609f2309c041008607a411d8f57080a0fd47d941e98086003c309858503d24ebc5a08ac72151184e13f804104d2010c00a833901ae03ec07e9361095219cc4b68bb9072631ec0c2459788da3b6213fc0db0cf200cc02185970d3609fc52e852301ae19dc31a83792df612ec82645978c26020406b8e1c84ff184c33c86750066010434d868d2132292c06b85970e2a09fa2cbc0e7213217ec019844f08d618c42cb836a8d3700cc02180d70cee3a1c46c468d8d4618d630986790102010c4db8efa8c2719e45668b010a2600cc33c804101ce3bc45668b010bf6184c06b86770cea2ac435186d10f520c7c37f863511b919e633a833701cd19d62a780e68cdb098c073464f8af23e82095c283025611b21a4c6510c9e0d22335cd8f2a6118c62918bc50a2a2c722cbcde90aef039c2bb8337160115de55885770b2e118a309c0330c2629322bbc62b063e00cc318837b1b9e064c42488a10ff22b342bb867703920aca2cbcab100661ea4315831f029e19dc25981c90a2a165c452863590962bc2318c62b0066275c52a82a317d518ae0199144879b1ec4ab083cd11023432309c2a317a1118e01984628c231a848cb460597963b02301c0c30a6e04bc50e45ff889e37522fec5df100117863c7868d08990c16aea83048257024c09545d7a99204122e8c207020917263888de48b7b1364b1140a38bce028a24cc0b70d1212622d7c0ed1ced16ae3618c59046508ee11d8f828b3b049ca6242958b4a335211dd28512064a1c2e98033047649d414a904484770fdc11d4553a47a558229cc53908d910c60c58e98880b28247954143827a050c0c243a18aa6101214cc0ef2a7902b614c8c970f6202b477c8c80815b2f1c14c8c97029e2c5c542818f0b3a31742d581c708625784056882f105a196ca6a8839108624041098c691e4e0434a9a83a088630764274859d18ba2f1c141843129aa088419385230532325c3d8896f2ac2491c3b4841b1b8910c62ce8c5d18e60c9c21845abab0602b65428c73010e063c4d78455015a10c621885228b3b2f1c2c1c1d512d20a0c89481b929b110c6542833717ae0a6462e8c9709e6323c3b7902919010a6619b8a8505061ce42188c8f00c252bc0cc87b90b4a106c14c8bc70b060e4c10e8263036e13340834583866e099413482210372253c38944318b0610c458b45838dd6442c19b858288632f5c19b8a85135e26b42ce8033086254e4634459d8dd6442a218c3810a921e8c5428dd31132226c05f8865119a535463980870b561dd438d8431191210046c04583829e325c0358c6906de1c740308c8f0f5e2a140c8859d113623342c185ab8e921a64388458380c2160c647459d80c2323c3d085950b0714dc2a2897b18f116063d888f28aff09a4073432585d60934192412d887604b205ec0bd2c3d15f617282e7046515e61708c1c8ab700d40178ef686ff0dfc4ea8be08aa34d3c8bd89e526a1153690b9345094a4d5a28fc51f26b514ae3ee87e5025e3a0a28fcfcf07fe4d4227ad41d0e523b2224dd36122c511a60ba895288a343fc6fd432f8bee126a15bc035025e0ada192c15d083e4a2c948841920964a3c93b8035025e186401996590fbe22fc49d4163903a0c920aecff302c6057486184192182432401990c70ba63c3414ac02d23cd0576227815c833f59746354163a17e431c1f990c482bb431c86183f92189039e0cf80e70102584470740e7806605745ac80e70a56383c2a8803316ae28bc0c7854d0ff105762958e0f0066154414a832f0a3e039c01985112b5e468a073c03302ba039c5a6852b089e383c019816316ae2d64228855b0ced11460198b5908a215f45a7445181da00ccab193dd08a22d420b1c0e701da2d3401982950a3e0a740b18a552ac64f7452b845188de24146bd867682c700cc27a86cf0066018433b84b30c1e1434b8740e780663c14295844f08a215fc2bc80e7052a147c14e8a5508d2058c03086770966183c286971888d3064c3b640e78af215fc019845116ae2d645a780e708d219dc2bec06109eb058c4eb91a288d314ac2278e0f00660acc9f48163108e11a443e84f5169515e60198451169a14ac2278e0f0afa19dc2bc855b16b115e62958e0f006615e42a8457f80662d1c14e8a4c8afb03640ca833917e515e6295844f0066147c15986770aef0364812455b8566154623581628a3f00cc28f4295853a0a522a6c8a51096022c8d1452b8ce6383a294c707036a1ac435b892c83cb079400444fb89f6093479d44fb9e5635cc783424f9986093a277c5152bc5132e9aa874126ad131e3a887570df113064db84bda9f21d7a25cc9c318fe2902258c0b52d25))) (q (ReplayFast.packedGroup 6 0x36405e807702a23094b5e415180da03640308195025203b4077871102a105a609f962b02c302ec9394145923e04a40768798827f02f46958076817b02ec03b806d01a2036406b8061032a070ca6485b30b6a051405e813f01da36cc0778711001205463248149958e08ea05ec07701ae01b40e185b70b6a510405d80d101b205240a8813d022a02f4132823512d6560c3c4842482a301b40a48009017617cc0a2949500ee035ca6480d101b201840ca815104ba42e40b08711272e08ea0b0cac71c32125a0a4c077028a053c06b806d038616dc2da85b32992510405d80d101b206541418db311ee061422b813d022a02f402c8265046a165c1aa8783094636ba0a2c0d700da070c2d9944101a20a0c07d814511ee115c02c84a8828b01b406b80d101b232940ca80d701a201dc05d806d038616d407d813f0b6e53242f9944101b22bfc1ae8d8b017a1c842dd83391d3a125a09fc149028a09942dd861c817701dc03680d101ae065408b8387017603ec09f944104ca2034254413f80ee0e1c13440bb827e01dc1c3811701a2035c0ca85bb02c22344491872f017504fe03b838704ca01dc1c3811700da0654141822312721e4c24b858500fb5104134407781ce01b603680d101ae12c407d8077028a16ec09f833101b2065403e8d9304162ec43a3407d896201b406880d701f601dc0a285bb027e065414184a90ffa1d54217406d81a2035c25880fb00ee04fc06c806d032a0994406863504d101de0b4807d1de201dc03ec0d9096205a403e806d01f6035c03081952b3e4e24132812915f630820b4c14f00da06540a880d9096201b40ba8115022e04640b482072c9e126c9e8842503a6487ca66416980da09a408c8117022a12c407d8331066e036406b80610506082caff85f12cca598ca9b837e80fb19cc03684b1032a01f4acf815108464e2408c816904c901f67788077896203ec06880d7032a0a0c2dd834d0be201f2036c0770506034406b84b10556024c2dd813d029203ec19b80d900c206540a7820b085e0d5c3c985c10b7e325449c892500da14bc1bfc6c304c6400cabb837f0c0a4dca03bc28309620aac09e80d9032a01dc0368939000618d6b2784a880ef03640a480768c630dbc6344621851e05ba0bbc17706420cac6534613886a1092258c0d9032a0844107964f283e12c22f8c28322fd178612d923a86ef0de41bb86768b9b1ec431845c38af2482a1d2c21507490b1e3bf82c68b2f003c89045818db21c4a208c0390821153e35c8580891300c449e428d80420a32012c0250911126626a849885b71c4416d44f581862aea24dd3a1166911a61bd8c02850f068c1434455848e38ca217cd41042110461238dc6879315e4818428587920a120d3c1a70c410f6e7dd8a22876f0a747124391889e195a0d4c3db1c3505b6ac18496809b3004208804d00662d5a026c1a917520e445c2871d02da2ba40868375046e1e840c6896112ba300432f8a45009a2e4c82f95592a710e4693d81a9175205b4574821d18020e04a6b804d072106a65228ba502da2ba40d483b7170a0db402643b78352039c39583891ff106a62c6939702da2ba45c9854701ce29140c694a7113650842919573170a06a43288900874b292435a903e82db039c56b8a45029e257c0d4816d0ae601342348df722cd05b652281a9076e053c5d4858d17264e5c0b68df707491046a8b8ba0809b19cc4de8ba1082229143d795e31132219422f903d035200cc2338a451716021c18f845f0cbe57fc24d8ca32b262e641e29321085e10cc99185d3280a17c40264411948a06a44de8ba10916117c3398467082234c418f95ff0936328cac94411974237a4aff8ba92a6210421dbc45f14890e460b68ae9148a02645c5845529a22e841c882b282db320c9cb8ba1029e2ea452280991716115404a817b02da2e4c073895f129a48041d2cb851866148a1c8c17b02da0c7c083438f8db626021abc19515f90d1e19c819919f909fe1c8814f071d07a6440870c824b3e9c7d28fae81b72edc4cc4071946e0a8c5c1401581b6049403880150662010c0f3c9950951005613f80db002a01c4092830f0082098c13480430ca2035c87181b5037613d2038c0d700e20054020820b04fe09a406d812515ee438c6c581e72bfe27620f3c04104fe09a4131801106ae0054021800f0f6e214c2544071808209fc1348389002a1ecc13180111bd25b54338401583ce09fc02080d703d2438c00a9583076d0056020827f01ae010c06d81e921c6098c1348125002a0c3c1a381b5037610942f681e104e20c1c10e8d1d1d6e1a5c07e8071124507a606d81250662125a0f3c04306b5036e2a781250086003c07681e901b64fb4a4a83192ac21dfc3c383a529763d5c56b832b2151036e0f480db0a9e09fc020804303ce3d5c2b48ad70d46418c74b919483cf09fc02090630086161406b854f024a09fc020800f0b86079c278c651136e438a0f4c1250dba52a40f485971d2e13c22cbc27f0082418a0f4c1252952153c13f80411eae125c83194a90082010c74b92e518123cba092c1e90082084407d8125033207a406b827f0082010c105867504d2098c871821d04e21ed460f92f3030904960f4827f0082010c31a820b024a39344db80d721c619d2258d56109510496309827f0086010413181e90416) (q (ReplayFast.packedGroup 6 0xbb40268515062a06ec5d38169173e1524176804d077e2dda18acae705da01340dd8ba702d22e7c5bb86a10656275cb5d8b970cd62e6a176c1690c1605a45cf81bb174e0bb45738b7706f60c4c698853b068a2e6a189c573063e04f2176c0e7046e06ec5d38169173e256c4ab82b3092e0bb41588b8285db0c7c07382c785060b1ca8980951372024449b42c78caa25d432c89628377039c0b48b9f058e1ae43d882ed06ce0e34573860b11e62e6c29e81bb026b508c09a42ed8ae20b1c35c8766858f053c0b4860b009a2e7c5bb8ae703a70de491241698762290c1638ba70a6e0184573854302d252bc0e9804d2ea62dda163c49705da15942cf846517120b1c5cb84650aca534cb02877f0f02328c551802512d65b441de8424858f13a416342ed8aca0e845008b9717120b1e60483c5295e0134286931e84bf053c57341bb95ce2ddc12f8b9107622e7c0dd860b1a6106ee18f832b064201348968b7e826b062c29e8eac822310d418a8237087e110433983130222125cac194d504ba4fcc09a8da7067e201c3ee82fb0376049c00041bb8ce63d5c24b90a106ce284c1c981bb05da04bc2068f6b147e457c52041bb83761d74163830f0c9d0cfe4cf8d1b26b10c5600493c306e62652088c441087e10d4339831306ce125cac194d5042609749e18b83181210042068b9b2a1e1c8c088883d1082149423784f88627544c24b42fba7e6027409a42eda6a62a34694924883bf528ca1194a68033003c00c81df129507160e2911e85874e54613828f153d0a1600a826d80da05c2129c2bf0692203a0e5c06d202d068e33280cb80660592034d387043e0c4a033c711009900be2ef8794801b593c2f58253208e127402293b503460a14006896908a63024027838b090d003684685eb008a094c8238f0121060fec83b841920de186420f9089050a593c24e901d033a4ed411b82c3062a41f4006908f0bb61cfc1a586390bde22d413683ce801b17ac1299047050a420c78083e907f6593c0229077083e106418a907d00ce40e4844906f0a32186424f849d203a01240ce93b5288258ac7fe802f0156072c2148df3001a218c03487e72056032c12e8c1683971a2c1e8801b29dd019e2f5804520ee107c844841920de1464b27849f04a6411c780849d203a01249da944103da0bb40e5842910ee21c41e787cf10ba17bc6cf965b039e074404480672056268417d825d10da415c1cf833e862b422426884d30b62423c7fe89832072176c39f902085db35746f942c3a11a17ac0228f0121060fec83b841920de186420f9089050a593c24f93b5046e068c27482c30efe1e1c3c786db0dbe424c27b862920fa097428c90570eca11f436088b51162423a161c253208e0bb4b279441004a0cc4382945118520b0c26884d313050bb6b2785eb008a420c1299047093a510433989bd083e1d7caff9089066e0cc49208285055607dc38294512a621b0426993db1232260c4e842ab98ee009460442539e02420c12983fb20ed094e18f964f083e1064846908920de041418f85eb008a4ed411b84dd09a6423c83e82530bb61cfc82b855f0bf240aa14cc06d01bd094e34c86f50b91089e176800f0bc9008e011825282cb039c11383311de20a645fd822701ce265c5f5850d01ce089c0ea808104fa05ec18a816517ea296c0c795650f0e1b2c9c39575178e0a645fd832b12e22ff403083772d8e2bb4205429982ca2fd40738c65044f039c1138337053205945fa8bfb0f52018433b818b044e0c7c5e3837715e20ec4155884917c6155c3f795b117e10aae0b28bf50f6a0a665e38299044e05945fa80e7066e2ff418f8bd117f61a840ab806103322f542598677072a586c42285a1119a322c3a68bf08533089c29b8bfd063e05945fa80e700c20cdc259910117f62f1c35090070e364e3a113cbd1055605945fa8ef114b60a6433b822717c60d341aa856b02ca2fd414c8a5b1de219dc1138be3069a1ed41aac0c30cee05945fa8bfd2202152c9f488490fde251c09c8bf1013a15547c2434d853219dc0b28bf51de2089c5f18c0f17d6141411d422782ca2fd4040828308560ec4008802117fa0fbc9f48213044e210cadf8bd4853305940308bf482cb0a640b2857b17a20aae1908bc685332fec75a81658b1a0aac14c8be306ae19dc29e854917e22ff47788577069a0d54714838f02ca1c7c5fd435785322f8c29b814f17fa14ec5f88ef10b1a15dc03b8355869a2fac604853929d249b41e28bda869b113ca7484588533151c2a282990ced0aae5e3858d039234c41bb837b0533053c5fe408384d6020c4a081b4846b01b44c841d38a6e52bc1d894d3009a1eec28681690a6e534c3dd806103a6150c10cca1305462b9a0e9ca4705462e9a0b4c16917360a8c51f4169874246aa00fc06d003d058630d893b043222d20a8c6cf081505160368c04827f065403694c0827b01b44fe412580da512c24140d786f618c2068d35122f60b9c95b40bd8a9a33ea05dc4af0249024e28595cd2926486a03bc119053101b60498077017602f403680d101ae06541318269027a05142b740d98b76125a049c077017602f406880d701b20a0c04985c104c503661558268817701dc05e8263017a01dc06880d7032a02ec618891e817705a409f8161017603640ca800902a203ec612861c82a3) (ReplayFast.packedGroup 6 0x5848de8103237e19cc1058665009505860b0810307fe19cc10593f30095058608181610416039a0b0c23726b258ac9ad810322fa098c83b8037133e1ffc402886f118206849a384a50cfa05840cd962d2471066e8be935b26b208dc83b8037133e201446081a1268e129433e816110064fe43ff880b016a0a1483184d9057e477417b813b11be4cbc2d684752ce105862fa858b24724d4c26c8284820758ac2f5954304ba51040d08673020605847e5800d26b247c4718806310321f740234161833605841ff8fcc83370ffc7af4103a37a47048db91bf233240643788665094a19f4488810309b246ea05ec35b017a58ac9a840bd86b60d341bb80bd103e09749a691b9269e3f1c67c849523dd02f612c819b03421a649a691b9246e45ec9a1934f115217542fb867f075602f47e381ff0ffe229c30c841d265902f69a18699269602f439f81b3006e41ca12cd34d22f60dfc9a7804300da3f1c0b8803109b24d2c83982590c1224521bfc0b50d32010c105804d2d1e03641aa43778d320d6c4f687111f5208ec1b9c9a322f50d969a8934b269e41cc48891ee86bb438c1ca43578e2e30bc26c859e86ab1c8419a8a66869b0d6c23c93c28633005459d4209932a082217dc2ad02fa2cfa17ac5d3005a00cc8f342df89c21094242862729990a6e14d914a85930b7c16490bc85d344aca7d82f503ae016417442f5820a01b489594fb0422010417a82e92ac2599472b80ef0dce0c640b88b7b099e109a174c711000a112c66a82e885eb53ec0ea82f52b82335438883e501b60becadb42f583aa041410882831946462c2248073126e593c1ad42e98e223ea49c542d1a34e0b447ba82e921610356b15810480af050c02b80d485e3251439342ef831e062c51442ed9e220b547b342b7986a3d520efc0ab056d06262b480cb0207040c0b7828f1571040e081835717ae32741908c7882070bb467081df19e20dcc42488a105de2ae40818b2d031233ac285921b0a6e0d52177c1df19e20bb449481df19e20dcc42388d70f520bb467095cd1ed620aa0efc103165a31e41bc82ed19c22ae40ef8ceb08be0bba0efc4f3066e0bb417a8ceb033252bc2d287b90b02077c20f90a885db040c59682f11c0a11bc1768cf305ea241467584c519cd0bd66798103165a0d3415942f182062cb467887a906e6212445082f103320bd467542f199e20dcc42482f119e21ea44508ceb02062cb417ac35d0a2a41d2178c2f1182a33ca178cc7902062cb41c0873906ee030c6788373108e20a439d82f10d860bd415381ab0186040c5968ab903121fc4673941f066232740ab8caf02461cd41b2918f043a10ba1bbccf106e6212445087a906ee097c675437789de2ae21b9c7a902062cb45788c7882072ae41b9814f19e6063c3d1806106ee33ac29b8595114a212c081961b18f1040e1bf80ef00da065418f810286ff2ae40c7814f19e61e8c0308ceb06e60ddc29b8595114a212c1bf804b2c4a31e21bfc06119d633842848ab9031e053c67987a306e60ddc29b8595113a21f45a48c9d0ede191c66083c30c421054923437780c233ac0368195029e0dfc1bb93ab19cd0dfe030835c86ef33cc55c81912bd614ec44c889b114a20dc466884b00662f8cacf8c79094632bcb0d957d20190dce01e835d869a33aa1aacceb06aa578c55c4357960633c21aac7af0f5233aca578cf0869b117c55c4349836a0e4a19fc39104a506860368b7a8337066c0d091368647284c5208549148d0c5639c85aa85e73ccc7e782eb0fe64eb478b42ed866e40a213bc38928e9097e0cc94c084a73e4c95c83ff1dbd08d62b9814d0b1e51720efd4430fd506eeac1827904ee11b43c0848c8007000c22183d682d317a486c412196764f8c4aa84cf024104e69ae907b2302234c998410b84a61e32025c1691722012c5738061173e042c5cd8a4302722e9c38d81bb009a26341bd8b76837704e45d3804b15ce01ac5c18061173e05a45c8860b0a1e30cc5bb41398096097a085c04b15ce046408585630469042e0b48b9100962b9c0308b9f00da06540a78ba706ce039c24b8d9d17062ddc38e84a702f20134477884b27ea2dbc5bf404b80962e5c085804d0d9e05a45c88507148606245bb86a306f20cac74c410b96ee06ec0b48b9100962e5c09c8b9f0a06290c0858ba70f420e0c2a086a505da2e6c84a846f1db61dd4200840d10fe2e22085c1bb02d22e440258b9702722e7c281854714860624a53803306f2226c5aa9421092e50ec085866e837705a45c8804b172e04e45cf85030a8e2e0c5bb80c703bd04e609c8521226104e6a578537033205a45c88b77027230545d3413986f2031c3d193e90d4a211c42488450dda20a43f788cd05ea04e44e487190679012e025819903762e9c1798e0508de507c18f8905098a2e6a179c04d05e60cac5bb42f3948606240dd8ba702d22e442a5869f0702401c3b985131d3106ee7b5804b82d22e445cf854716ee0bcc02583bf0099012e5cf81bb174e0bcc5bb8e0502d22e4406385470066077c5aa8b83092e0e2402541bb83762dda179cb9f02d2143c5c841bb973e05a45c880ef03760134702846f0a1e0bb63988879099106ee0b48b910d4a031c1c18547148606244ac88e72eea1444191889d11361c648568b7f1052508437382f3067a04e20b4c169173e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc04e8a2c80cf019c92c9057045e107c965841925660bcc10b8305257e13440518d350e121d94392801318bd0c1625681df046e364c18242f3845e1064959841f2596415c7cd802d259e00cc04e82af065e456a033d52f063e019c17992cf1f36415c016822f041e00cc04e832525960cbc95984191a72159a197d0570c3259ac0f887df257e22fc24c88df25a10c9682b822f064a107c94e43259f3608bc1da841b25662544214918285e754640334201876a2362033c57f063e0804a64831f00cd0ba60818104845f0e4495c40679ab6019a0eec1dd18a2310cba98a6e83bb08bc14786a103ba10c45134147828e1092170d5ff0e25066e0cd931285b7179c185428790c236ea129d503050d089e103822683c7158c0cfc06d2755066e3708fb107ce3f2a0b6d5610c02154c8c5819f09f904665448a830a762a02081c0d901fa040a06cc2a501d6036419b9441295e066a06cc2a501b201b4075962b0e162de41ca833728820a0c0b8849681b30a9419b80eb295e046423680d9295210640f1816c82330a9419b849705b60a9419b944101b252a407594af050642841298f5701ce4f0c3368d170096087438485291a6a408c6978393056e369c7028b8d07ce0b549f281191256489a16dc2a5066e51042bf4171a1c605c4294948a82e3438c294885681e70a0c010801b0731036616d804300da05c406c82db09ba1c4206cc2db016a0cd415f8043066e510406c835501e50b6e075950727ea0b6c388833727b6138c17e856885b74fd45c04113864a0572075c2a501d60cd414182db032a01ac15f82c10026008400d81130b6e24bc1e042db81d60a9419b9441066a0b6c45782c120c6039a16dc2a501d60cdca208af70afd03ae14182a501d60b84b0882da85c31c1c38484d70bce131c3c284091aee173a16dc41f05b500be2f1802e85b703ac16d806d000213642de81a127ae094c20e85b31c0a111216dc2a5066e3d5c07594411a2e094c20e9507102103ae33384d70bce0f0420f841d0bce0a94713878f066e510400780110086512ca8380eb115e1d742c9947505422612075c2a5066e169426b80eb1aee58c41ea844704a60d345c69312856f419487b422399c6098c1118d56854b035438840f1802a03c214ac25d1e990966a20858484af0a0c21586c90fc509561c394e080d306dc0dc81d500d108961128faf1e2212fc7d340cf93ea033c73d4253889e0a52112c0cf227d050e0c2814306a20c7210ac389240907fe7c48f79056e3bd20f8c61925ee59aa0d9d33926e6421c09d918c835f419c985931f027645ba0d2c6090c1a013209cc4a928b21d3a099cd4500bf3a9c8c44001817a0d6c1a6962b0002017cb158139093e1364269833f035e04cc8e091b9237e46f48db86f10bb619f467f88c911961f049fc80330cca18ca099d62b0272136419f81af026658ac02f813909b2134c3b382150086082c2f58d930ce60994354862700e6013c0d28cf922362b620d2c767034a3f3c7e58fc91f9a4fcc378832e834b0ffc1f48225262d04e619f8133066e58acb2781a5027207c40d9876683e301b48f041b380860f042db962b03e104e6b15964f00860f040d285b70366107409c81f196e63dac2b0909d104d04e612a81f103fe094c37886090271094e9ad917d13ca4d620ffc69f0a3d07c6289826917cd06ce3b3921d190a144c28a859f19dd0696068935122f64d3c12b874122362c12099c05f2c56510409981a5009a06cc9cb91df01a246e49a8917b269a4d3c4f282570e821a7458281f10cbe4cb42e3841d0ecd06ce026962b093e13643b381b30aa201b428a8ae48367477c02641af990a132a0d2d62b04a61c2c6ed806d15c104ce2d2804d2c56477c2cf856d1ed62b8202fc13309b2167c02f8673093a066e13485768267017c24e962b0ce60a1429382691561017eb1580018002593c16d4001ac56066c0008fcf07fe4d6a000c4d9033600049a983ff1f9100060cd84d3093e00043a1873f257500060008f93256a414c701867d005a04cc46787d30fba001e02f8007008d04ce67f92b8800300cc1ce904324f2516c099867d00021f6c4608cff24f9066e95b839d047502f61ad834d017a58ac0d281af093e13642698fa903364d449a1867d047641cc01981b322f60b844f441b38bf20d920d7c19b2c564d440d2823b2c9e3ea43888372834b066cb159351269e176c7e3849d22f6068488d84892626200c72b882104d633e4152419b80da066c37580432c563ea424e80fd034206941e088170b6619cc0d79447104e53ec1ae8356835f3a448ed41a5808613642cf80d3034a511ca2893dd00b218043c78e4123a615da0d2c0d309b2167c24e8043091619cc1ab85771a1e098a0cdd62b034a06bc026819b093a0cc4339852316024e2c0eb81b30b6e588c26c8cdb126d06ce9d682f307fe45f486f935a833706bc02681b30336510c036962b2c463aec26c859f0ce6395ca2385cb05d2242433d41b38336589c0ea81d700da58ac0d282110bd60974b278e710ce6462c26c859f126e104c17489190b9506beb1587110b4a01b4b158043093a03ec07e8337066a06846fa8b8d275e127c26c80d303663a241ca823703fe0d548c781af15d507fe0ba85bb0f3106cea458480833717ac108416184220132081d62b0e2102f61a6835b017a) (ReplayFast.packedGroup 6 0x1dc013828b0526012caff80550032039c04589b722d209a432683a5010d022e03b802705160a4c02595ff00aa006404c80932882022c104851c812701542bf408ba20e35c407a40878bd2409c362402780ee0a24013849680ef00640438a73092e01dc02a860f011629bc7ad8a7514c20dec033408b8032021c539849700aa14540458a75029e26dca3d8a1702222982045c019010e29cc03b860f166e2982043c29d00ef01dc04c8a3102e22d9c00c804d0a2a5794452884b01162d6a03bc17116ce28c400c804d029e026c22f81d316b5015668480550512015414e849701ce01dc02a8387190612e40a7801914ea299453989d702ae0edc54d8a6280ef015414e849700aa006403b814914e60cb41308a750d421e74578818b108e2124422883111ae2284466874d14da021c0498a630da21bf40fa80092bc203dc1db4093803229cc1968a750d42062c3ce8af1108e235c42488a1108a23343a68a6d010e024c5d583b6810f00645398a750f3a0ce404983b7010e558c53787f91ce5098602a801914e60cb424b80e707121ea4578818b108e212446b88a104c209e473986a301262a6c1db4279803229cc54d83b114d629bc28689b7131614dc25e426194e60cb43d48af1108e20c41c48a6514c61b441548301038e00220a4c28900a9024e28695cc810f34dc709407780aa0a2450b405581260064026836701ce026c0a7838700c2026404384b90d421c740a483290326275c25390072d760154739853700ee28fa0a4c0930136053c04c80e7070e021c38e8019009a1a8403084b906ce06444c68e730652275c803828f2d76015429b807716c9026e56f828f1425024e049849706ce026c0b886e30972006402681490d321a8404c8e6d136d052600c804d0a2a0524130805482932eac0a442618032013428a86cf06523a620b8d517092d026e24b81271ce6031c0b88f4329fe39cc00c8099062a066400a809a82e339cc00c804d0972051e2888b428127125c0938019009a0c7c19c814701321a843ce81711ce6031c2a58315002a03f4142809b13823d0c02a84b90dc6024a0b8c1470132125c4de8019009a0c7ca8584b8828f006424b8339009a0d9c0738389010e0434a7f84b923ae39cc54d80550a1626dc25e81118a6e0efa04ccb6d051e291a043cb5d051e28da02ac88314790066043849704f2021c02a814f220a039c11f8019078a098200cc087003201540b889cb0952039c604835b089e11b4ac1809902220f2c186814684f3021c02a814f220a05c407384a9047e09e412e8aa284f3039c1e28264847f0dec7ab405582e2006404380e700aa08fc2548aa303c2039a11fc707115e111435b82a104ca1f24263821f044212a4394954080ab05c407380550e16199c13c87b1193e2a2c110825d047d09e6333870b00aa006407390e307260974a89827902ea089c374405581ce099410e80870e16376c02a41e1843a01520b8c0192882021c07380d901d606540b8826882d310643b4846c80ab0ab4073839307890066a2c80e705d2535411095830e22102c02a877f0732088400c81e129520e5c1cf816921c50e661749583010e4ebc0828103095101564338581001e006c02a839f020a072c06f42e98e22039c72a945905d21ee40308c490e262a2c110840b073217a487142e9810e11b472a82e92256328c13e42e9810e0ba41ec43c5840a11d219ac2bf0582006cb3942e1802a15ba0f2c2a31481021e0f28087004d07960f283350f6e19c43258b4126c20794aff8e1912f203d414b839f02d107965a0936103c9021e3399361051e119c5af828f08f2021c227818f247e2db43db82e10ce20c7c31e9437109221ac21983c3078a0b2c5b144799a120de41bd8adf029e2db223ac2690096510412e8e8b00cd08161bb820500cd11660368104805301b459d802901665b62178c6b705e2399c254445784e223e2225c18f144d110ea3d844286e30dc46144449894e29e2101c29d0405111e161918518524e2c0ab8a9286bf5a847d1428385060d7a07fc28301fd05c6141817080d30a0c03440578506015a178c28305e104861418120847f0a0c11f4445850614a2221c2830955056e141815a872f0a0c1cb442b850610aa220c28321e510fe14190e4809f0a0c027443185061b5a0aac28302a910a61418b9488270a0c8d840c185060302205c2830b9905ce141817288130a0c4b243ef850647421f6c28307d90f9614189f087af0a0c4c443d5850644a21e8c28316510f3e1418da0877b0a0c58743b58506264a1d5c2831a15005e1418016873f0a0c4b143998506253a1c8c28309990e3e1418652871b0a0c49b438b850624821c1c283123900a6141802885930a0c2e7429b9b060b2414d4371838a2c3416180c706e103fe07f83ec86ff11b421343779f3a0dce03386650066174c1008f8d1dee0d5420f84191f323e4430c9405116a22f49e387dd074e3e540d082171dd6156cb2c43658066199448d435d808209b21abc1a300cd0d561c88f9286a319cc025434dac562362194c32906560132197c57109810c9620e8f7c8483321c01d8240860b36f4b3542f387fe019a117d00522ba08bc8aa80670cc600cc134867302c908be0338f2d0832457417a915280cf019c100929c80cf415c967822f1f36107c96582f302a6455c03392d10ece)) (q (ReplayFast.packedGroup 6 0x8fc0ae8ef52882516c0f68669181608f42118f4104d63e1c1f18f7b2cca01641e880f1077205b211fc2171f0a3e2411f88bd0fba3bd409780351ad108fe7c48f8713f23bd211ac211052e0d42117cf8706ee085c7c28f89089e198c1178ef4842f08ac7bc83251dea085c0ae80351f123e1c33185d3089e516c0198cdc842f08d41158f79042e0ddc0758bd8842f08ac7bc8235083a3df423d8f651f0e3bd47c482171e560b3c5de4235846a08ac7bc804309b208fc120826d02ad090611f8f2b1dea08ac7bc8f89177a0c9211fc22b1ef247a411ac15d04563de47c48f8b0bb6113c77a8035083a3df4a2d80330cd23372115cf8707e608ea0ffcca3215107262f48ef51f0a1264344815d025e07247bc84c303fe1094a4286012151072677a849902ba04bc01a85d3008a00cc332822b03923df47aa84191d860d54117d45b161504b67bf964f083e127c77a822f02ba17dc0ce85d31f0a10647be812d1f1613447c081df9d9a077a096cf85025e00d4884920d069604b422a83771f023d946158f54845f17dc0ce841f1f0a593c26e84d31f163e041a5822988323df210bc25b0bd610747be80651bfe22f43ee8a1b0b7a0572011d4af0f722afc0118df484131944871821d2a26502c13289b9044e2a6414a41e78296070e03c8710836b01e45e6413980320cdc903807980f2020664c801880f3020435b8079038604e43d8833728b21d92040c6b700f24ed40e186b10d72053c3d8803b0ea602049eb8337041e52a4749912b11f1020635b842d00f3010403c8707020901e603c81b5003206dc04040798272011402086b90f621d94008814f0e561adc2208079084e10943118435088600640ec837082731ac435b813906fa0a841c7878f0d72079c2b5846c83cf079c19b921282731d443e481050d72053c07593d70ea21ec437c86db0db21f24178813884070f0c6048a9305865c2c486864683eb42dc54141e5853e0792079c01301e507a61fd86e0800705d4001405382f6014a0f3c673092d0786036848283a7006456b4005800a009a056c3370159023e1c0808e8393091c2284171806a14aa096c2d91969042e085843c80a7014c09641579e52101207ac7b72165037603683aa81270374198814b024a03d40a7806100da40945578145088e302420a9247012503760a580dc82a701ac92082bc829b196c236835a82970cdc00c414995060dec56a4141828204940308f5715ae4414101860f166d0506092831f00c2012c3058019009a1d2c0a78f5703ca0f1c28a823f0c2244e494c88da824b04940a281410ce6119c20f819500da12a4812890a822f0b4c10082d0822301b40a940f7a07a2dd41478a9081bb01b4064401781ce005c198833701ea0c5c07b8111022e054c0738081136e00cc1b58377042e019c1f580dd0d224a9c6c9811ba71a082a06ec6770c0603744d38aef1c8e364c27a4117822203dc07380f5010226dc32f81ed006601b41b5806706ee23641ff834d2082207c11792c717a64b22088c0f701ea02044db811106d60ddc03383ff0066005c18f80e7066e03d418b8081136e19cc227853702220dac49a80f709665bec52e8a59151e292a088c0f7002e052c0e540f781ee005c07380f50ce602044db839504fe045c0ca806d066e08d40a686c3083e465207bc0e7002e03d404089b7072a09fc08b833700664f9430240f581ce005c2bb8061066e2c0401981650c1203d41b5839500cd03d600b8f6b0aed005e07380f5002e083c0ec857b010203dc0a787b103d21e1c088836706c61d84114811a8223005c04080e7041e03d40ec80f703d21e1c0eb83cd2c222ac40198165022207240a4815723b20f640818d930481055e20a846d087e103c3b44149936610547694111a2320a942b340f7802e161c07b836b054a236207bc0170b0e007a00bc0f501ce00cc00b86731bd20c5c63a844f19be03dc5fb8bff0566116433b40f7802e03d46f4810500da03da00bc033002e053c33b81110c5600cc5808ab10392074a088c017160200cc07a80e707622b34107851303aa337c11d4017956200cc0b28017160204440308e450c12019a088c01708c62c04350862b0a2a007c23180330cee391425983571941005e07a80e7006618ec088820f17d2075c0778017072904463158463029200cc0b2836703922c043d58591113a235c350860902221dcc8a841498a6e00cc2a4813d0ced0446a3884ea81eb020407a81951de2259c5dd89b701ef039c0828211072a551457c40f581ce44aca218211041e248cb328d930951026e0c581930895026661491850d424e2a04ace052ac1024e66a819a8117196c3f0408799aa11b4000407d802a165c59d405580aa01f407381e1004d01f6073802700aa08749ef95ff15c2438c1c9944128a230242b3405580aa009c073807d29ae502c04a831904c6089c4dc407d8cda510403bc02729aa2a8c23683d880ab009c0738091043e5354a6b8977004e0244073821f29ae5354551846d0335009e03e802703ce0022013c019004e125c19c80ed2bfe01f402a81e70639015624b80191a1201dc03e805501ce021c04c86a1232a039c00c8055092e021c6b88268810f26dc8b48269074a17a4ada407780ee0064144804c80fb039c02a807c804f0154073826900ee009c14582930096021ca5a8258810f) (q (ReplayFast.packedGroup 6 0x5d412e804502fa31dc9b094bb1bd238ec0f082ad005a03140d095970d2d00b61bb85eb008e4d846f486730016083420f83eb209e00b4955405d802e011c6f4812521c5011e02f83370ce6119c339844f2a2e017c03f831f1c9a26dc02e804700c630442499099207a0d9c23480d504c9018e339844f2a2e017c03f8401063e39344db805d008e005c1988063207a0d9c091826480c7005cb83806500c603dc09f8187013601b4900413f92e2586c368884919360d0c60c4123ace2035633980d50246106c76440d586622a64339836127b64db4b68841b0a6101fe023805f063e39344db805d2a2e19cc227807f207a049498080a7851e5c7a03fc4250a6e0c7c249970700ca018c3508125013645b2032d76515a9018e1bd97650291017e1078047042d0176aff83410cbe011c254842f002e00cca8b95ff00160eb40fb83ff07e60f747179451027e174cb7891950de24784b6b825d07263d6419d80630435011e20395172bfe2a64339800b03da0eb4023831f06620494032853700fe029c1f5805d0236449c20c81ae80bb14dc227841900ba5144296805e80bb14dc0d080a327b6512c3748533153a0172053c537006619cc00581ed0cbe3f7c77e85d30832092c7de964f0c32501424f88b5117a4f1c0b883a71e3606847e8407f87fe07dcac99451085e06849ed944b0dd20ddc1b082ac80cb011c0928331075a545caff8a990ce6002c03283ff03ee564ca288419085e0684051841f27b63efca258f1d1fce01fc77f920d0dd20dca032c6730016107c20c908100fe3f6c17a933480bf0a041479301207a124c0ee8c52808f0eb4a8b95ff153219cc005820f0422593c233841f083233b424f8ca32b2607dc023405d937e3042023c033020a00e4a2191272d8258ac299860707b62464195822c807304b41ff823a805b027401982f5261a439c98888e513620d92006c3ff07ce3ed2005d36d005a00e4005820f1946404c0068248805b002c1078ca30ce6017432f8039001611ac2548419083e017cb2795ff065e5a94023802d025a3f047f1813d033a029c1ed83930dea539c48c402d806612a4016809d213633742ed80d507b5011e01c805f0952593c197805d00164cdc7ee96c1027a019404e8281008e145c90187d4814f0e74033405d8016083c7f4937507d219cc9ce9328809309a400b4039801600de0d582108017002c0d58e0d014e197c0f6800b00920174469937b00ca00dc01c816d0b5200bcb15910f025e59640d687d505aa0b949e3924b00ce0e9c01d8d3526d105b632f81ed0016012402e88d302da304a02ec00b009200dc053803903da197c02e867308324cec99e8915133e4cfc403962b0fba43c420b8fc080bb06ac70640498072012402e906e8093002c780908d035607b432f86191c1a0602005c03900160034809400b80163fa400580491e6e019405380390cbe081c6c98fe31e9e08dc0ce8feb0e7e246c43d88b50a324f147ea8e3103423d8478f825d241a019a0ced64f2c56134478f81c91fa90126024803880bb106433940498ce610647e0400b814e00e40f6865f033a081c6c985eb0ce6011411b84190782073400584d1009246cc0e7933a8093012404e802d0fad0126016805d0092472c0f891c2839b197c01c819d1b2619cc20c8237040e00b40e6805d009246cc8e690fb239d073632f8039033a364c3398419046e081c01680a703da077c0e881cd039e46ca0efc0390ce6106401681ed0a024cf20e8d33b06224df20e7c09d18162c2c8f6825d00cd0736032802d03990676105938d00bd029e713803983da197c0ef8039260a418497183a900ca186419e9165040e3eac54c91af005a02740198017008e06740248cdd18161f543ef85a71a26478c40587bf117e073c0e8825d014e18dc13582f700ce1ce423492452e365c7a01cc1df002e08ac0dc8038839b02743e28046807308dc32f842108ce38bc0e68039045e5aac114422f839a177401c84a9046e127c11791951cd612ec62c8fdd266e0274182422f845e0eb4361422fac22273414142299f820fd499b41df802e077c0e68673083638bc11782370cbe00e4115825d00ce08a404e83f516164dba114cfe30e8a08a4828422f8cbe3eac83092ff013a2c2c033825d0457082c10bd38d0951077e00b8237039a197c339841b03da098c1038217235e3eac0ef9060842f085c84491fd1fc6027420842179c5e00e410b841121da0274114c4b51fb9085e7b083f523f1077e89991e282db02747f4413b9fc60fa49b7412d9f123bd4114815d04563de409d8f2b02da3dfc1178f7d025a3e0410b81c9895a077a096c16d04563de409d8f2b046a3e2c7c3812d1e823dfc20f81c8846b08bc7be822902ba00d409d8f2b02da3dfc1158f790bb648341bb841f1f0a442409784550bf23d52114c22b1ef205b47bf822904563de409d8f2b0bd605b47bf841f1f0a3bd430c82351f1608f47b2835d2a86134c11b8f81191a237a11ec22b1ef204ec79585eb02da3dfc20f8f85047608d47c584b70c323bd475d8f811aba0e9a11ac22b2c563de209dc1ab052e3bd40b68f7f04563de41178f7d0276085a117c16d1efe08ac20c8f78842f107c7c2416d889e3e247c38663046a08ac7bc816d0bf208ba0b6c16d1f12113c7c38663046905b61158f791f123d5410b844f0bd6) (ReplayFast.packedGroup 6 0x64c6aa889b119a226441b87ab003e0d9c1c38d3114f2241c38e86610462057c9fb81e31501057e365831f054e0be4aaf8a76803f049c0b28a6100520564544815b03e2031401e8265043a29e41b78d31063e007a014c02902be03120adc1f10a8a00a4062815b02bf0a8c50c415b818a053c58f40298052049e13581bc805307c40c680c5007a151c6aa88a5109600a41598dcf054607fc06bc0d70a6900a618f80c5007a049c019815b02be0594525804700520e4c009821304c900a6014852317ae29dc0198a4b043a557453d817515460b2a0bac1f1031a031401e85471aaa227443e951f14fd057e01485230f6201e40af8d0d03e20634062803d0a8e355444c8885054607fc06a8a8114fe231c53c415b818a0a8c5304029808e056c18f802903e21444062803d02ca29dc0de839d03aa4e1ca4a8213017e0a9c5288a7882cb0a8c062415b818a00cc77481f1031a031401e85471aaa2294425815b2dce0a8c06b415b818a00f40f882b30a6900a60f885110dd60634062803d0a8e3554452884b113a235c26f8987054607fc01480d781aa0db453c40c583ee00cc0b280ad037a011c11480c5024a053c019816501aa067405685230e3e07c206ac38902b503160198165018a05f40ef836702b6035a062c047037a02b406a80c5006607c415982b1063e036c0ba80bf270d077e02381bd015a00cc0b281f103be34c4114c31f0b06036a0efc5450a76077c1a28080815b00cc00c80ad0379056e05f82648107020c35e815a841b14dc0cf811882bf01e44d4403d841a1e9423081f71ed62a241248a7f045218245008a81007a143436786eb18b214fc238815f2c05092623081f71ed62a242278ee114fa1e945d68a192e3e152c2cf94150aaa1dfc5409451021e11bc3348c40848f525447d803b29150906307814c847f1ba42188392847b0e2404c42379e46438211ac4371a9903be8bb82d72461008e077802304bd052e0a581990f72018408287e308ee0b84082422f80c21f8c23b41a5881a01720a6c1a50095002e005814c80ef002c03b422d80160f12043c00b010d026600580988407002c101422b8016111a0b4c00b02d1040e005810281b3002c06c422980162f0210dc00b05dd086600582c2842f002c17d41bb801606ea0c4c00b0311012e005804a8347002c0d140cb8016032a06bc00b01ad0596005816480e3002c038412b801604aa06dc00b01b502b600580ac823b002c08e40bf801602fa106c00b2215071600581c48413002c3ad41ff80162ac20fbc00b235907d6005918483e3002c0fa41e18016182a0efc00b152907760058c2e83a7002c2b441d1801632e20e7c00b03a50736005865c8393002c54941bf80162c320dec00b185106be005970a835b002cb71419d80163c9a0c3c00b2715060600587bc82fb002c58b417b801631720bac00b18d105c60058c0c82db002c6394161801631120aac00b158505260058a848283002c640413f8016315209dc00b14e104960058c968247002c627411b80162c2207bc00b183503d6005899c81c3002c4cd40d5801626b2062c00b135d02ce0058c568103002c644404180163132001c0032c5612a2001c0812a8a532424c806d000603ec07e8331066e4e8ca1f80c50d86449434384db008202ccafd94cd171d02ce0368003055a0e4c1a640418252047c76340038006010426d84dd01a9010600184db09ba0ec4005837e800701e40409545299217a4020806d08ee0d7406f8155160e540c07e8331016602c42ac838b04ee50a400183492d450206b1584a900da038407e8477002a005c040873701be09a45ec86c32a0605d405b8425223a5332070c4dd09b61354070835b084a014c69c843504160aec13e802681c3137425440d5a9962e3a04dc8f91cad024614b816080ff002c21a846c80cb418c183833480bb002c236404780163d5a016c02d00160a7c14e8a28805b002c10c40298016316456d86a30a69004600581c5161a4e2c3568c28801f0b3c7ba400b8016009ca5d800f024a00443be87810f660e541c9805d043a544c104805101220054014401395122a0c50c80e114f10046005800f0022019412e940b004d004600580e7024a002c2788026801f0124005809b008e01040059441001e0f7c124856725be04942f08011005a009a007c0470026003c03f867308ce002c6118ca307a603e490485b30b7e0b140df80d529be009a06ac047001e19cc2338402808f004403f867308ce002ca8b80d5008e328c18d80f50012049402a404781aa002c0de80112882011c013802d0282007a06ac00b013752ec0134011a2d21ecc339846700165104b0e800f0022188c3e884a880ff011c005833900ca2b1c339846704d251040ff858480cb002c073400d801a5b02031c0eb04890036006813b264d017e89e93dc80bb002c013404780160062022cca3095100b6a6f91f48017011c005805d040e19cc00b81b70ca20e6c9e8802d008a02dc02984a8808b011c02e800b040e541c9e8400b808e194400b847300ba007406e820f005a37a413586730016197c2338ca325be09242e9828709da087412e91f4805b00b40238211041e075cb278651002e11cc1c68104805b00b408d802d008e57fc10380450556593a016c05d0bd657fc10390ef008e502c6c98221059219cc20c93d102f6)))) (q (q (ReplayFast.packedGroup 6 0x1a9c8754023811e290200fc0230026007c01487ad006a3dac01e832b054602640fa81c515e2211c42288d7119a1d3453686090c2209d408781d0807b007c0c34035803e00d406c8c50806b004c011832b00521eb40e28af11092228406d81ac8047007c0308023029e0394629402380c2007c06a81ac803f00cc01e801f029e010200fc03d003e02cc0358023006a29d42a48a16804700f42c6801f016601ac014845d0326009c6aa88a51096008c01a8a75142e29b4159831f0026059c53186dd29520a340ed80cb0206005406f8121034a0d6a059c029006638da011c01f00d600a401e845d00260a8c53a8023142d01ae03c8214803f00f401981e7003d0106035801e807b00a4151801314de00f40f380cd0f7200a43d687e300c2534c0b78a170aaa031c352818b0a3629b201ec1e70296314a01ac2a3005300a405981e7005202cc7b58123002604ec09f803506ce494a01ac0290166004c01a816f007a046c2ba8110807b04fc01480b31ed6048c009813b06f2494a01ac02901663dac09180350236051c0f3813e806b00a40a780b280531ce401e80e50246018408d8381005203dc01380e5024604fc09d8013006a0264195816103a2054201ec027005203dc1988739027600cc29080f50dba048c08d801f051a004c22f802300821cd401e80cba70a009a01ec02703b600540788eb301bd00a639c813b031e00a4072813f02460c9c36880e100c205bc08d93e9108a233400986a112e21d34286804107420582014c7390066009c19b80f502261ee40cc85a50052086417b80130726042c27f402983321ee4013833705ee032ca2c8013064208ec01e842b01e600a408f403d804e0cdc0b79443007a14140b0411380661ce407a811b0276048c22f82b30642004a07ac06b00c2007c09140e18e721bac90a80e502360184091401f803e02cc1518a74803f0864089801f0276038407a811b08be0ac200fc2a30432285c22e801e822708640728027022604ec19b8ced002605bc22e86aa82270864089924102dd044e1b781910e3a117c2a28b19113623340bc8012821f0e840b740d9827e0a8c06c40f9834a53da072c0d901aa0a8c05940d994e6004c09d87a50656036450b8af11092228406dc5150605036606a814f14e9035606a8a7300261a8419596bb14da078ca858a1681ab0354151813e81ab036439c845f0026035491240d981b6227446b860901b1036e28a8b6881b3145406c87a10e72026437d87010da21b3c18f81c9035e03e417f40d981b20a8c08d40d9802624c40c340d1a2f64d4406882eb017a43d206bc0d302560fba017c02f036103561bd80b2819b0dec53a40c5853a0a8c02540bf85e60dda047cf6b148e211c46b818b012e26ec13a8a3d011e28ec1d08a3e815b093408940ab85aa3dba04fc36729c2027a054c1b326f1025e375824081073ecc1e482cc8103184c02e406987ba2142023c3f707fe0eba01fc197076900a6922864480470de415995fd05c6457a00fd0490027007c15180ad0046012c009861f005100d61988dd08053004c7b5812500c205f41c085230f46007c0c7817b01b6261c42488450fde21044669215031200a40a083a101021c6ca7a8543021e0394ad293d3128e04dc1c280ab280a00d40664029803e063c0098f6b024a0e044c38847106221f428695e10da6071c0b6828f2b0605c2011c29d003f007c0098029004629fa014c013003e52bc2aa801f0026148453b86d5005229f40308a1902923dac544879f150228d4975863f14f500f62d281990f720b2c36d862c8053007ca678012803f07fc29180131ed62a2400f8a19005229f4023803d0662485453b403d8a46004c7b58a1902922a24289829f03820a445198a7714c201a48714029803e004c50c8523029200a418f95b701da10ac84b822f0d920a4453040298026127c0a48f6b15124fa4423808f11ae2a041d088ff14fd007e030801382ca005c041831f008e06f400985832b6d004e0b28029037a020c18f801f14fa005c04b82c7002500a60de804701060c7c00f816514fa005c85a831f2b6e01a40ea82690ae2091a009c1651512031401e81f11432374c44c88370a9200a4489890f0f5600cc53c8013021a0dd4693861b0b7218bc330803f006a3774340967501521f54411951b114d020e00f816514fa005c062803d03e2020c54482b3143206540368345240204649568a78810706f400f816514fa005c062803d03e2053c06a8a1914f20db4698903d0a6e14f454081b51b8626040418114805307c406c85230a2a02fc0f88165005228640c68017018a00f447888a51096517c06b96ea817f06f402380d90052007c0b28a7d002e031401e831f2b6e38ecaba938703aa1e1c10980bf04420f546f58012822b15744d989808107020ca4540d983e205940148a19018a00f406c8a890d6629e40f8801f02ca29f400b80c5007a049c1598a61063e0b1a06cc1650052286400f8a7d018a00f40f881390a9e0d9c54081351099025e00b816502b2007c53e819500da03642b993e52b8a1094273819f027a045411a81528053053c0f8801f02ca29f4062803d00520d9c10683131a6100a60b2801f012e29f200fc0c500663ba40de802904aa00a40a7801f0a4607c40b284491511007e00c802902b20594544812714c2056c0f880c5007a) (q (ReplayFast.packedGroup 6 0xbc003802b043a03f407d8129020601b400a90e3067200c4589827101623b92018cf6b000e040c001800b2b062764321948b083e02f2017c013005600bc03185e7028a06ac1318221043e0874003800b21c601e43a987590672102458983ce805f002c0d5807b1a0d00ae003802680374c4c0f4819b26260f841fc8fb6800f06ac0038210801f004c00581ab0af2055c04183f50475001e00d81ab001e000c0848033002607b400580071d3e3ce401783f1005606ac0058f39013a0fd460988a908360d62015c013001e000c00381ab001600ac79c402f80164052003c00f03da004c00d8003002a002c0d5800722ea3bb4716849f017602dc14c400783da00cc00d800f000606ac0848de10362201c3ee87d30026002c0d5802f07ea001c805402f9bc206c440387dd0fa600ba015c01b03da004c0078003006606ac0848de10362201c3ee87d300560fd4017c02f000f0274003402f801640ca015c00f03da004c00d8003002a06ac084803300165b6c8058f311a420274247849f0b3a4f22010c1ab001600848ea83f50016488416b9306801f006c009800f001606ac028919f07ea47da00dc013001e006c001802f0056005a017c00b22f100ae009800f0036000c01081a1008606ac10580550056136419b842f288e0772015c013001e008401981ed0356002c8ea8031005e1ffc437906b00561c2c5bc833320b607d48d481af0e7e07ba015c01300560b5c9b584a108fe13a40e8402b802606ac00591d51eea40e404c82af21b603ba010c00b230d006e009800f005606ac00591f70042006a015c00b27310086028800b03560abc0b5841907f60ada00dc00b2075003e00d8013001606ac0108003001e02fc89d40218036004c01d81ab00160ffc5d1401b8356004c00580210056000c00d917507e6403a00dc00300260ffc00d402b8042004c015806907e60122015c1ab0016011a010c0210342010c00181ab0416176401980130016011416b80651dda19047f68fd9005619940d180af0ffe200c131805510464fe4a028fc52ce20cec15a82f72cca463a032c0170042004c02282d707d6068402180030356082c0f6805500ca136419b842f288e0774992406587fe06ac05483fd0832147a022c017002600840018065008606ac1058055008901960058f7503563bb480792351ee5015613182711a1e03f405840458042068402240218042005a022c1ab01090086009807d0bce06ac105826300420764139821d08ae069c3428245028a0d22010c03303da06ac7f78cf710064fe43ff88230426004c03e80410416176402282d50112015402480650cca501434180af1e2a59c419d82b505ee59941f38020811306ac009807d0082082c1f583ff1cae43a2022c01f006607b40d58fef19ee200c9fc88070fba082c0e380130016022402a80491de624ec0228e110c2a185c13786f70dde058a044c1ab00820216105800b07d60ffc72b922a80fb176400581ab007a27144129191046648cc244407b806606ac7f78cf710064fe4005803d138a08cc33282d71fe217f4350863680d3002c176406580163c6416a8f6c80ab002c9d2405180164a32024c00b01563c6a01dc00b06ee0b941678f0a8043002c78982d51ed1006e00581ab201e5b6c1fb91232329003e00582e7001d002e00d800b035615fa005c00b0356008401d80a1028a2bda010c0130036002c0d5802101ce009c1319063043e01a403e95968043008400b80b50356098c83186252b2e171418480fd00da015430e40218026006c0d580e7004e0064062806520c601ecac183470012017c2ff805d0d7e034200dc1ab0092002c0d58211041600840428353060e1a2c2f3803b05b61f0c36387090f92006c7468e928043002c0d5821104160c1c5338043016a00840284085802e002c0d5821104161a54183906306a6088c131827310b209c440a833703320824271806a80f7002c9ed8339020603ac17e84e303a501be9a883fd1fc101ae15f8d99058101a60d584fb049a02b40ae906d05d60ff49474045810a022403d403787d249c2005c1ab0016004c0348045000600dc10282e5049d00de03580e700d6004c01b800b04ca53840388369045901ae0058037008a06ac2fd964329c2005a022c04501ce002c0d58268808b00dc00581ab0bf6082c0eb80452b2e23a418c4045808a004a034c00b0356084413480a4806f009c01b81ab041635442544045835615f4100914e804316ec390400b80160084acb834f00d2535405a8015008a42e2034c00b004200dc0289633004d01469d685bf14ce07ac0288720806f06ac10880268043002c036803700420c1c00580030356015413f96c7057217b43494055860e0c2405a824300060054772826d217216ec07e878100de23cc0a140218042002c05a81ab014a005401b80ed020e3b9444b827304c500de0138021866200da005c06900761a2c082800b00420c2c57a80090b5e04040e5819900a9008600c800b80d206ac082868b0076082c3e18307011a008400d80b9069e0e8c18586c30472541c1eb800b04f501a60358013035601a4717919505d6093c716822507ee033a035c01300d608dc7a983ff05d6437204bc0190299023e04b81ce80d73c441758fae80c307ec0fc812c8083028c03c8d34807b0bac45b40359d2e250c9d140298356) (ReplayFast.packedGroup 6 0x55840028dfd04ba462a000c001001a09940dc800b002a006400e962b00061264892820f004212a200ec001001a00741038025008e00340dc800b002a007a012c00d003a081c0dc80010016005446c801f80da085a00ec001001a004c13281b90016083c00781a1008e00441ed82dd025a08ec01c8036802300546c280310041003e46c919505ba44ba006c2690003002c00a8001001e00740dc966f04ba12a400d964f034210640b9800d00220284051400d80160004007801d037212a42de800d2c560f6c00d841904ba59bc00a80190476449c39f944322560e440c28099011205da00ec001000d004600c805a801f082c007800b002a06e412e80630002006404c83da801f002c001820e8003002c0078001002206e4b37825d007601c40d08d8480230004002c00b002a084403081a11b0a007a000c00f00160064105825d00e20014000809900d60fec1fc8fea800b002c1058019001e097403880110342593c0dc841900a6009400280990039009603a8056800b0064002800b002a0e4c02d91f3070603fa00ed08726f23f849bb82f52671004604c9194801f002c00a801900061b0c10784d51b0a01c406980648017006400e800f0016593c26b801128ba009400d804f1ed60144051404f803a174400e81b90016593c008804728ba06dc10b4025803a002cb27801128ba003c26884d7036e06e401286b5009e108c029809b00a9013e7b582650032189c039804f00a2013202ac00f00160074b2780251ed60044a2e84d109ae0064029802900a3010c03d803f0a2a3fea023c08d067d009600e81b9036e002cb27800f09a200441328019224a0084a2e8067001e002c00e81b9036e593c268801104ca0064892802128ba10640298025014e00a2010cd852ac200bc0274011803a002cb27800f09a206dc0dc801905b6004400d841900423dac35a805d071e030422640218022002c00c800f05b6007412e964f036e06e43608687020a081c03c8021000a0142008c00b0032003c00e825d2c9e134426b81b700e200146c2809500221f642cf81808043008402a4011a24a106402387d9030206641f2400b801e007400c835b095200447b5800b00ba15c43ab843904a5004600e800f00d2004446c8207036e06e400c86c304ce15cc10b4069801e007400c820f06b612a465185a31a72109423280690eae0ecc1294069803201460c087d88023003c00e81b9003209741ad84a900e20014008800b1ed6099a008c75d0fb216640c0400f803a06dc0dc800f020a081c008964f28ba2a840288067842e0cfa028c01d0022003cb278aa128ba041410381b70372106410b802586ee02fc042806680230074082800f0026045c8888011040e06dc0dc808300fa014402693df009d003e00e825d020a003c00d807100d2593c103831f0026006404a806f070e00947708180812b006401f8f6b0b1215c4021807b0a2a406c8e2812f214501be00d807100320cc4052406b80de4dda007c01d00d2593c082820704ba06dc0dc80130832107c2728097089e0c7c12e83670032003c1c48387004a06042cd83e4801f00fc18f93df001e02947b5871f008501a600e825d095201c4008d195003202640a78ea3002100ee12e8019041e12a48ca9561231601c40558dfc8053012415d803a804b004401f807b00d21f8ca858042803b0844009826300c2082c00380592ac200740c185e70082361401883ec803b098c183906300520b04035868f0049006600c83370039023605f837700ce1064042d2c720aa0bd4958401d803a0a9410780e9074612a424c8094803b007405481c31caa021406e808c81530844152820f01d212a41d184991b0900a615f80a9005101563748835047d007e02a801e815b538400f409f813e007a055c26b0479001e0038132802309ac008402784d6009a054c26b06bd02661358098814b09ac11540a382d2007a050c257003d02761358218812f06ec00f408da1c6007a044c97d003d0216239801e8107116c00f4081800e04c203ec453003d01ee13581c480f3094400f40719546007a034c26b03e90196687801e80c7038c00f4061800e06a202dc26b03a101464b4801e809b302400f4049ab06007a023c26b039900161358004808b09ac0df404384d606b201fc26b030d00f60038da6807709f400f4033800e4522018c221003d00be10f801e8057001c8c94029843a007a010c56d1a9e2fb402d803e801f0ef4209400b895202041ad40078052002c1ad844f000e0084030944300da0054061804b003201343d2802701ce06ac134826306ce087410f856f005a01c40cc80c5021a0794a4885b913de074c29b8323147e03e488e967f001d002e003802100c200a403680c300960064026802701ce002c0d5826904c60d9c10e821f044210a4016807103ca0314086949103a613741dd84d30026170c1f687028053004c010800700c206ac005804b0052199414d4021800e039c010800b035600ac001801303f607f48ea402b8042004c0fd81fd00a100860d582690056004c01780030042001c04b402f802606ac131802b06ce001c025800b005e009c00c81cf0952408c062821d043e03241a38a13146e1afc52081f324fe0b7c0e9402f800e012c3d681ab04c60c7c019800b007a32440bf8027012600b406289ff043a28da015c1ab04c6))) (q (ReplayFast.packedGroup 4 0x2c0068005012607940f0809f2449003600180010bad002e000804b039e1ea4062801900260ca4003802b006619a4049811d005a1c7c0118af0800f000404740058032000400194c9068d000e000800504ca001ca208003002a12a4013802f0016002488a80b71f1d002e00080070006510400288d9004e01b404f40038002000c0039441000a004c08b9111044e009c02480ad009a017c248400784d20016002825d00025104013807109510016000800500c2001c0d091150012012c013803d00a600a2002c0030002009c00280072a0e509c0388c2b0051001600980190002392c0a68d068007000400180270026510400784a904ba01c2001c01901020242000c00b000258ac254800504ca002c0008003041e0054ab08ca300b2180401a93ed0116474c05b9735002100160058001000658ac00684a8800300040028767003e0074254841f00350076000814f1ed6002c00a8269037216f41ad801d00ba10ec07e8736803f000400287670026002c13481b90b7a003a002c0011ed6002c00a80050952001c00d80872c9e107c4f980d6800b00041c4836700263dac0a7800b0032003418f800503720974038803f00f60274021927f0a2a011400e81a10b7a522c1989451040500767b5835b00fe0eca002c005041500360008389041e) (q (ReplayFast.packedGroup 1 0x9741bc822c80070004005829f0032002406281cf00260ca4003800300660ce4049830f023a086c4dd815528a20104030400b8002073c01380130096) (ReplayFast.packedGroup 0 0x17002600040019441001a00140498077005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36403 : (runProg 6 (evenMask 217) (s36403,get4 s36403 0) p36403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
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
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h68 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36403 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R Z6900 u70 70),(R u1 Z4 1)⟩,⟨(R u24 Z987 24),Z4701,Z7567,(R u24 Z987 24)⟩,⟨Z1871,(R Z5418 u90 90),Z1871,Z1871⟩,⟨(R u113 Z2636 113),Z6419,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3722,(R (R Z7027 u70 70) u108 108),(R Z273 u38 38)⟩,⟨(R u24 Z1183 24),(R (R Z4821 u72 72) u90 90),Z7672,(R u24 Z1183 24)⟩,⟨Z2108,(R Z5574 u90 90),Z2108,Z2108⟩,⟨(R u49 Z2927 49),(R Z6623 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z3978 u72 72),(R Z7161 u118 118),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R Z1363 u31 31),(R Z5088 u90 90),(R Z7764 u118 118),(R Z1363 u31 31)⟩,⟨Z2241,Z5863,Z2241,Z2241⟩,⟨Z3095,(R (R (R Z6728 u68 68) u70 70) u116 116),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z754 79),Z4302,Z7277,(R u79 Z754 79)⟩,⟨(R u32 Z1516 32),Z5245,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6140,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6823 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,(R Z6934 u70 70),(R u65 Z28 65)⟩,⟨Z1053,(R Z4761 u72 72),(R Z7594 u116 116),Z1053⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z5447,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u113 Z2739 113),Z6519,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3762,(R Z7051 u118 118),(R u24 Z369 24)⟩,⟨(R u24 Z1201 24),(R Z4847 u72 72),Z7696,(R u24 Z1201 24)⟩,⟨Z2137,Z5641,Z2137,Z2137⟩,⟨Z2978,Z6652,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z659 79),(R Z4024 u72 72),Z7187,(R u79 Z659 79)⟩,⟨(R u32 Z1395 32),Z5137,(R (R Z7788 u108 108) u116 116),(R u32 Z1395 32)⟩,⟨Z2318,(R Z5966 u68 68),Z2318,Z2318⟩,⟨(R u63 Z3139 63),(R (R Z6746 u68 68) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4364,(R Z7329 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5308,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2503 u108 108),Z6194,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3267 63),(R Z6839 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R Z6973 u70 70),(R u65 Z69 65)⟩,⟨Z1082,(R Z4780 u72 72),(R Z7623 u108 108),Z1082⟩,⟨Z2016,Z5494,Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R Z6558 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z455,Z3823,Z7110,Z455⟩,⟨(R Z1283 u90 90),(R Z4890 u72 72),Z7722,(R Z1283 u90 90)⟩,⟨Z2153,Z5820,Z2153,Z2153⟩,⟨(R Z3013 u90 90),(R (R Z6680 u108 108) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z707,Z4140,Z7227,Z707⟩,⟨Z1454,Z5192,(R Z7817 u118 118),Z1454⟩,⟨Z2355,(R (R Z6018 u68 68) u116 116),Z2355,Z2355⟩,⟨Z3195,(R Z6767 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z913,Z4448,Z7382,Z913⟩,⟨(R Z1762 u100 100),(R Z5328 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2532 113),(R Z6227 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R (R Z6860 u68 68) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z194,Z3668,(R (R Z6998 u70 70) u116 116),Z194⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z4799 u72 72) u90 90),Z7646,(R (R Z1124 u88 88) u118 118)⟩,⟨(R u36 Z2049 36),(R Z5520 u90 90),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u24 Z2863 24),(R Z6590 u116 116),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z512,Z3868,(R Z7134 u116 116),Z512⟩,⟨Z1303,(R Z5059 u90 90),Z7740,Z1303⟩,⟨(R Z2184 u108 108),Z5840,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3057 127),(R Z6706 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4247,Z7251,(R u15 Z732 15)⟩,⟨Z1496,Z5215,(R (R Z7835 u108 108) u118 118),Z1496⟩,⟨(R u102 Z2382 102),(R (R Z6084 u70 70) u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3225 u118 118),(R (R Z6790 u68 68) u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z961,Z4652,Z7444,Z961⟩,⟨(R u36 Z1823 36),Z5399,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2549 49),Z6320,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R (R Z6877 u68 68) u108 108),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R Z6908 u70 70),(R u1 Z12 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z4712,Z7572,(R (R Z1018 u88 88) u116 116)⟩,⟨(R Z1896 u38 38),(R Z5425 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u36 Z2664 36),(R Z6432 u108 108),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u15 Z314 15),Z3739,(R (R Z7031 u70 70) u116 116),(R u15 Z314 15)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R (R Z4825 u72 72) u90 90),(R Z7681 u108 108),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2113,(R Z5578 u90 90),Z2113,Z2113⟩,⟨(R u113 Z2946 113),Z6631,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z3990 u72 72),(R (R Z7165 u108 108) u118 118),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1370,Z5099,(R Z7768 u118 118),Z1370⟩,⟨(R u36 Z2247 36),Z5868,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3110,(R Z6732 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z760 15),Z4312,(R (R Z7284 u108 108) u116 116),(R u15 Z760 15)⟩,⟨Z1535,Z5289,Z1535,Z1535⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6148,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z6827 u68 68) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R (R Z6941 u70 70) u108 108),(R u65 Z34 65)⟩,⟨Z1064,(R Z4765 u72 72),Z7599,Z1064⟩,⟨Z1977,Z5452,Z1977,Z1977⟩,⟨(R Z2750 u118 118),Z6538,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3769,Z7073,(R u1 Z414 1)⟩,⟨Z1236,(R Z4878 u72 72),(R Z7702 u116 116),Z1236⟩,⟨Z2141,Z5681,Z2141,Z2141⟩,⟨Z2988,Z6659,Z2988,Z2988⟩⟩,⟨⟨Z676,(R Z4032 u72 72),Z7195,Z676⟩,⟨(R u32 Z1405 32),Z5169,(R (R Z7794 u116 116) u118 118),(R u32 Z1405 32)⟩,⟨Z2328,(R Z5996 u68 68),Z2328,Z2328⟩,⟨(R u127 Z3153 127),(R Z6751 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4400 u90 90),(R Z7350 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5312,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),Z6203,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6844 u68 68),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R (R Z6980 u70 70) u118 118),(R u1 Z91 1)⟩,⟨(R u24 Z1087 24),(R Z4784 u72 72),(R Z7627 u116 116),(R u24 Z1087 24)⟩,⟨Z2027,Z5498,Z2027,Z2027⟩,⟨(R u63 Z2826 63),(R Z6563 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z480 u12 12),Z3843,(R Z7116 u118 118),(R Z480 u12 12)⟩,⟨Z1290,(R Z4894 u72 72),(R Z7726 u108 108),Z1290⟩,⟨Z2159,Z5824,Z2159,Z2159⟩,⟨(R Z3017 u90 90),(R Z6686 u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z716,Z4173,(R Z7235 u116 116),Z716⟩,⟨(R Z1469 u31 31),Z5196,Z7822,(R Z1469 u31 31)⟩,⟨Z2364,(R (R Z6023 u68 68) u118 118),Z2364,Z2364⟩,⟨Z3200,(R Z6772 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z934,Z4464,(R (R Z7390 u108 108) u118 118),Z934⟩,⟨Z1785,(R Z5338 u90 90),Z1785,Z1785⟩,⟨(R u113 Z2536 113),Z6264,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R Z6865 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3684,(R (R Z7006 u70 70) u116 116),(R u1 Z213 1)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R Z4806 u72 72),Z7651,(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2064,(R Z5529 u90 90),Z2064,Z2064⟩,⟨(R u24 Z2875 24),Z6602,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3876,(R Z7140 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1307,Z5071,(R Z7751 u116 116),Z1307⟩,⟨Z2189,Z5846,Z2189,Z2189⟩,⟨Z3068,(R Z6712 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z742 79),(R Z4260 u90 90),Z7256,(R u79 Z742 79)⟩,⟨(R u32 Z1501 32),Z5219,(R (R Z7840 u116 116) u118 118),(R u32 Z1501 32)⟩,⟨Z2387,(R (R Z6092 u70 70) u116 116),Z2387,Z2387⟩,⟨(R Z3229 u118 118),(R Z6809 u68 68),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z967,Z4664,(R Z7459 u118 118),Z967⟩,⟨(R u36 Z1827 36),Z5404,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2576 113),(R Z6330 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3451,(R (R (R Z6881 u68 68) u116 116) u118 118),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R Z6913 u70 70),(R u65 Z20 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z4732,Z7578,(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R u102 Z1905 102),(R Z5430 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2669,Z6492,Z2669,Z2669⟩⟩,⟨⟨(R u79 Z340 79),Z3746,(R (R Z7036 u70 70) u118 118),(R u79 Z340 79)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z4834 u72 72),(R Z7687 u118 118),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2125,(R Z5582 u90 90),Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z6640,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z3994 u72 72) u90 90),(R Z7171 u116 116),(R u15 Z634 15)⟩,⟨Z1382,(R Z5108 u90 90),Z7775,Z1382⟩,⟨Z2254,Z5872,Z2254,Z2254⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6738 u68 68),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z767 15),Z4324,(R Z7288 u118 118),(R u15 Z767 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5295,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2475,Z6155,Z2475,Z2475⟩,⟨(R u127 Z3258 127),(R Z6831 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R Z6960 u70 70),(R u1 Z38 1)⟩,⟨Z1072,(R Z4769 u72 72),(R Z7609 u116 116),Z1072⟩,⟨Z2001,Z5486,Z2001,Z2001⟩,⟨Z2768,Z6544,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z3794,Z7097,(R u65 Z434 65)⟩,⟨Z1259,(R Z4882 u72 72),(R Z7707 u108 108),Z1259⟩,⟨Z2145,Z5692,Z2145,Z2145⟩,⟨Z2992,(R Z6667 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z690,(R Z4040 u72 72),(R Z7200 u118 118),Z690⟩,⟨(R u76 Z1428 76),Z5179,Z7802,(R u76 Z1428 76)⟩,⟨Z2344,(R Z6002 u68 68),Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R Z6755 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z887,(R Z4413 u90 90),(R Z7360 u118 118),Z887⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5319,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6212,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),(R Z6849 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R Z6984 u70 70),(R u65 Z126 65)⟩,⟨(R u24 Z1091 24),(R Z4791 u72 72),Z7633,(R u24 Z1091 24)⟩,⟨(R u36 Z2035 36),Z5504,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2841 127),Z6568,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 Z486 76),Z3854,Z7122,(R u76 Z486 76)⟩,⟨Z1294,(R Z4898 u72 72),(R Z7731 u116 116),Z1294⟩,⟨Z2170,Z5829,Z2170,Z2170⟩,⟨(R u63 Z3025 63),(R Z6691 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z721 u70 70),Z4190,Z7239,(R Z721 u70 70)⟩,⟨Z1479,Z5203,(R Z7826 u108 108),Z1479⟩,⟨(R Z2374 u38 38),(R Z6062 u70 70),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3209,(R (R Z6777 u68 68) u118 118),Z3209,Z3209⟩⟩,⟨⟨Z941,Z4500,Z7412,Z941⟩,⟨(R Z1813 u100 100),Z5349,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2541,(R Z6282 u116 116),Z2541,Z2541⟩,⟨Z3352,(R (R Z6869 u68 68) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3701,(R (R Z7014 u70 70) u118 118),(R u65 Z238 65)⟩,⟨Z1167,(R Z4810 u72 72),(R Z7657 u116 116),Z1167⟩,⟨Z2084,(R Z5562 u90 90),Z2084,Z2084⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6608,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z550 79),Z3880,(R Z7149 u116 116),(R u79 Z550 79)⟩,⟨Z1311,Z5075,(R Z7756 u116 116),Z1311⟩,⟨Z2198,Z5850,Z2198,Z2198⟩,⟨Z3085,(R (R Z6716 u68 68) u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z746 79),Z4282,(R Z7262 u116 116),(R u79 Z746 79)⟩,⟨Z1506,(R Z5223 u90 90),(R (R Z7844 u108 108) u118 118),Z1506⟩,⟨(R u102 Z2391 102),Z6104,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3235 63),(R (R Z6815 u68 68) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z974,Z4680,(R Z7471 u116 116),Z974⟩,⟨(R u36 Z1831 36),Z5409,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2595 49),(R Z6338 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,(R Z6888 u70 70),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R Z6925 u70 70),(R u65 Z24 65)⟩,⟨Z1046,(R (R Z4754 u72 72) u90 90),(R Z7586 u118 118),Z1046⟩,⟨(R u102 Z1951 102),Z5439,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2706 49),Z6504,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3758,Z7046,(R u79 Z346 79)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z4841 u72 72),(R Z7692 u108 108),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2133,(R Z5586 u90 90),Z2133,Z2133⟩,⟨Z2965,(R Z6646 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z648 79),(R Z4000 u72 72),Z7181,(R u79 Z648 79)⟩,⟨Z1390,(R Z5113 u90 90),(R Z7780 u118 118),Z1390⟩,⟨Z2300,(R Z5959 u68 68),Z2300,Z2300⟩,⟨(R u63 Z3126 63),(R Z6742 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4356,Z7300,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5301,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2494,(R Z6160 u116 116),Z2494,Z2494⟩,⟨(R u127 Z3263 127),(R Z6835 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R (R Z6968 u70 70) u116 116),(R u1 Z42 1)⟩,⟨(R u24 Z1077 24),(R Z4776 u72 72),(R Z7615 u116 116),(R u24 Z1077 24)⟩,⟨Z2009,Z5490,Z2009,Z2009⟩,⟨(R Z2778 u38 38),(R Z6551 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3813,(R Z7102 u108 108),(R u65 Z446 65)⟩,⟨Z1274,(R Z4886 u72 72),(R Z7715 u116 116),Z1274⟩,⟨Z2149,Z5707,Z2149,Z2149⟩,⟨Z3003,(R Z6675 u108 108),Z3003,Z3003⟩⟩,⟨⟨Z696,(R Z4048 u72 72),Z7221,Z696⟩,⟨(R (R Z1442 u90 90) u96 96),Z5187,(R Z7811 u108 108),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2349,(R (R Z6010 u68 68) u108 108),Z2349,Z2349⟩,⟨Z3177,(R (R Z6762 u68 68) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z903,(R Z4418 u90 90),(R Z7378 u108 108),Z903⟩,⟨(R Z1737 u38 38),Z5324,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2528 113),Z6219,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),(R (R Z6854 u68 68) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R (R Z6990 u70 70) u118 118),(R u65 Z130 65)⟩,⟨Z1095,(R Z4795 u72 72),(R Z7640 u116 116),Z1095⟩,⟨Z2039,Z5508,Z2039,Z2039⟩,⟨(R u127 Z2850 127),(R Z6583 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z498 76),Z3861,Z7128,(R u76 Z498 76)⟩,⟨Z1298,(R Z4902 u72 72),(R Z7736 u108 108),Z1298⟩,⟨Z2180,Z5834,Z2180,Z2180⟩,⟨(R u127 Z3049 127),Z6700,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4242,Z7244,(R u15 Z727 15)⟩,⟨Z1490,Z5207,(R (R Z7830 u116 116) u118 118),Z1490⟩,⟨Z2378,(R Z6071 u70 70),Z2378,Z2378⟩,⟨Z3216,(R Z6783 u68 68),Z3216,Z3216⟩⟩,⟨⟨Z950,Z4628,Z7434,Z950⟩,⟨(R u36 Z1819 36),Z5393,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2545 49),Z6312,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3375,(R Z6873 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z261,Z3708,(R (R Z7020 u70 70) u118 118),Z261⟩,⟨(R Z1177 u88 88),(R (R Z4814 u72 72) u90 90),Z7667,(R Z1177 u88 88)⟩,⟨Z2096,(R Z5569 u90 90),Z2096,Z2096⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6615,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z557 79),Z3884,(R Z7156 u118 118),(R u79 Z557 79)⟩,⟨Z1345,Z5084,(R (R Z7760 u108 108) u116 116),Z1345⟩,⟨(R Z2236 u108 108),Z5857,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3091,(R (R Z6721 u68 68) u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z750 79),Z4296,(R Z7270 u118 118),(R u79 Z750 79)⟩,⟨(R u32 Z1512 32),(R Z5233 u90 90),(R (R Z7848 u108 108) u118 118),(R u32 Z1512 32)⟩,⟨Z2397,Z6131,Z2397,Z2397⟩,⟨(R u63 Z3244 63),(R Z6819 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u24 Z981 24),Z4688,(R (R Z7480 u108 108) u116 116),(R u24 Z981 24)⟩,⟨(R u36 Z1835 36),Z5414,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2632 113),Z6348,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3464,(R Z6895 u70 70),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R Z6902 u70 70),(R u1 Z6 1)⟩,⟨(R u24 Z988 24),Z4704,Z7568,(R u24 Z988 24)⟩,⟨(R Z1892 u38 38),(R Z5419 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2645 u116 116),Z6423,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z300,Z3724,(R (R (R Z7028 u70 70) u108 108) u116 116),Z300⟩,⟨(R u32 (R u24 Z1184 24) 32),(R (R Z4822 u72 72) u90 90),(R Z7678 u108 108),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2109,(R Z5575 u90 90),Z2109,Z2109⟩,⟨(R u49 Z2932 49),(R Z6624 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z3980 u72 72),Z7162,(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1364 u31 31),Z5089,Z7765,(R Z1364 u31 31)⟩,⟨Z2243,Z5864,Z2243,Z2243⟩,⟨Z3096,(R (R (R Z6729 u68 68) u70 70) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z755 79),Z4303,(R Z7281 u118 118),(R u79 Z755 79)⟩,⟨Z1519,Z5255,Z1519,Z1519⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6143,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z6824 u68 68) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,(R Z6935 u70 70),(R u65 Z30 65)⟩,⟨Z1057,(R Z4762 u72 72),(R Z7595 u118 118),Z1057⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z5448,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u113 Z2743 113),(R Z6527 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3763,(R Z7063 u108 108),(R u24 Z372 24)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z4848 u72 72),Z7697,(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2138,Z5648,Z2138,Z2138⟩,⟨Z2981,(R Z6654 u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z660 79),(R Z4026 u72 72),Z7191,(R u79 Z660 79)⟩,⟨Z1398,Z5166,(R (R Z7789 u108 108) u118 118),Z1398⟩,⟨Z2319,(R Z5990 u68 68),Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z6747 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4368,(R Z7341 u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1659,Z5309,Z1659,Z1659⟩,⟨Z2504,Z6195,Z2504,Z2504⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6841 u68 68),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R Z6975 u70 70),(R u65 Z70 65)⟩,⟨Z1083,(R Z4781 u72 72),(R (R Z7624 u108 108) u116 116),Z1083⟩,⟨Z2022,Z5495,Z2022,Z2022⟩,⟨(R u63 Z2820 63),(R Z6559 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z459,Z3827,Z7111,Z459⟩,⟨(R Z1285 u90 90),(R Z4891 u72 72),(R Z7723 u108 108),(R Z1285 u90 90)⟩,⟨Z2154,Z5821,Z2154,Z2154⟩,⟨(R Z3014 u90 90),(R (R Z6682 u108 108) u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z709,Z4164,Z7228,Z709⟩,⟨Z1464,Z5193,(R Z7818 u108 108),Z1464⟩,⟨Z2358,(R (R Z6019 u68 68) u116 116),Z2358,Z2358⟩,⟨Z3196,(R Z6768 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R Z914 u90 90),Z4452,(R Z7385 u116 116),(R Z914 u90 90)⟩,⟨Z1765,(R Z5333 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2533 113),(R Z6228 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,(R (R Z6861 u68 68) u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3670,(R (R Z6999 u70 70) u118 118),(R u1 Z200 1)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R Z4800 u72 72),(R Z7647 u108 108),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2050,(R Z5525 u90 90),Z2050,Z2050⟩,⟨Z2871,(R Z6592 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z525 15),Z3873,(R Z7135 u118 118),(R u15 Z525 15)⟩,⟨Z1304,Z5061,(R Z7745 u116 116),Z1304⟩,⟨(R Z2185 u108 108),Z5841,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6707 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4254,(R Z7252 u108 108),(R u15 Z734 15)⟩,⟨Z1497,Z5216,(R Z7836 u108 108),Z1497⟩,⟨(R u102 Z2383 102),(R Z6087 u70 70),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3226,(R (R Z6791 u68 68) u118 118),Z3226,Z3226⟩⟩,⟨⟨Z964,Z4656,(R Z7450 u116 116),Z964⟩,⟨(R u36 Z1824 36),Z5400,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2550 49),Z6322,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3417,(R (R Z6878 u68 68) u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R Z6910 u70 70),(R u1 Z15 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z4716,(R Z7573 u108 108),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z1897,(R Z5427 u90 90),Z1897,Z1897⟩,⟨Z2665,(R Z6438 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u15 Z315 15),Z3741,(R (R Z7032 u70 70) u118 118),(R u15 Z315 15)⟩,⟨(R u24 Z1188 24),(R Z4831 u72 72),Z7684,(R u24 Z1188 24)⟩,⟨Z2115,(R Z5579 u90 90),Z2115,Z2115⟩,⟨(R u113 Z2947 113),Z6632,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z618,(R Z3991 u72 72),(R Z7166 u108 108),Z618⟩,⟨Z1371,Z5100,(R Z7771 u108 108),Z1371⟩,⟨Z2248,Z5869,Z2248,Z2248⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6735 u68 68),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4316 u90 90),(R (R Z7285 u108 108) u118 118),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1536,Z5290,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6150 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6828 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z35,Z3570,(R (R Z6943 u70 70) u116 116),Z35⟩,⟨Z1069,(R Z4766 u72 72),(R Z7600 u108 108),Z1069⟩,⟨Z1980,Z5453,Z1980,Z1980⟩,⟨Z2755,Z6539,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z415 1),Z3771,Z7076,(R u1 Z415 1)⟩,⟨Z1242,(R Z4879 u72 72),(R Z7703 u118 118),Z1242⟩,⟨Z2142,Z5683,Z2142,Z2142⟩,⟨Z2989,Z6660,Z2989,Z2989⟩⟩,⟨⟨Z682,(R Z4034 u72 72),Z7196,Z682⟩,⟨(R u32 Z1407 32),Z5174,(R Z7795 u116 116),(R u32 Z1407 32)⟩,⟨Z2339,(R Z5998 u68 68),Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R Z6752 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z864,(R Z4408 u90 90),(R Z7351 u118 118),Z864⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5313 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),Z6204,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),(R (R Z6845 u68 68) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R Z6981 u70 70),(R u1 Z92 1)⟩,⟨(R u24 Z1088 24),(R (R Z4785 u72 72) u90 90),(R (R Z7630 u116 116) u118 118),(R u24 Z1088 24)⟩,⟨Z2028,Z5499,Z2028,Z2028⟩,⟨(R u127 Z2834 127),(R Z6564 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z481 u12 12),Z3845,Z7118,(R Z481 u12 12)⟩,⟨Z1291,(R Z4895 u72 72),(R Z7727 u116 116),Z1291⟩,⟨Z2167,Z5825,Z2167,Z2167⟩,⟨Z3018,(R Z6687 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z718 u70 70),Z4176,(R Z7236 u118 118),(R Z718 u70 70)⟩,⟨(R Z1470 u31 31),Z5200,(R Z7823 u108 108),(R Z1470 u31 31)⟩,⟨Z2367,(R (R Z6024 u68 68) u118 118),Z2367,Z2367⟩,⟨Z3201,(R (R Z6774 u68 68) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z935,Z4468,(R Z7392 u116 116),Z935⟩,⟨Z1808,(R Z5339 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2537 113),(R Z6274 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R (R Z6866 u68 68) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3686,(R (R Z7007 u70 70) u118 118),(R u65 Z232 65)⟩,⟨Z1129,(R Z4807 u72 72),Z7652,Z1129⟩,⟨(R u102 Z2070 102),(R Z5530 u90 90),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u24 Z2878 24),Z6603,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3877,(R Z7142 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1308,Z5072,(R Z7752 u118 118),Z1308⟩,⟨Z2191,Z5847,Z2191,Z2191⟩,⟨Z3071,(R (R Z6713 u68 68) u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z743 79),Z4262,Z7257,(R u79 Z743 79)⟩,⟨(R u32 Z1502 32),Z5220,(R Z7841 u116 116),(R u32 Z1502 32)⟩,⟨(R u102 Z2388 102),(R (R Z6095 u70 70) u118 118),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3232 63),(R Z6811 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z969,Z4668,Z7460,Z969⟩,⟨(R u36 Z1828 36),Z5405,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2577 113),(R Z6332 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3452,(R (R Z6882 u68 68) u116 116),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R (R Z6914 u70 70) u116 116),(R u65 Z21 65)⟩,⟨Z1023,(R Z4751 u72 72),Z7581,Z1023⟩,⟨(R u102 Z1906 102),Z5431,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2700,Z6494,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z341 79),Z3747,Z7042,(R u79 Z341 79)⟩,⟨(R u24 Z1192 24),(R Z4835 u72 72),Z7688,(R u24 Z1192 24)⟩,⟨Z2128,(R Z5583 u90 90),Z2128,Z2128⟩,⟨(R u113 Z2956 113),(R Z6642 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z3995 u72 72) u90 90),(R Z7172 u118 118),(R u79 Z645 79)⟩,⟨Z1383,(R Z5110 u90 90),(R Z7777 u108 108),Z1383⟩,⟨(R u36 Z2256 36),(R (R Z5954 u68 68) u70 70),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6739 u68 68),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4348,(R (R Z7290 u116 116) u118 118),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5296,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2477,Z6156,Z2477,Z2477⟩,⟨(R u127 Z3259 127),(R Z6832 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,(R Z6961 u70 70),(R u1 Z39 1)⟩,⟨Z1074,(R (R Z4770 u72 72) u90 90),(R Z7610 u118 118),Z1074⟩,⟨Z2002,Z5487,Z2002,Z2002⟩,⟨Z2775,Z6546,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z437 65),Z3795,Z7098,(R u65 Z437 65)⟩,⟨Z1260,(R Z4883 u72 72),(R Z7709 u116 116),Z1260⟩,⟨Z2146,Z5697,Z2146,Z2146⟩,⟨Z2994,(R Z6668 u118 118),Z2994,Z2994⟩⟩,⟨⟨Z691,(R Z4042 u72 72),Z7217,Z691⟩,⟨Z1429,Z5183,Z7807,Z1429⟩,⟨Z2345,(R Z6003 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R Z6757 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z888,(R Z4414 u90 90),(R Z7374 u116 116),Z888⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5320,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6214 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R (R Z6851 u68 68) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R Z6985 u70 70),(R u65 Z127 65)⟩,⟨(R u24 Z1092 24),(R Z4792 u72 72),Z7634,(R u24 Z1092 24)⟩,⟨(R u36 Z2036 36),Z5505,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2846 127),Z6570,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 Z489 76),Z3858,(R Z7123 u108 108),(R u76 Z489 76)⟩,⟨Z1295,(R Z4899 u72 72),(R Z7732 u118 118),Z1295⟩,⟨Z2171,Z5831,Z2171,Z2171⟩,⟨(R u63 Z3036 63),(R Z6692 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z722 u70 70),Z4204,Z7240,(R Z722 u70 70)⟩,⟨Z1480,Z5204,(R Z7827 u116 116),Z1480⟩,⟨Z2375,(R Z6063 u70 70),Z2375,Z2375⟩,⟨Z3210,(R Z6778 u68 68),Z3210,Z3210⟩⟩,⟨⟨Z943,Z4502,Z7425,Z943⟩,⟨(R Z1814 u100 100),Z5350,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2542 49),Z6292,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R Z6870 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3703,(R (R Z7017 u70 70) u108 108),(R u65 Z239 65)⟩,⟨Z1168,(R Z4811 u72 72),Z7659,Z1168⟩,⟨Z2089,(R Z5563 u90 90),Z2089,Z2089⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6610 u108 108),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z551 79),Z3881,Z7151,(R u79 Z551 79)⟩,⟨Z1313,Z5076,(R Z7757 u118 118),Z1313⟩,⟨Z2212,Z5851,Z2212,Z2212⟩,⟨Z3086,(R (R Z6718 u68 68) u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z747 79),Z4286,(R Z7263 u118 118),(R u79 Z747 79)⟩,⟨Z1507,(R Z5228 u90 90),(R Z7845 u108 108),Z1507⟩,⟨(R u102 Z2392 102),Z6112,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3237 63),(R (R Z6816 u68 68) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u24 Z976 24),Z4681,(R Z7472 u118 118),(R u24 Z976 24)⟩,⟨(R u36 Z1832 36),Z5411,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2596 49),(R Z6340 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,(R Z6889 u70 70),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R (R Z6927 u70 70) u108 108),(R u65 Z25 65)⟩,⟨Z1048,(R Z4755 u72 72),Z7588,Z1048⟩,⟨(R u102 Z1952 102),Z5440,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u49 Z2707 49),Z6507,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3759,(R Z7048 u108 108),(R Z349 u72 72)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z4843 u72 72),Z7693,(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2134,Z5628,Z2134,Z2134⟩,⟨Z2966,(R Z6647 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z656 79),(R Z4002 u72 72),(R Z7183 u108 108),(R u79 Z656 79)⟩,⟨Z1392,(R Z5114 u90 90),Z7781,Z1392⟩,⟨Z2303,(R Z5960 u68 68),Z2303,Z2303⟩,⟨(R u63 Z3127 63),(R (R Z6743 u68 68) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4357,(R Z7304 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5304,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2500,(R Z6163 u118 118),Z2500,Z2500⟩,⟨Z3264,(R (R Z6836 u68 68) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R (R Z6969 u70 70) u118 118),(R u1 Z43 1)⟩,⟨(R u24 Z1078 24),(R Z4777 u72 72),Z7617,(R u24 Z1078 24)⟩,⟨Z2010,Z5491,Z2010,Z2010⟩,⟨(R Z2779 u38 38),(R Z6552 u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z449 65),Z3814,(R Z7104 u116 116),(R u65 Z449 65)⟩,⟨Z1277,(R Z4887 u72 72),(R Z7716 u118 118),Z1277⟩,⟨Z2150,Z5817,Z2150,Z2150⟩,⟨Z3005,(R Z6676 u108 108),Z3005,Z3005⟩⟩,⟨⟨Z697,Z4124,(R Z7222 u108 108),Z697⟩,⟨Z1447,Z5188,(R Z7812 u116 116),Z1447⟩,⟨Z2351,(R (R Z6011 u68 68) u108 108),Z2351,Z2351⟩,⟨Z3183,(R Z6763 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z906,(R Z4419 u90 90),Z7379,Z906⟩,⟨(R u102 Z1755 102),Z5325,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2529 113),Z6220,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),(R Z6855 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3661,(R Z6991 u70 70),(R Z139 u68 68)⟩,⟨Z1096,(R Z4796 u72 72),(R Z7641 u118 118),Z1096⟩,⟨Z2040,(R Z5514 u90 90),Z2040,Z2040⟩,⟨(R u127 Z2852 127),(R Z6584 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z500 76),Z3863,Z7131,(R u76 Z500 76)⟩,⟨Z1299,(R Z4903 u72 72),Z7737,Z1299⟩,⟨Z2181,Z5835,Z2181,Z2181⟩,⟨(R u127 Z3050 127),(R (R Z6702 u116 116) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4243,(R Z7245 u116 116),(R u15 Z728 15)⟩,⟨Z1492,(R Z5208 u90 90),(R Z7831 u116 116),Z1492⟩,⟨(R u102 Z2379 102),(R Z6075 u70 70),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3219,(R Z6784 u68 68),Z3219,Z3219⟩⟩,⟨⟨Z951,Z4634,Z7437,Z951⟩,⟨(R u36 Z1820 36),Z5394,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2546 49),Z6314,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3376,(R (R Z6874 u68 68) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3716,(R Z7021 u70 70),(R Z270 u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z4818 u72 72) u90 90),(R Z7668 u108 108),(R Z1179 u88 88)⟩,⟨Z2104,(R Z5570 u90 90),Z2104,Z2104⟩,⟨Z2912,(R Z6618 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z594 76),Z3885,Z7157,(R u76 Z594 76)⟩,⟨Z1355,Z5085,(R (R Z7761 u108 108) u118 118),Z1355⟩,⟨(R Z2237 u108 108),Z5858,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3092,(R (R Z6722 u68 68) u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z751 79),Z4298,(R Z7273 u108 108),(R u79 Z751 79)⟩,⟨(R u32 Z1513 32),(R Z5234 u90 90),(R (R Z7849 u116 116) u118 118),(R u32 Z1513 32)⟩,⟨Z2401,Z6132,Z2401,Z2401⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6820 u68 68),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u24 Z982 24),Z4692,(R (R Z7481 u108 108) u118 118),(R u24 Z982 24)⟩,⟨(R u36 Z1836 36),Z5415,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2633 113),Z6402,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,(R (R Z6896 u70 70) u108 108),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3493,(R Z6906 u70 70),(R u1 Z7 1)⟩,⟨(R u24 Z989 24),Z4708,Z7569,(R u24 Z989 24)⟩,⟨(R Z1893 u38 38),(R Z5423 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u36 Z2653 36),(R Z6430 u108 108),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u15 Z308 15),Z3733,(R (R (R Z7029 u70 70) u108 108) u118 118),(R u15 Z308 15)⟩,⟨(R u24 Z1185 24),(R (R Z4823 u72 72) u90 90),(R (R Z7679 u108 108) u116 116),(R u24 Z1185 24)⟩,⟨Z2110,(R Z5576 u90 90),Z2110,Z2110⟩,⟨(R u113 Z2940 113),Z6627,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z3986 u72 72),(R Z7163 u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R Z1366 u31 31),Z5090,(R (R Z7766 u116 116) u118 118),(R Z1366 u31 31)⟩,⟨(R u36 Z2244 36),Z5865,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3097,(R (R Z6730 u68 68) u70 70),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z757 79),Z4304,Z7282,(R u79 Z757 79)⟩,⟨Z1520,Z5256,Z1520,Z1520⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6144,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6825 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3561,(R Z6936 u70 70),(R u65 Z31 65)⟩,⟨Z1058,(R Z4763 u72 72),Z7596,Z1058⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5450,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u113 Z2744 113),Z6534,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z375,Z3764,(R Z7065 u116 116),Z375⟩,⟨(R u24 Z1205 24),(R Z4876 u72 72),Z7699,(R u24 Z1205 24)⟩,⟨Z2139,Z5650,Z2139,Z2139⟩,⟨Z2984,(R Z6655 u108 108),Z2984,Z2984⟩⟩,⟨⟨Z669,(R Z4028 u72 72),Z7192,Z669⟩,⟨(R u32 Z1399 32),Z5167,(R Z7790 u108 108),(R u32 Z1399 32)⟩,⟨Z2321,(R Z5991 u68 68),Z2321,Z2321⟩,⟨(R u127 Z3151 127),(R Z6748 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4376 u90 90),Z7346,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5310,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2505 u108 108),Z6196,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3269 63),(R Z6842 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R (R Z6977 u70 70) u108 108),(R u65 Z71 65)⟩,⟨Z1085,(R Z4782 u72 72),(R (R Z7625 u108 108) u118 118),Z1085⟩,⟨Z2024,Z5496,Z2024,Z2024⟩,⟨(R u63 Z2823 63),(R Z6560 u116 116),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z465,Z3829,(R Z7113 u108 108),Z465⟩,⟨(R Z1286 u90 90),(R Z4892 u72 72),(R (R Z7724 u108 108) u116 116),(R Z1286 u90 90)⟩,⟨Z2155,Z5822,Z2155,Z2155⟩,⟨(R Z3015 u90 90),(R (R Z6683 u108 108) u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z710,Z4168,Z7231,Z710⟩,⟨Z1465,(R Z5194 u90 90),Z7819,Z1465⟩,⟨Z2360,(R (R Z6020 u68 68) u116 116),Z2360,Z2360⟩,⟨Z3197,(R Z6769 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R Z915 u90 90),Z4456,(R Z7388 u108 108),(R Z915 u90 90)⟩,⟨(R u36 Z1770 36),(R Z5336 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2534 113),Z6232,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3322,(R Z6862 u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3680,(R Z7000 u70 70),(R u1 Z201 1)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z4801 u72 72),(R Z7649 u116 116),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R u102 Z2058 102),(R Z5527 u90 90),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u24 Z2872 24),(R Z6594 u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z530 15),Z3874,Z7136,(R u15 Z530 15)⟩,⟨Z1305,Z5069,(R Z7746 u118 118),Z1305⟩,⟨(R Z2186 u108 108),Z5843,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6708 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4256,(R Z7254 u116 116),(R u15 Z737 15)⟩,⟨Z1499,Z5217,(R Z7837 u116 116),Z1499⟩,⟨(R u102 Z2385 102),(R (R Z6090 u70 70) u116 116),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R Z3227 u118 118),(R Z6806 u68 68),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z965,Z4660,(R Z7451 u118 118),Z965⟩,⟨(R u36 Z1825 36),Z5401,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2551 49),Z6323,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3418,(R (R Z6879 u68 68) u118 118),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R Z6911 u70 70),(R u1 Z18 1)⟩,⟨(R (R Z1020 u68 68) u116 116),Z4720,(R Z7575 u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R u102 Z1899 102),(R Z5428 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u36 Z2666 36),(R Z6440 u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u15 Z318 15),Z3742,(R (R (R Z7034 u70 70) u116 116) u118 118),(R u15 Z318 15)⟩,⟨(R u24 Z1189 24),(R Z4832 u72 72),(R (R Z7685 u116 116) u118 118),(R u24 Z1189 24)⟩,⟨Z2119,(R Z5580 u90 90),Z2119,Z2119⟩,⟨(R u113 Z2952 113),(R Z6635 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z621 15),(R Z3992 u72 72),(R Z7168 u118 118),(R u15 Z621 15)⟩,⟨Z1375,Z5101,Z7772,Z1375⟩,⟨(R u36 Z2250 36),Z5870,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3119 u116 116),(R Z6736 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z762 15),Z4320,(R Z7286 u108 108),(R u15 Z762 15)⟩,⟨Z1546,Z5292,Z1546,Z1546⟩,⟨Z2454,(R Z6151 u108 108),Z2454,Z2454⟩,⟨(R u127 Z3256 127),(R Z6829 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R (R Z6944 u70 70) u118 118),(R u1 Z36 1)⟩,⟨Z1070,(R Z4767 u72 72),(R Z7602 u116 116),Z1070⟩,⟨Z1990,Z5481,Z1990,Z1990⟩,⟨Z2762,Z6540,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z423 1),Z3773,(R Z7077 u108 108),(R u1 Z423 1)⟩,⟨Z1247,(R Z4880 u72 72),Z7704,Z1247⟩,⟨Z2143,Z5689,Z2143,Z2143⟩,⟨Z2990,(R Z6662 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z688,(R Z4036 u72 72),(R Z7197 u108 108),Z688⟩,⟨Z1409,Z5175,(R Z7798 u108 108),Z1409⟩,⟨Z2342,(R Z5999 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z6753 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z885,(R Z4409 u90 90),Z7352,Z885⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5314,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2514 49),Z6207,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z6846 u68 68) u118 118),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R Z6982 u70 70),(R u1 Z100 1)⟩,⟨(R u24 Z1089 24),(R Z4786 u72 72),(R Z7631 u116 116),(R u24 Z1089 24)⟩,⟨Z2029,Z5500,Z2029,Z2029⟩,⟨(R u127 Z2837 127),Z6566,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z483 u12 12),Z3847,Z7120,(R Z483 u12 12)⟩,⟨Z1292,(R Z4896 u72 72),(R Z7728 u118 118),Z1292⟩,⟨Z2168,Z5827,Z2168,Z2168⟩,⟨(R u63 Z3023 63),(R Z6688 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4184,Z7237,(R Z719 u70 70)⟩,⟨(R Z1471 u31 31),Z5201,(R (R Z7824 u108 108) u116 116),(R Z1471 u31 31)⟩,⟨(R Z2369 u38 38),(R Z6028 u68 68),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3202,(R Z6775 u68 68),Z3202,Z3202⟩⟩,⟨⟨Z939,Z4488,(R (R Z7395 u116 116) u118 118),Z939⟩,⟨Z1811,Z5340,Z1811,Z1811⟩,⟨(R u113 Z2538 113),(R Z6276 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R (R Z6867 u68 68) u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3688,(R Z7008 u70 70),(R u65 Z233 65)⟩,⟨(R u24 Z1130 24),(R Z4808 u72 72),Z7653,(R u24 Z1130 24)⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z5531 u90 90),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z2880,Z6604,Z2880,Z2880⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3878,Z7144,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1309,Z5073,(R Z7754 u108 108),Z1309⟩,⟨Z2192,Z5848,Z2192,Z2192⟩,⟨Z3075,(R (R Z6714 u68 68) u70 70),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z744 79),Z4266,Z7258,(R u79 Z744 79)⟩,⟨(R u32 Z1503 32),Z5221,(R Z7842 u118 118),(R u32 Z1503 32)⟩,⟨(R u102 Z2389 102),(R Z6099 u70 70),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3233 63),(R Z6812 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z970,Z4672,(R Z7465 u116 116),Z970⟩,⟨(R u36 Z1829 36),Z5406,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2593 u116 116) u118 118),Z6335,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3454,(R (R Z6883 u68 68) u118 118),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R (R Z6915 u70 70) u118 118),(R u65 Z22 65)⟩,⟨Z1025,(R Z4752 u72 72),(R Z7583 u108 108),Z1025⟩,⟨(R u102 Z1907 102),Z5436,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2701 49),Z6495,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3749,Z7043,(R u79 Z343 79)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z4836 u72 72),Z7690,(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2130,(R Z5584 u90 90),Z2130,Z2130⟩,⟨(R u113 Z2958 113),(R Z6643 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z3996 u72 72) u90 90),Z7177,(R u79 Z646 79)⟩,⟨Z1388,(R Z5111 u90 90),Z7778,Z1388⟩,⟨(R u36 Z2259 36),(R (R Z5955 u68 68) u70 70),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6740 u68 68),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4353,(R Z7291 u116 116),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5299,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2478,(R Z6158 u116 116),Z2478,Z2478⟩,⟨(R u127 Z3260 127),(R Z6833 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R Z6962 u70 70),(R u1 Z40 1)⟩,⟨Z1075,(R Z4771 u72 72),Z7612,Z1075⟩,⟨Z2004,Z5488,Z2004,Z2004⟩,⟨(R Z2776 u38 38),Z6547,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3810,Z7100,(R u65 Z440 65)⟩,⟨Z1261,(R Z4884 u72 72),Z7712,Z1261⟩,⟨Z2147,Z5699,Z2147,Z2147⟩,⟨Z2997,Z6672,Z2997,Z2997⟩⟩,⟨⟨Z694,(R Z4044 u72 72),Z7218,Z694⟩,⟨(R u76 Z1430 76),Z5184,(R Z7808 u108 108),(R u76 Z1430 76)⟩,⟨Z2347,(R Z6004 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R (R Z6759 u68 68) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z889,(R Z4415 u90 90),(R Z7375 u118 118),Z889⟩,⟨Z1712,Z5321,Z1712,Z1712⟩,⟨(R u113 Z2526 113),(R Z6215 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R Z6852 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R (R Z6987 u70 70) u108 108),(R u65 Z128 65)⟩,⟨Z1093,(R Z4793 u72 72),Z7636,Z1093⟩,⟨(R u36 Z2037 36),Z5506,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2847 127),Z6572,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z492,Z3859,(R Z7125 u116 116),Z492⟩,⟨Z1296,(R Z4900 u72 72),Z7734,Z1296⟩,⟨Z2172,Z5832,Z2172,Z2172⟩,⟨(R u63 Z3037 63),(R Z6695 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z723 u70 70),Z4232,Z7241,(R Z723 u70 70)⟩,⟨Z1481,Z5205,(R Z7828 u118 118),Z1481⟩,⟨(R u102 Z2376 102),(R Z6066 u70 70),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3213,(R Z6781 u68 68),Z3213,Z3213⟩⟩,⟨⟨Z948,Z4508,(R Z7429 u108 108),Z948⟩,⟨(R Z1815 u100 100),Z5360,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2543 49),Z6310,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,(R (R Z6871 u68 68) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3704,(R Z7018 u70 70),(R Z244 u70 70)⟩,⟨Z1174,(R Z4812 u72 72),(R Z7662 u108 108),Z1174⟩,⟨Z2090,(R Z5564 u90 90),Z2090,Z2090⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6611 u108 108),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z3882,(R Z7153 u108 108),(R u79 Z555 79)⟩,⟨Z1314,Z5081,Z7758,Z1314⟩,⟨Z2214,Z5853,Z2214,Z2214⟩,⟨Z3087,(R (R Z6719 u68 68) u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z748 79),Z4288,Z7264,(R u79 Z748 79)⟩,⟨Z1510,(R Z5231 u90 90),(R (R (R Z7846 u108 108) u116 116) u118 118),Z1510⟩,⟨Z2393,Z6119,Z2393,Z2393⟩,⟨(R u63 Z3238 63),(R Z6817 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u24 Z977 24),Z4682,Z7478,(R u24 Z977 24)⟩,⟨(R u36 Z1833 36),Z5412,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2597 49),(R Z6342 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R Z6890 u70 70),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R (R Z6929 u70 70) u116 116),(R u65 Z26 65)⟩,⟨Z1051,(R Z4756 u72 72),Z7591,Z1051⟩,⟨(R u102 Z1955 102),Z5441,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2719 49),(R Z6514 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3760,Z7049,(R u24 Z365 24)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z4845 u72 72),(R Z7694 u116 116),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2135,Z5635,Z2135,Z2135⟩,⟨Z2968,(R Z6648 u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z657 79),(R Z4018 u72 72),(R Z7185 u116 116),(R u79 Z657 79)⟩,⟨Z1393,Z5134,Z7783,Z1393⟩,⟨Z2304,(R Z5962 u68 68),Z2304,Z2304⟩,⟨(R u63 Z3128 63),(R Z6744 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4359,(R Z7305 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5305,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R Z2501 u108 108),(R Z6164 u118 118),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3265 63),(R (R Z6837 u68 68) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R Z6971 u70 70),(R u1 Z44 1)⟩,⟨(R u24 Z1079 24),(R Z4778 u72 72),(R Z7620 u116 116),(R u24 Z1079 24)⟩,⟨Z2013,Z5492,Z2013,Z2013⟩,⟨Z2806,Z6555,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),Z3816,(R Z7105 u118 118),(R u65 Z450 65)⟩,⟨Z1280,(R Z4888 u72 72),Z7717,Z1280⟩,⟨Z2151,Z5818,Z2151,Z2151⟩,⟨Z3008,(R (R Z6678 u108 108) u116 116),Z3008,Z3008⟩⟩,⟨⟨Z703,Z4126,(R Z7224 u116 116),Z703⟩,⟨Z1452,Z5189,(R (R Z7815 u116 116) u118 118),Z1452⟩,⟨Z2352,(R Z6015 u68 68),Z2352,Z2352⟩,⟨Z3189,(R Z6764 u68 68),Z3189,Z3189⟩⟩,⟨⟨(R Z911 u90 90),(R Z4420 u90 90),(R Z7380 u116 116),(R Z911 u90 90)⟩,⟨(R u102 Z1756 102),Z5326,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2530 113),(R Z6222 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3316 u96 96),(R (R Z6858 u68 68) u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3665,(R Z6992 u70 70),(R u36 Z148 36)⟩,⟨Z1107,(R Z4797 u72 72),Z7642,Z1107⟩,⟨(R u36 Z2047 36),(R Z5518 u90 90),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2855,Z6587,Z2855,Z2855⟩⟩,⟨⟨Z503,Z3864,(R Z7132 u108 108),Z503⟩,⟨Z1301,Z5057,(R Z7738 u116 116),Z1301⟩,⟨Z2182,Z5838,Z2182,Z2182⟩,⟨(R u127 Z3051 127),(R (R Z6703 u116 116) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4245,(R Z7246 u118 118),(R u15 Z730 15)⟩,⟨Z1494,Z5210,(R Z7832 u118 118),Z1494⟩,⟨Z2380,(R (R Z6082 u70 70) u108 108),Z2380,Z2380⟩,⟨Z3222,(R Z6785 u68 68),Z3222,Z3222⟩⟩,⟨⟨Z952,Z4636,(R Z7442 u118 118),Z952⟩,⟨(R u36 Z1821 36),Z5397,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2547 49),Z6316,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R (R (R Z6875 u68 68) u108 108) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3719,(R (R Z7024 u70 70) u116 116),(R Z271 u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z4819 u72 72) u90 90),(R Z7670 u116 116),(R Z1180 u88 88)⟩,⟨Z2105,(R Z5571 u90 90),Z2105,Z2105⟩,⟨(R u49 Z2920 49),(R Z6619 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z603 76),Z3886,(R Z7158 u108 108),(R u76 Z603 76)⟩,⟨Z1356,Z5086,(R Z7762 u108 108),Z1356⟩,⟨(R Z2238 u108 108),Z5859,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,(R (R (R Z6726 u68 68) u70 70) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z752 79),Z4300,(R Z7275 u116 116),(R u79 Z752 79)⟩,⟨(R u32 Z1514 32),Z5240,(R Z7850 u116 116),(R u32 Z1514 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6135,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6821 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u24 Z983 24),Z4696,(R Z7483 u116 116),(R u24 Z983 24)⟩,⟨(R u36 Z1837 36),Z5416,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2634 113),Z6410,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R (R Z6898 u70 70) u116 116),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R Z6907 u70 70),(R u1 Z8 1)⟩,⟨Z998,Z4710,Z7571,Z998⟩,⟨(R Z1894 u38 38),(R Z5424 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u36 Z2661 36),(R Z6431 u108 108),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u15 Z309 15),Z3735,(R (R Z7030 u70 70) u108 108),(R u15 Z309 15)⟩,⟨(R u24 Z1186 24),(R (R Z4824 u72 72) u90 90),(R (R Z7680 u108 108) u118 118),(R u24 Z1186 24)⟩,⟨Z2112,(R Z5577 u90 90),Z2112,Z2112⟩,⟨(R u113 Z2943 113),Z6628,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z3988 u72 72),(R (R Z7164 u108 108) u116 116),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1369,Z5098,(R Z7767 u116 116),Z1369⟩,⟨Z2245,Z5867,Z2245,Z2245⟩,⟨Z3101,(R Z6731 u68 68),Z3101,Z3101⟩⟩,⟨⟨Z758,Z4310,(R Z7283 u108 108),Z758⟩,⟨Z1534,Z5288,Z1534,Z1534⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6147,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z6826 u68 68) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R Z6937 u70 70),(R u65 Z32 65)⟩,⟨Z1063,(R Z4764 u72 72),Z7598,Z1063⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z5451,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R u113 Z2745 113),Z6536,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z406,Z3765,(R Z7066 u118 118),Z406⟩,⟨Z1235,(R Z4877 u72 72),Z7701,Z1235⟩,⟨Z2140,Z5652,Z2140,Z2140⟩,⟨Z2986,(R Z6656 u108 108),Z2986,Z2986⟩⟩,⟨⟨Z671,(R Z4030 u72 72),Z7193,Z671⟩,⟨(R u32 Z1401 32),Z5168,(R Z7791 u116 116),(R u32 Z1401 32)⟩,⟨Z2327,(R Z5994 u68 68),Z2327,Z2327⟩,⟨(R u127 Z3152 127),(R Z6749 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4396 u90 90),Z7349,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5311,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),Z6198,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),(R (R Z6843 u68 68) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R (R Z6979 u70 70) u116 116),Z88⟩,⟨Z1086,(R Z4783 u72 72),(R Z7626 u108 108),Z1086⟩,⟨Z2025,Z5497,Z2025,Z2025⟩,⟨(R u63 Z2824 63),(R Z6562 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z478,Z3830,(R Z7115 u116 116),Z478⟩,⟨Z1287,(R Z4893 u72 72),(R (R Z7725 u108 108) u118 118),Z1287⟩,⟨Z2156,Z5823,Z2156,Z2156⟩,⟨(R Z3016 u90 90),(R (R Z6684 u108 108) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z713,Z4172,(R Z7233 u108 108),Z713⟩,⟨(R Z1468 u31 31),Z5195,(R Z7820 u116 116),(R Z1468 u31 31)⟩,⟨Z2361,(R (R Z6022 u68 68) u118 118),Z2361,Z2361⟩,⟨Z3199,(R Z6771 u68 68),Z3199,Z3199⟩⟩,⟨⟨Z917,Z4458,(R (R Z7389 u108 108) u116 116),Z917⟩,⟨Z1783,(R Z5337 u90 90),Z1783,Z1783⟩,⟨(R u113 Z2535 113),Z6256,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R (R Z6864 u68 68) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3683,(R (R Z7004 u70 70) u108 108),(R u1 Z212 1)⟩,⟨(R (R Z1127 u70 70) u118 118),(R Z4805 u72 72),(R Z7650 u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨(R u102 Z2059 102),(R Z5528 u90 90),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u24 Z2874 24),(R Z6596 u118 118),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u15 Z531 15),Z3875,Z7137,(R u15 Z531 15)⟩,⟨Z1306,Z5070,(R Z7749 u108 108),Z1306⟩,⟨(R Z2188 u108 108),Z5844,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6711 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4258 u90 90),(R Z7255 u118 118),(R (R u15 Z741 15) u31 31)⟩,⟨Z1500,Z5218,Z7839,Z1500⟩,⟨Z2386,(R (R Z6091 u70 70) u116 116),Z2386,Z2386⟩,⟨(R Z3228 u118 118),(R Z6808 u68 68),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z966,Z4661,(R Z7458 u116 116),Z966⟩,⟨(R u36 Z1826 36),Z5402,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2575 113),Z6324,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,(R Z6880 u68 68),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R (R Z6912 u70 70) u108 108),(R u65 Z19 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z4721,(R Z7576 u118 118),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u102 Z1900 102),(R Z5429 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u36 Z2667 36),(R Z6476 u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u15 Z320 15),Z3745,(R (R Z7035 u70 70) u116 116),(R u15 Z320 15)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z4833 u72 72),(R Z7686 u116 116),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2121,(R Z5581 u90 90),Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z6639,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z3993 u72 72) u90 90),(R (R Z7170 u116 116) u118 118),(R u15 Z622 15)⟩,⟨Z1376,(R Z5103 u90 90),(R Z7773 u116 116),Z1376⟩,⟨(R u36 Z2253 36),Z5871,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R Z3120 u108 108),(R Z6737 u68 68),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4322,(R Z7287 u116 116),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5294,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2465,(R Z6152 u108 108),Z2465,Z2465⟩,⟨(R u127 Z3257 127),(R Z6830 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,(R Z6959 u70 70),(R u1 Z37 1)⟩,⟨Z1071,(R Z4768 u72 72),Z7604,Z1071⟩,⟨Z1999,Z5484,Z1999,Z1999⟩,⟨Z2764,Z6543,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z426 1),Z3774,(R Z7080 u118 118),(R u1 Z426 1)⟩,⟨Z1248,(R Z4881 u72 72),Z7706,Z1248⟩,⟨Z2144,Z5690,Z2144,Z2144⟩,⟨Z2991,(R Z6664 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z689,(R Z4038 u72 72),(R Z7199 u116 116),Z689⟩,⟨(R u32 Z1412 32),Z5177,(R Z7800 u116 116),(R u32 Z1412 32)⟩,⟨Z2343,(R Z6000 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R Z6754 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z886,(R Z4411 u90 90),(R Z7359 u116 116),Z886⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5315,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),Z6208,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6847 u68 68),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R Z6983 u70 70),(R u1 Z102 1)⟩,⟨(R u24 Z1090 24),(R Z4787 u72 72),(R Z7632 u118 118),(R u24 Z1090 24)⟩,⟨Z2030,Z5503,Z2030,Z2030⟩,⟨(R u127 Z2840 127),Z6567,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z484,Z3848,Z7121,Z484⟩,⟨Z1293,(R Z4897 u72 72),(R (R Z7730 u116 116) u118 118),Z1293⟩,⟨Z2169,Z5828,Z2169,Z2169⟩,⟨(R u63 Z3024 63),(R Z6690 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z720,Z4188,Z7238,Z720⟩,⟨Z1478,Z5202,(R (R Z7825 u108 108) u118 118),Z1478⟩,⟨(R Z2370 u38 38),(R Z6042 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3203,(R (R Z6776 u68 68) u116 116),Z3203,Z3203⟩⟩,⟨⟨Z940,Z4492,(R Z7396 u116 116),Z940⟩,⟨(R Z1812 u100 100),Z5345,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2540 113),Z6280,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,(R Z6868 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3697,(R (R Z7013 u70 70) u116 116),(R u65 Z237 65)⟩,⟨(R Z1155 u31 31),(R Z4809 u72 72),(R Z7655 u108 108),(R Z1155 u31 31)⟩,⟨Z2083,(R Z5561 u90 90),Z2083,Z2083⟩,⟨(R (R Z2906 u116 116) u118 118),Z6607,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3879,Z7146,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1310,(R Z5074 u90 90),Z7755,Z1310⟩,⟨Z2193,Z5849,Z2193,Z2193⟩,⟨Z3079,(R (R Z6715 u68 68) u70 70),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z745 79),Z4268,(R Z7260 u108 108),(R u79 Z745 79)⟩,⟨(R u32 Z1504 32),(R Z5222 u90 90),(R (R Z7843 u108 108) u116 116),(R u32 Z1504 32)⟩,⟨Z2390,Z6103,Z2390,Z2390⟩,⟨(R u63 Z3234 63),(R (R Z6813 u68 68) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u24 Z971 24),Z4676,(R Z7469 u108 108),(R u24 Z971 24)⟩,⟨(R u36 Z1830 36),Z5408,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2594,Z6336,Z2594,Z2594⟩,⟨Z3456,(R Z6884 u70 70),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R Z6921 u70 70),(R u65 Z23 65)⟩,⟨Z1044,(R Z4753 u72 72),Z7584,Z1044⟩,⟨Z1923,Z5437,Z1923,Z1923⟩,⟨(R u49 Z2705 49),Z6503,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3756,Z7044,(R u79 Z344 79)⟩,⟨(R u24 Z1194 24),(R Z4837 u72 72),Z7691,(R u24 Z1194 24)⟩,⟨Z2131,(R Z5585 u90 90),Z2131,Z2131⟩,⟨Z2961,(R Z6644 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z647 79),(R Z3998 u72 72),Z7178,(R u79 Z647 79)⟩,⟨Z1389,(R Z5112 u90 90),(R Z7779 u116 116),Z1389⟩,⟨Z2295,(R (R Z5956 u68 68) u70 70),Z2295,Z2295⟩,⟨Z3124,(R Z6741 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z788 79),Z4355,(R Z7292 u118 118),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5300,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2479,(R Z6159 u116 116),Z2479,Z2479⟩,⟨(R u127 Z3261 127),(R (R Z6834 u68 68) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R (R Z6966 u70 70) u108 108),(R u1 Z41 1)⟩,⟨Z1076,(R Z4772 u72 72),(R Z7613 u108 108),Z1076⟩,⟨Z2006,Z5489,Z2006,Z2006⟩,⟨(R Z2777 u38 38),Z6548,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3811,Z7101,(R u65 Z441 65)⟩,⟨Z1273,(R Z4885 u72 72),(R Z7713 u108 108),Z1273⟩,⟨Z2148,Z5704,Z2148,Z2148⟩,⟨Z3002,(R Z6674 u108 108),Z3002,Z3002⟩⟩,⟨⟨Z695,(R Z4046 u72 72),Z7220,Z695⟩,⟨(R u76 Z1440 76),Z5185,(R (R Z7809 u108 108) u116 116),(R u76 Z1440 76)⟩,⟨Z2348,(R Z6008 u68 68),Z2348,Z2348⟩,⟨Z3175,(R (R Z6761 u68 68) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z902,(R Z4416 u90 90),Z7377,Z902⟩,⟨(R u36 Z1726 36),Z5323,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2527 113),(R Z6216 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R (R Z6989 u70 70) u116 116),(R u65 Z129 65)⟩,⟨Z1094,(R Z4794 u72 72),(R Z7638 u108 108),Z1094⟩,⟨Z2038,Z5507,Z2038,Z2038⟩,⟨(R u127 Z2849 127),Z6576,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z496 76),Z3860,(R Z7126 u118 118),(R u76 Z496 76)⟩,⟨Z1297,(R Z4901 u72 72),Z7735,Z1297⟩,⟨Z2179,Z5833,Z2179,Z2179⟩,⟨(R u127 Z3045 127),(R Z6696 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4241,(R Z7243 u108 108),(R u15 Z726 15)⟩,⟨Z1482,Z5206,Z7829,Z1482⟩,⟨Z2377,(R Z6070 u70 70),Z2377,Z2377⟩,⟨Z3215,(R Z6782 u68 68),Z3215,Z3215⟩⟩,⟨⟨Z949,Z4624,(R Z7432 u118 118),Z949⟩,⟨Z1817,Z5362,Z1817,Z1817⟩,⟨(R u49 Z2544 49),Z6311,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3373,(R (R Z6872 u68 68) u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z258,Z3706,(R (R Z7019 u70 70) u116 116),Z258⟩,⟨(R Z1176 u88 88),(R (R Z4813 u72 72) u90 90),Z7666,(R Z1176 u88 88)⟩,⟨Z2095,(R Z5565 u90 90),Z2095,Z2095⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6612 u108 108),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z556 79),Z3883,(R Z7155 u116 116),(R u79 Z556 79)⟩,⟨Z1341,Z5083,(R Z7759 u108 108),Z1341⟩,⟨Z2229,Z5855,Z2229,Z2229⟩,⟨Z3088,(R (R Z6720 u68 68) u70 70),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z749 79),Z4290,(R Z7269 u116 116),(R u79 Z749 79)⟩,⟨(R u32 Z1511 32),(R Z5232 u90 90),(R (R Z7847 u108 108) u116 116),(R u32 Z1511 32)⟩,⟨(R u102 Z2394 102),Z6130,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3239 63),(R Z6818 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z980,Z4684,(R Z7479 u108 108),Z980⟩,⟨(R u36 Z1834 36),Z5413,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2598 49),(R Z6344 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R Z6892 u70 70),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R (R Z6930 u70 70) u118 118),(R u65 Z27 65)⟩,⟨Z1052,(R Z4760 u72 72),(R Z7592 u108 108),Z1052⟩,⟨(R u102 Z1961 102),Z5442,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2738 113),(R Z6515 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z366,Z3761,(R Z7050 u116 116),Z366⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z4846 u72 72),(R Z7695 u118 118),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2136,Z5639,Z2136,Z2136⟩,⟨Z2977,Z6651,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z658 79),(R Z4022 u72 72),(R Z7186 u118 118),(R u79 Z658 79)⟩,⟨Z1394,Z5135,(R Z7787 u108 108),Z1394⟩,⟨Z2315,(R Z5964 u68 68),Z2315,Z2315⟩,⟨(R u63 Z3136 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4360,Z7321,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u32 (R u24 Z1620 24) 32),Z5307,(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨(R Z2502 u108 108),Z6176,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3266 63),(R Z6838 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R Z6972 u70 70),(R u1 Z45 1)⟩,⟨(R u24 Z1080 24),(R Z4779 u72 72),Z7622,(R u24 Z1080 24)⟩,⟨Z2015,Z5493,Z2015,Z2015⟩,⟨(R u63 Z2814 63),Z6556,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3817,Z7108,(R u65 Z452 65)⟩,⟨(R Z1282 u90 90),(R Z4889 u72 72),(R Z7720 u116 116),(R Z1282 u90 90)⟩,⟨Z2152,Z5819,Z2152,Z2152⟩,⟨Z3012,(R (R Z6679 u108 108) u116 116),Z3012,Z3012⟩⟩,⟨⟨Z704,Z4128,(R Z7225 u118 118),Z704⟩,⟨Z1453,Z5191,(R Z7816 u116 116),Z1453⟩,⟨Z2354,(R Z6016 u68 68),Z2354,Z2354⟩,⟨Z3194,(R Z6766 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R Z912 u90 90),Z4444,(R Z7381 u118 118),(R Z912 u90 90)⟩,⟨Z1758,(R Z5327 u90 90),Z1758,Z1758⟩,⟨(R u113 Z2531 113),(R Z6223 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R Z6859 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3666,(R (R Z6996 u70 70) u108 108),(R Z162 u12 12)⟩,⟨(R (R Z1123 u70 70) u88 88),(R Z4798 u72 72),Z7643,(R (R Z1123 u70 70) u88 88)⟩,⟨(R u36 Z2048 36),(R Z5519 u90 90),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2859,Z6588,Z2859,Z2859⟩⟩,⟨⟨(R Z510 u90 90),Z3866,Z7133,(R Z510 u90 90)⟩,⟨Z1302,Z5058,(R Z7739 u118 118),Z1302⟩,⟨(R Z2183 u108 108),Z5839,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z6704 u116 116) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4246,Z7248,(R u15 Z731 15)⟩,⟨Z1495,Z5214,(R Z7833 u108 108),Z1495⟩,⟨Z2381,(R (R Z6083 u70 70) u108 108),Z2381,Z2381⟩,⟨(R Z3224 u118 118),(R Z6786 u68 68),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z960,Z4638,Z7443,Z960⟩,⟨(R u36 Z1822 36),Z5398,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2548 49),Z6319,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,(R (R (R Z6876 u68 68) u108 108) u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3721,(R Z7026 u70 70),(R Z272 u38 38)⟩,⟨Z1181,(R (R Z4820 u72 72) u90 90),(R Z7671 u118 118),Z1181⟩,⟨Z2107,(R Z5573 u90 90),Z2107,Z2107⟩,⟨(R u49 Z2921 49),(R Z6620 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z3958,Z7159,(R u76 (R Z612 u68 68) 76)⟩,⟨(R Z1362 u31 31),Z5087,(R Z7763 u116 116),(R Z1362 u31 31)⟩,⟨(R Z2240 u108 108),Z5862,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3094,(R (R Z6727 u68 68) u70 70),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z753 79),Z4301,(R Z7276 u118 118),(R u79 Z753 79)⟩,⟨(R u32 Z1515 32),Z5244,(R (R Z7852 u116 116) u118 118),(R u32 Z1515 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6139,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6822 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z986,Z4698,(R (R Z7486 u116 116) u118 118),Z986⟩,⟨(R u36 Z1838 36),Z5417,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2635 113),Z6412,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,(R (R Z6899 u70 70) u118 118),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36403 ok36403)
