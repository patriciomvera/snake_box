import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s38020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 9002947947960004640806) (lf 57349)) (node (lf 1026915284114751620) (lf 102265050841116) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 765686709819359240) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943787) (lf 945870277333106768) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342585993) (lf 3482023) (lf 7748515317645549535288) (lf 11342585993)) (node (lf 8633913991695749628042) (lf 9298140890235679752232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 1098983322371915796) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329300533) (lf 6789203534629336137736) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161436819) (lf 1335348) (lf 909835983628353606) (lf 14161436819)) (node (lf 29140480991253) (lf 136351119769646) (lf 29140480991253) (lf 29140480991253)) (node (lf 2040023) (lf 1098983323579875366) (lf 2040023) (lf 2040023)) (node (lf 68727329366109) (lf 6936777493816350752788) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164998020239958036) (lf 6420241635954756255760) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 33539064438813) (lf 123159664394326) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450596896) (lf 1099000916973879352) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3350935) (lf 7674647265562168016932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3440975) (lf 9002857878166480322602) (lf 1204359)) (node (lf 8486322021408760414342) (lf 8855446047466539712540) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832722117) (lf 1004411577682149384) (lf 14832722117) (lf 14832722117)) (node (lf 7584210991) (lf 1098993770618060882) (lf 7584210991) (lf 7584210991))) (node (node (lf 1417355) (lf 3375485) (lf 945857084065988664) (lf 1417355)) (node (lf 103365704237220) (lf 1135001672419278892) (lf 103365704237220) (lf 103365704237220)) (node (lf 8929206032956583854226) (lf 1004410480049553444) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863588) (lf 9002839845076273135624) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 954848892909928580) (lf 1080966176089964602) (lf 945870278205522000) (lf 954848892909928580)) (node (lf 93091568025198314593222676) (lf 14630469684) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9224371956933029675162) (lf 990896932791222314) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975676) (lf 7453331363877431509012) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 188431) (lf 8855274904083629555728) (lf 188431) (lf 188431)) (node (lf 138551150198940) (lf 8855392031758801862734) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876131) (lf 1099000917242314812) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 8117414159328276348964) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122437) (lf 3490135) (lf 7305739413381651562546) (lf 1122437)) (node (lf 2751766537) (lf 8264925063722461151272) (lf 2751766537) (lf 2751766537)) (node (lf 131405532717255) (lf 1099000913752653832) (lf 131405532717255) (lf 131405532717255)) (node (lf 925805) (lf 6936642379230459625480) (lf 925805) (lf 925805))) (node (node (lf 9731956871) (lf 10939924496) (lf 7674755365147364638780) (lf 9731956871)) (node (lf 7583686701) (lf 8265096202707324796972) (lf 7583686701) (lf 7583686701)) (node (lf 16443416787) (lf 122606553235492) (lf 16443416787) (lf 16443416787)) (node (lf 16577880247) (lf 8117459179931387346952) (lf 16577880247) (lf 16577880247))) (node (node (lf 1515671) (lf 16912769148) (lf 1515671) (lf 1515671)) (node (lf 1515577) (lf 1135039055815114804) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 1004411580500721714) (lf 15101305051) (lf 15101305051)) (node (lf 2056439) (lf 891794097328144404) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627507527822) (lf 8265096187314162008080) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 9150593983432754987092) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 107764958199876) (lf 7852630117) (lf 7852630117)) (node (lf 3309867) (lf 9002920925262728740900) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 9002902918560800620594) (lf 11208302727)) (node (lf 25841543503883) (lf 9297996775047603634216) (lf 25841543503883) (lf 25841543503883)) (node (lf 6510223377) (lf 882786897200971796) (lf 6510223377) (lf 6510223377)) (node (lf 16846332147) (lf 7674584199774221926408) (lf 16846332147) (lf 16846332147))) (node (node (lf 14026940553) (lf 981874339434151964) (lf 9002902928456405270596) (lf 14026940553)) (node (lf 102816619585683) (lf 837765192095268910) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002017000365523092) (lf 1004410480183771174) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615707) (lf 6936714443421567451156) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 1008926174237950042) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 131953878499386) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 1004410481391730744) (lf 16980353181) (lf 16980353181)) (node (lf 8658034785) (lf 6936723459416915230756) (lf 8658034785) (lf 8658034785))) (node (node (lf 1400995) (lf 8043537106642709839900) (lf 1400995) (lf 1400995)) (node (lf 1035945575865442498) (lf 9298276029010826690656) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 108864469827654) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 7305739406784581795878) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548869) (lf 3293509) (lf 7231925411090868355114) (lf 548869)) (node (lf 88859811084653856798556166) (lf 119857237147676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328513094792527882) (lf 1004400582565707784) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1126030764498567338) (lf 1004423677142073424) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1171595) (lf 3228021) (lf 7674737348549831868472) (lf 1171595)) (node (lf 7315234859) (lf 9298239969427482083368) (lf 7315234859) (lf 7315234859)) (node (lf 102158438020456222074355730) (lf 1004393987374891044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582258228) (lf 7674647250169005228040) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 29139004465157) (lf 12215148598) (lf 9002947965552190685254) (lf 29139004465157)) (node (lf 33538930286613) (lf 9298140893534214635566) (lf 33538930286613) (lf 33538930286613)) (node (lf 2040033) (lf 1004403883382341674) (lf 2040033) (lf 2040033)) (node (lf 114852675792889672658419804) (lf 9002812830075578630164) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10805813397) (lf 8043555114444149587984) (lf 10805813397) (lf 10805813397)) (node (lf 68723570810925) (lf 123159932829786) (lf 68723570810925) (lf 68723570810925)) (node (lf 9445746397716005126304) (lf 1004411581171810364) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195157) (lf 6936804524210208047140) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3260753) (lf 882798992701292586) (lf 1335435)) (node (lf 31338833174565) (lf 9298275991627431346204) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712325) (lf 936853734980976648) (lf 1712325) (lf 1712325)) (node (lf 16175194319) (lf 120953527591004) (lf 16175194319) (lf 16175194319))) (node (node (lf 1286289) (lf 3539325) (lf 1098979471933669432) (lf 1286289)) (node (lf 91277957943849737030778894) (lf 8855274919476792344620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045651) (lf 909817291058266148) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982748884) (lf 7674692286165279014920) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1237127) (lf 14228414548) (lf 1098992666073202768) (lf 1237127)) (node (lf 93696104730989123407855638) (lf 16912449588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 93465736896554) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609204125884) (lf 846758101054357524) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319055) (lf 119856431841296) (lf 1319055) (lf 1319055)) (node (lf 516151) (lf 8265123242996786741326) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 909834889686761540) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 7674728330355460833316) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1220741) (lf 3490139) (lf 9002839868166017318962) (lf 1220741)) (node (lf 101716168335525) (lf 927833887449972776) (lf 101716168335525) (lf 101716168335525)) (node (lf 8191291231262545068174) (lf 860278798225293332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663541456) (lf 7748299118475156291592) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892706443) (lf 963859940119330832) (lf 8117504244514963456060) (lf 13892706443)) (node (lf 3020234769) (lf 8265105209906579554348) (lf 3020234769) (lf 3020234769)) (node (lf 134704470319301) (lf 860280998456541222) (lf 134704470319301) (lf 134704470319301)) (node (lf 9150697582724241866934) (lf 7748569334452799012872) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416360585) (lf 981897979403911246) (lf 12416360585) (lf 12416360585)) (node (lf 66524279119913) (lf 117659958689846) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733455517) (lf 945860937054306354) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023663) (lf 7748569341049868779540) (lf 2023663) (lf 2023663))) (node (node (lf 1319069) (lf 8265123208911926280208) (lf 1319069) (lf 1319069)) (node (lf 15369674949) (lf 8265123247394833252438) (lf 15369674949) (lf 15369674949)) (node (lf 7852564517) (lf 1098986069003329604) (lf 7852564517) (lf 7852564517)) (node (lf 3506479) (lf 9002947946860493013028) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 990889781804892210) (lf 11208417415)) (node (lf 102816082665643) (lf 119858042454056) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101206735) (lf 909808494965243924) (lf 15101206735) (lf 15101206735)) (node (lf 16577880243) (lf 6272640657369000624136) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 11275624488) (lf 9002920942854914785348) (lf 1543675923)) (node (lf 837769598262853778) (lf 100067235512366) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12618104422856248573974) (lf 909818390569893926) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 7748371182666264117268) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 1135039058432458864) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 119860592590926) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 909828286174543928) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 9002758795676143108132) (lf 17249050849) (lf 17249050849))) (node (node (lf 88253503491431971867082756) (lf 774704901304713244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489704943750) (lf 107764958093380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720617126) (lf 1099000917913403462) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211577) (lf 7231970444888118886438) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 7453313361573549899818) (lf 286739)) (node (lf 127005338443943) (lf 138548935098396) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772278987) (lf 860290892048072712) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314408036) (lf 1098992671106433104) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3252619) (lf 7674755362948341383224) (lf 11476787339)) (node (lf 4094009381) (lf 9297942734051098345516) (lf 4094009381) (lf 4094009381)) (node (lf 120410819158163) (lf 860288694903832612) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028083) (lf 6936804508817045258248) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981046450943836164) (lf 981884785264377910) (lf 990900776921169990) (lf 10182981046450943836164)) (node (lf 64325255864341) (lf 954863182198259764) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398212635) (lf 882798991828877354) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245789) (lf 7453313349478921994260) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730837) (lf 95667175669776) (lf 121508719730837) (lf 121508719730837)) (node (lf 95509714816837451367415836) (lf 131956428636256) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 876647) (lf 945860937725395004) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 8117396144929766834212) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 9002920928561263624234) (lf 7158066364012550996100)) (node (lf 335911) (lf 7822194198753371848744) (lf 335911) (lf 335911)) (node (lf 1695823) (lf 1004418174752014344) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 134153237332076) (lf 16040911055) (lf 16040911055))) (node (node (lf 1417349) (lf 3506559) (lf 7748515319844572790844) (lf 1417349)) (node (lf 131403384938639) (lf 119858310889516) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158293) (lf 1004417077119418404) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 9002857859474782650376) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 14631067738) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 1008922871206674484) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 860288695843356722) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 7674728321559367811092) (lf 1007735) (lf 1007735))) (node (node (lf 1269903) (lf 138548129792016) (lf 1269903) (lf 1269903)) (node (lf 1564847) (lf 9150666037728258162766) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 936856481008582724) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 9002893903664964468772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3277149) (lf 846774593728774194) (lf 13221666949)) (node (lf 828755251310133384) (lf 1008898681950601256) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712209) (lf 860285395295158292) (lf 1712209) (lf 1712209)) (node (lf 140753663541456) (lf 6125057697579801018376) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7600842263877932630150) (lf 1134996725959720976) (lf 9002956967253887303740) (lf 7600842263877932630150)) (node (lf 1369155862459154472) (lf 8855419034664868462636) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 16443482325) (lf 1004400584578973734) (lf 16443482325) (lf 16443482325)) (node (lf 16712130805) (lf 8117513223126915891208) (lf 16712130805) (lf 16712130805))) (node (node (lf 1319049) (lf 1135020366734786638) (lf 1319049) (lf 1319049)) (node (lf 136901614297257) (lf 138550679928886) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101305045) (lf 105015306715186) (lf 15101305045) (lf 15101305045)) (node (lf 1958079) (lf 8117513229723985657876) (lf 1958079) (lf 1958079))) (node (node (lf 1843361) (lf 9298167898639304491024) (lf 1843361) (lf 1843361)) (node (lf 1630279) (lf 9298239994716249522262) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1004413780866187334) (lf 15369543845) (lf 15369543845)) (node (lf 3162419) (lf 990882085223497764) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3260777) (lf 7305757431078695960632) (lf 1122313)) (node (lf 129205167038635) (lf 138549740404776) (lf 129205167038635) (lf 129205167038635)) (node (lf 16175079633) (lf 945860935041040404) (lf 16175079633) (lf 16175079633)) (node (lf 9224480056519836713138) (lf 747672312182259720) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 13087637548) (lf 9002947964452679057476) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 8264979110216524578862) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577650887) (lf 1004417077253636134) (lf 16577650887) (lf 16577650887)) (node (lf 16846315707) (lf 6789149498030877360148) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 8264843985735028801552) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 138552290541646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 1004417078461595704) (lf 1827035) (lf 1827035)) (node (lf 1157563659344281824) (lf 7305676355290286866468) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 88255274414894044026257412) (lf 8855211860285916020764) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 663623) (lf 666607518017028104) (lf 663623) (lf 663623)) (node (lf 925737) (lf 1004418179181199434) (lf 925737) (lf 925737)) (node (lf 3440955) (lf 9002857875967457067046) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 7231970447087142141994) (lf 1204357)) (node (lf 100617059360903) (lf 9298113862040845713436) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 882780300131205128) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590572) (lf 1004423677276291154) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537279627) (lf 3449251) (lf 8117504242315940200504) (lf 10537279627)) (node (lf 103915460059301) (lf 954857684640104492) (lf 103915460059301) (lf 103915460059301)) (node (lf 133605361344659) (lf 846766896274964516) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028053) (lf 7674674271766769500168) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408787) (lf 927843788759089210) (lf 9002947967751213940810) (lf 14295408787)) (node (lf 64324987297813) (lf 1135009369000722484) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410684874907) (lf 909832139498405930) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719037) (lf 828743702544842772) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 270359) (lf 1008885487811067920) (lf 270359) (lf 270359)) (node (lf 139100906021021) (lf 138554572243056) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892581) (lf 105015977803836) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 7305757420083579682852) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 945849387484594218) (lf 4630585349)) (node (lf 2751766537) (lf 9150359772062875484200) (lf 2751766537) (lf 2751766537)) (node (lf 114912858300615) (lf 74774039224328) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 6124985639985762959368) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 117658683621443) (lf 7674737350748855124028) (lf 3154255887)) (node (lf 1071961176664227982) (lf 138550008840236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 990896932388569124) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 8117450172732132589576) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416376981) (lf 16107462768) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925158) (lf 1080983764853276724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 882810542271004722) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 9002893894868871446548) (lf 2105591) (lf 2105591))) (node (node (lf 1564823) (lf 8265069165716397735952) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 9298122900026426048596) (lf 614467) (lf 614467)) (node (lf 893029) (lf 1004418178778546244) (lf 893029) (lf 893029)) (node (lf 3326247) (lf 9002902910864219226148) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 8117450195821876772914) (lf 4764803079)) (node (lf 101166412513416) (lf 7896026211044618059816) (lf 101166412513416) (lf 101166412513416)) (node (lf 62128917192783) (lf 1004403881905946644) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679219) (lf 6936714436824497684488) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389081661512728584) (lf 13087506460) (lf 7674737355146901635140) (lf 10035389081661512728584)) (node (lf 32439284441139) (lf 9150666019036560490540) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443416725) (lf 846767995786592294) (lf 16443416725) (lf 16443416725)) (node (lf 17249018041) (lf 9003001974662858768392) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269787) (lf 1135023662652096547) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 116560715481146) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 860290895269298232) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 9003001981259928535060) (lf 8658067577) (lf 8658067577))) (node (node (lf 352291) (lf 756690502795198492) (lf 352291) (lf 352291)) (node (lf 98531217821735768159698950) (lf 9150666044325327929434) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 843815) (lf 945864779774967878) (lf 843815) (lf 843815)) (node (lf 3326259) (lf 6789203551122010554406) (lf 3326259) (lf 3326259)))) (node (node (node (lf 92918464454791) (lf 3260781) (lf 9002857885863061717048) (lf 92918464454791)) (node (lf 6862972516324592599178) (lf 9298113868637915480104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1080987069898670224) (lf 1004423673115541524) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 68727329415221) (lf 7231889363602151653384) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013723795) (lf 1135001675037114412) (lf 990899677409542212) (lf 12013723795)) (node (lf 64325255864371) (lf 117659421818926) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711868629) (lf 1004423674323501094) (lf 16711868629) (lf 16711868629)) (node (lf 9298289549712696230074) (lf 6936741465019331723284) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478020867438799962132) (lf 92368640737296) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1548349) (lf 131955623329876) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695248) (lf 105015709368376) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3285391) (lf 6789203550022498926628) (lf 3285391) (lf 3285391))) (node (node (lf 125905692565637) (lf 10469408796) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436383241) (lf 1004392885984198664) (lf 5436383241) (lf 5436383241)) (node (lf 7315742795) (lf 1098989372571549770) (lf 7315742795) (lf 7315742795)) (node (lf 3277117) (lf 882796793678037030) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 990883184735125542) (lf 90117)) (node (lf 1368103) (lf 113260167282716) (lf 1368103) (lf 1368103)) (node (lf 50033081278475) (lf 1004396184519131144) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250187) (lf 1004418179583852624) (lf 16846250187) (lf 16846250187))) (node (node (lf 756683911430455428) (lf 3424627) (lf 8117450199120411656248) (lf 756683911430455428)) (node (lf 1417261) (lf 8855446054063609479208) (lf 1417261) (lf 1417261)) (node (lf 102157552558725185994768402) (lf 1098959680724262932) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329169461) (lf 6936777487219280986120) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 1597492) (lf 7748569368537659473990) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 138550143057966) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711950549) (lf 1099000915765919782) (lf 16711950549) (lf 16711950549)) (node (lf 68727329366077) (lf 7231925398996240449556) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361557) (lf 774698304234946576) (lf 10537361557) (lf 10537361557)) (node (lf 68723570860077) (lf 131955757547606) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305041) (lf 882810542942093372) (lf 15101305041) (lf 15101305041)) (node (lf 3408145) (lf 8117369123332002562084) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335431) (lf 3457359) (lf 7305793452179133595690) (lf 1335431)) (node (lf 8486322024707295297670) (lf 9150593952646429409308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663173) (lf 909832137216704520) (lf 1663173) (lf 1663173)) (node (lf 7449731119) (lf 1098993765584724050) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537279621) (lf 3391869) (lf 9002956965054864048184) (lf 10537279621)) (node (lf 1433647) (lf 100067101294636) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 891817740586237988) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 7231970428395444469768) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1237015) (lf 1135009371618508858) (lf 9002956978249003581520) (lf 1237015)) (node (lf 1499191) (lf 15033172020) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 990885382885965866) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 7674692292762348781588) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614215221262) (lf 113259361976336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1135011022429847708) (lf 9298113889528636407886) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925351) (lf 891820491177246788) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 846766897147379748) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3539287) (lf 7674674294856513683506) (lf 10000343173)) (node (lf 466985) (lf 819747494782468136) (lf 466985) (lf 466985)) (node (lf 113813078204559) (lf 860277698713649172) (lf 113813078204559) (lf 113813078204559)) (node (lf 8657969261) (lf 7231790284410349322248) (lf 8657969261) (lf 8657969261))) (node (node (lf 11745239183) (lf 13087408144) (lf 8117477222917199183932) (lf 11745239183)) (node (lf 3154452497) (lf 8855392013067104190508) (lf 3154452497) (lf 3154452497)) (node (lf 14295916693) (lf 1098983323445657636) (lf 14295916693) (lf 14295916693)) (node (lf 16577781975) (lf 891787500258377736) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805747849) (lf 16913031292) (lf 10805747849) (lf 10805747849)) (node (lf 31339772813353) (lf 102266795671606) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218715) (lf 909832140035276850) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056431) (lf 9002902902068126203924) (lf 2056431) (lf 2056431))) (node (node (lf 2214830097) (lf 8855391997673941401616) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 9298167936022699835476) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 107759388057668) (lf 7315693637) (lf 7315693637)) (node (lf 3326251) (lf 7748569349845961801764) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 9002920932959310135346) (lf 13355786375)) (node (lf 90068884532267570048622626) (lf 113260972589096) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7583965201) (lf 1004410478975811604) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 8117306057544056471560) (lf 16443662547) (lf 16443662547))) (node (node (lf 14027071633) (lf 1134996726765027356) (lf 7674755369545411149892) (lf 14027071633)) (node (lf 133603213631667) (lf 11677368366) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 891817740720455718) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 7231862348601457147924) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 1080983768276009050) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648939) (lf 136351925076026) (lf 103916399648939) (lf 103916399648939)) (node (lf 9298167940976811344028) (lf 891813887665029176) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8657969249) (lf 7674593222366639472676) (lf 8657969249) (lf 8657969249))) (node (node (lf 1466531) (lf 8264898035527627112476) (lf 1466531) (lf 1466531)) (node (lf 963883583311200390) (lf 105013293342740) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 108858899685446) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 7674674288259443916838) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 90119) (lf 3342661) (lf 9002812842170206535722) (lf 90119)) (node (lf 88859811120682653817520134) (lf 123155772080156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328519691862294538) (lf 860288693024784392) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930667) (lf 114362027966544) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1269899) (lf 3277173) (lf 8117459206319666413624) (lf 1269899)) (node (lf 33538124898341) (lf 783720896652492844) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410953392339) (lf 860280998322323492) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434528969722038816768052) (lf 8117369107938839773192) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46731190509573) (lf 13087719478) (lf 8117513257211776352326) (lf 46731190509573)) (node (lf 64325524332597) (lf 8855446057362144362542) (lf 64325524332597) (lf 64325524332597)) (node (lf 136354475983060) (lf 860290894329774122) (lf 136354475983060) (lf 136354475983060)) (node (lf 114852675792889672658288700) (lf 6936804515414115024916) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12684894365) (lf 8264916043329066860560) (lf 12684894365) (lf 12684894365)) (node (lf 68723570810909) (lf 131956025983066) (lf 68723570810909) (lf 68723570810909)) (node (lf 843877) (lf 909832140706365500) (lf 843877) (lf 843877)) (node (lf 3227925) (lf 7231952429390097743908) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3162451) (lf 7674737340853250474026) (lf 1597579)) (node (lf 22542605918217) (lf 774711498374479912) (lf 22542605918217) (lf 22542605918217)) (node (lf 1810641) (lf 936823495659749384) (lf 1810641) (lf 1810641)) (node (lf 16175194287) (lf 122610311331932) (lf 16175194287) (lf 16175194287))) (node (node (lf 1417361) (lf 3359103) (lf 7305793462074738245692) (lf 1417361)) (node (lf 96218744414351) (lf 113261241024556) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 1004413778584485924) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 7748479262460251439112) (lf 2023543) (lf 2023543))) (node (node (lf 1499287) (lf 14228676692) (lf 9003002015344788996178) (lf 1499287)) (node (lf 93696104730989123407757334) (lf 1008919572671742004) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 122606955888682) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 9002857866071852417044) (lf 1056891) (lf 1056891))) (node (node (lf 1564833) (lf 123154966773776) (lf 1564833) (lf 1564833)) (node (lf 516143) (lf 9298140911126400680014) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 909834883244310596) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 7748515306650433257508) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1351813) (lf 3539291) (lf 7231970451485188653106) (lf 1351813)) (node (lf 92919941079177) (lf 954855485616848936) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297806) (lf 1004393986301149204) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17181843694) (lf 8117233999950018412552) (lf 17181843694) (lf 17181843694))) (node (node (lf 11745222791) (lf 981874338628845584) (lf 936852083834486844) (lf 11745222791)) (node (lf 7583670313) (lf 8855401020266358947884) (lf 7583670313) (lf 7583670313)) (node (lf 117112149942421) (lf 765703202493775910) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 8117504215927661133832) (lf 2039929) (lf 2039929))) (node (node (lf 1220745) (lf 1008919577168183374) (lf 1220745) (lf 1220745)) (node (lf 1405154423445291048) (lf 123157516910646) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 16980353243) (lf 1004418177570586674) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 8117504222524730900500) (lf 2023647) (lf 2023647))) (node (node (lf 10805813393) (lf 8855419019271705673744) (lf 10805813393) (lf 10805813393)) (node (lf 14295801989) (lf 9150566962934502342742) (lf 14295801989) (lf 14295801989)) (node (lf 6778560549) (lf 1099000917779185732) (lf 6778560549) (lf 6778560549)) (node (lf 3178801) (lf 8117513238520078680100) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 9003001997752602951730) (lf 13355901063)) (node (lf 96218878664843) (lf 123156577386536) (lf 96218878664843) (lf 96218878664843)) (node (lf 16174948559) (lf 1004413777510744084) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 6789149491433807593480) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 13087604776) (lf 7748569367438147846212) (lf 3422724115)) (node (lf 1089973376620322978) (lf 8855256906177794457646) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14430134471) (lf 1004413778718703654) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 8117306064141126238228) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111123) (lf 6420169578360718196752) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393259) (lf 123159127523406) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 1004413779926663224) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 6789167521225479897124) (lf 17249018097) (lf 17249018097))) (node (node (lf 88255274414894044227608610) (lf 94568469331996) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5436399685) (lf 115461539487826) (lf 5436399685) (lf 5436399685)) (node (lf 843817) (lf 936859785985917002) (lf 843817) (lf 843817)) (node (lf 3277113) (lf 7674692302657953431590) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 8117396148228301717546) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 8043735265026314502172) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893197963) (lf 846751503112175624) (lf 13893197963) (lf 13893197963)) (node (lf 110016824881924623630630956) (lf 1098992666073096272) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 3375481) (lf 909828287046959160) (lf 11476885643)) (node (lf 7315234853) (lf 819749693805723692) (lf 7315234853) (lf 7315234853)) (node (lf 133604958691475) (lf 1004403882979688484) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641320661) (lf 7231952413996934955016) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981059645083369476) (lf 1135007172595253302) (lf 9003002008747719229510) (lf 10182981059645083369476)) (node (lf 33538661720085) (lf 12482723892) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626072694859) (lf 1004410480452206634) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245757) (lf 7674674278363839266836) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14832607389) (lf 8855220860888101011472) (lf 14832607389) (lf 14832607389)) (node (lf 11658900734476825231388) (lf 136354475212896) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 942183) (lf 1004418178241675324) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 828752498637864996) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3293523) (lf 8117504234619358806058) (lf 1089541)) (node (lf 3825541159) (lf 8043555127638289121320) (lf 3825541159) (lf 3825541159)) (node (lf 44535523139655) (lf 990866691188293640) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 134148204101727) (lf 16040911023) (lf 16040911023))) (node (node (lf 1417373) (lf 3539327) (lf 8117450201319434911804) (lf 1417373)) (node (lf 855780147877691534) (lf 123156845821996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045637) (lf 945860936114782244) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 7305793433487435923464) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 14631329882) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669479) (lf 1135023662652096564) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 1004403883919212594) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 7748515297854340235284) (lf 1007711) (lf 1007711))) (node (node (lf 1564827) (lf 7822347307946563190800) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 9298239990318203011150) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 1004417079266902084) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 7674737337554715590692) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3293533) (lf 9002857882564526833714) (lf 13221798021)) (node (lf 101166412513444) (lf 1080956277062271016) (lf 101166412513444) (lf 101166412513444)) (node (lf 6510223439) (lf 1004400583371014164) (lf 6510223439) (lf 6510223439)) (node (lf 17181843664) (lf 6272631650169745866760) (lf 17181843664) (lf 17181843664))) (node (node (lf 1187857) (lf 819744752848519196) (lf 990895279363031100) (lf 1187857)) (node (lf 11216124825265393434640) (lf 9298140892434703007788) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 14832803989) (lf 860288695038050342) (lf 14832803989) (lf 14832803989)) (node (lf 16712130745) (lf 945830695786921992) (lf 16712130745) (lf 16712130745))) (node (node (lf 1515681) (lf 963886879429279828) (lf 1515681) (lf 1515681)) (node (lf 16711622839) (lf 8265123229802647207990) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218709) (lf 122607492759602) (lf 139103322218709) (lf 139103322218709)) (node (lf 1827007) (lf 945837292856688660) (lf 1827007) (lf 1827007))) (node (node (lf 15100813457) (lf 9150666003643397701648) (lf 15100813457) (lf 15100813457)) (node (lf 5839118407) (lf 8855446081551400173658) (lf 5839118407) (lf 5839118407)) (node (lf 134155788124324) (lf 936857586962661446) (lf 134155788124324) (lf 134155788124324)) (node (lf 3195187) (lf 9003001990056021557284) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1140924421) (lf 3178861) (lf 7674692312553558081592) (lf 1140924421)) (node (lf 102816082649227) (lf 8265069178910537269288) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101206673) (lf 945837291984273428) (lf 15101206673) (lf 15101206673)) (node (lf 2007157) (lf 9002758780282980319240) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 1080958476085461027) (lf 8117513256112264724548) (lf 10403094675)) (node (lf 33538930286643) (lf 8855274920576303972398) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430036119) (lf 945860936248999974) (lf 14430036119) (lf 14430036119)) (node (lf 16846250203) (lf 6936723450620822208532) (lf 16846250203) (lf 16846250203))) (node (node (lf 8043618171440365453450) (lf 8855139796094808195088) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 117661971955796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 945857083193573432) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 7674611236765148987428) (lf 3162371) (lf 3162371))) (node (node (lf 95119098552453) (lf 9297933718055750565916) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436399625) (lf 1004384089891045384) (lf 5436399625) (lf 5436399625)) (node (lf 991273) (lf 990902975072010314) (lf 991273) (lf 991273)) (node (lf 3506491) (lf 7305793449980110340134) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 7674692304856976687146) (lf 1335429)) (node (lf 6715398561535624495238) (lf 8265123215508996046876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027415749) (lf 1004410478170505224) (lf 14027415749) (lf 14027415749)) (node (lf 13429788193594314358828) (lf 115461539594322) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1187979) (lf 3506553) (lf 936849884811231288) (lf 1187979)) (node (lf 11611234469) (lf 963864884029063212) (lf 11611234469) (lf 11611234469)) (node (lf 8929206034056162730178) (lf 1004406082002976804) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641205973) (lf 7748461248061741924360) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537312389) (lf 954865386523361338) (lf 990902975944425546) (lf 10537312389)) (node (lf 93091568025198314593337380) (lf 13825065012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 138003407855771) (lf 909820589593149482) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224522429) (lf 9002839851673342902292) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 778273) (lf 1080943082922737680) (lf 778273) (lf 778273)) (node (lf 139100905906333) (lf 138555109113976) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925349) (lf 103361341546556) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 7453331372673524531236) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 990885383758381098) (lf 2483200005)) (node (lf 335909) (lf 9297933724652820332584) (lf 335909) (lf 335909)) (node (lf 131405666967751) (lf 122604674187272) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211053) (lf 6272559592575707807752) (lf 7584211053) (lf 7584211053))) (node (node (lf 5301739535) (lf 119857706909763) (lf 8117459208518689669180) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 8265069181109560524844) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262509879316) (lf 990882084351082532) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130775) (lf 882780301003620360) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237141) (lf 16107724912) (lf 1237141) (lf 1237141)) (node (lf 9076653869361651925142) (lf 1135026961187029044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 882803389875388466) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 7674737328758622568468) (lf 2105583) (lf 2105583))) (node (node (lf 1826967) (lf 8855364976076177129488) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 8265123246295321624660) (lf 680003) (lf 680003)) (node (lf 958565) (lf 990899682979577924) (lf 958565) (lf 958565)) (node (lf 3162411) (lf 7674755351953225105444) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 882803390747803698) (lf 4765048839)) (node (lf 101166412497032) (lf 8264961092519480180776) (lf 101166412497032) (lf 101166412497032)) (node (lf 53331750412305) (lf 860290892853379092) (lf 53331750412305) (lf 53331750412305)) (node (lf 7718199347) (lf 7231862342004387381256) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956873) (lf 927831143905607708) (lf 7748524331441874059332) (lf 9731956873)) (node (lf 63225878470707) (lf 9298239971626505338924) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510330671253) (lf 1004406082137194534) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315284664) (lf 1098953083654602760) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3959660571) (lf 1135023665269669972) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 117660227125306) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353237) (lf 1004406083345154104) (lf 16980353237) (lf 16980353237)) (node (lf 8658067569) (lf 1098959680724369428) (lf 8658067569) (lf 8658067569))) (node (node (lf 417827) (lf 6862945485923151052828) (lf 417827) (lf 417827)) (node (lf 127008023109831) (lf 9298239996915272777818) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986798663) (lf 1004418178912763974) (lf 7986798663) (lf 7986798663)) (node (lf 3375413) (lf 9002812839971183280166) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11342520455) (lf 3309933) (lf 7305793459875714990136) (lf 11342520455)) (node (lf 8633913991695816810658) (lf 8265105207707556298792) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 105013293449236) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 7305676339897124077576) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161207443) (lf 1135014320024813612) (lf 9003002007648207601732) (lf 14161207443)) (node (lf 33538661834789) (lf 119858445107246) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761493) (lf 105014501408806) (lf 1761493) (lf 1761493)) (node (lf 2072701) (lf 7231889370199221420052) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875818004) (lf 7600815242275805528080) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 33539064504365) (lf 136353669906516) (lf 33539064504365) (lf 33539064504365)) (node (lf 12986944728738600452128) (lf 101162318291000) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293443) (lf 6936777502612443775012) (lf 3293443) (lf 3293443))) (node (node (lf 774711505958748292) (lf 1080949679992504348) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 565257) (lf 860278797419986952) (lf 565257) (lf 565257)) (node (lf 7315742763) (lf 1098989367538212938) (lf 7315742763) (lf 7315742763)) (node (lf 3326269) (lf 891803992932794406) (lf 3326269) (lf 3326269)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 1098969576329019430) (lf 155653)) (node (lf 56628540203047) (lf 116558702215196) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328519692063694914) (lf 860285394489851912) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 990906280049344592) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3178869) (lf 882806689282687032) (lf 1138699)) (node (lf 3020251173) (lf 9298167911833444024360) (lf 3020251173) (lf 3020251173)) (node (lf 102158438002440724053245970) (lf 1099000914557960212) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389332) (lf 7231925392399170682888) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220629) (lf 138549404860468) (lf 8117504250012521594950) (lf 1220629)) (node (lf 64324987412501) (lf 9150512897748741242926) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843413) (lf 860285396771553322) (lf 1843413) (lf 1843413)) (node (lf 68727329235005) (lf 7305712375291212873748) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12684861595) (lf 94567664025616) (lf 12684861595) (lf 12684861595)) (node (lf 68723570860061) (lf 136353804124246) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821457) (lf 882808887433527356) (lf 17248821457) (lf 17248821457)) (node (lf 3457297) (lf 801730900873592868) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597575) (lf 3490127) (lf 7674728333653995716650) (lf 1597575)) (node (lf 1384489) (lf 9298167905236374257692) (lf 1384489) (lf 1384489)) (node (lf 1810635) (lf 909801897895477256) (lf 1810635) (lf 1810635)) (node (lf 16175194347) (lf 1099000918718709842) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187973) (lf 3416479) (lf 990893080339775544) (lf 1187973)) (node (lf 3154468903) (lf 9297978762848117375020) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 891802892548751396) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 7305757404690416893960) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5838921751) (lf 13825761358) (lf 990906274479308880) (lf 5838921751)) (node (lf 31339772796967) (lf 16107044916) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1004423674591936554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606779068) (lf 7748479269057321205780) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319067) (lf 116557896908816) (lf 1319067) (lf 1319067)) (node (lf 138551150084252) (lf 8265105228598277226574) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990887) (lf 891820484734795844) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 9002857874867945439268) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 8117396152626348228658) (lf 11074084997)) (node (lf 335881) (lf 837761893560385576) (lf 335881) (lf 335881)) (node (lf 131405532717199) (lf 738671709124853780) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584194641) (lf 7305577260705321746440) (lf 7584194641) (lf 7584194641))) (node (node (lf 13892722831) (lf 927831143100301328) (lf 909830486070214716) (lf 13892722831)) (node (lf 7583686697) (lf 9150539918246993887276) (lf 7583686697) (lf 7583686697)) (node (lf 134705007206611) (lf 1098968476817285156) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781943) (lf 9002902895471056437256) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458901) (lf 954876381639639118) (lf 12416458901) (lf 12416458901)) (node (lf 66524279136309) (lf 113261912113206) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890977949) (lf 1004413779524010034) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056415) (lf 7674755343157132083220) (lf 2056415) (lf 2056415))) (node (node (lf 6509830173) (lf 9298113855443775946768) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 9298239993616737894484) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 122608700719172) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 8117504231320823922724) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 8117504239017405317170) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 116559507521576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192721) (lf 891794096455729172) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662515) (lf 738665112927502344) (lf 16443662515) (lf 16443662515))) (node (node (lf 936836693155233928) (lf 774711505823563816) (lf 8117477227315245695044) (lf 936836693155233928)) (node (lf 133602945163411) (lf 1080959575597154350) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426780905495) (lf 1004411579695415334) (lf 65426780905495) (lf 65426780905495)) (node (lf 8255135803) (lf 7305649324896429572116) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550643867) (lf 1135026963804553306) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648923) (lf 138550948364346) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 1004411580903374904) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 8117315080136474017828) (lf 17249050873) (lf 17249050873))) (node (node (lf 1351717) (lf 8855193845887406506012) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 105015306608690) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 122608834936902) (lf 16577781927) (lf 16577781927)) (node (lf 3506487) (lf 8117396146029278461990) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155655) (lf 3211591) (lf 6936804527508742930474) (lf 155655)) (node (lf 100617059377319) (lf 131951865233436) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233317385788735498) (lf 828737104602660872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930661) (lf 114356457824336) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1400971) (lf 3309941) (lf 891813888537444408) (lf 1400971)) (node (lf 59926403964965) (lf 95669054717996) (lf 59926403964965) (lf 59926403964965)) (node (lf 118211795902611) (lf 860285396368900132) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676543674628493180980) (lf 801715507710803976) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46732801187861) (lf 927841589735833654) (lf 945864780647383110) (lf 46732801187861)) (node (lf 31339638464533) (lf 9298239972726016966702) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 1004406082405629994) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 7231952420594004721684) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12684861589) (lf 8855211853688846254096) (lf 12684861589) (lf 12684861589)) (node (lf 68723570745373) (lf 136354072559706) (lf 68723570745373) (lf 68723570745373)) (node (lf 876645) (lf 1004413780195098684) (lf 876645) (lf 876645)) (node (lf 3277077) (lf 7305739405685070168100) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3195219) (lf 8117459198623085019178) (lf 1335443)) (node (lf 2751782949) (lf 6862963506918730334248) (lf 2751782949) (lf 2751782949)) (node (lf 1810629) (lf 1004417075240370184) (lf 1810629) (lf 1810629)) (node (lf 16040943823) (lf 1098999263142862940) (lf 16040943823) (lf 16040943823))) (node (node (lf 11611119749) (lf 3383707) (lf 7453367414664683094076) (lf 11611119749)) (node (lf 131403384971431) (lf 116559775957036) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 936853736860024868) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147507) (lf 8117414143935113560072) (lf 8121147507) (lf 8121147507))) (node (node (lf 1761431) (lf 14362632278) (lf 1098993765584830546) (lf 1761431)) (node (lf 101717107957927) (lf 1080977167783411764) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 1098983323848310826) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 7305793440084505690132) (lf 1056887) (lf 1056887))) (node (node (lf 1826977) (lf 131951059927056) (lf 1826977) (lf 1826977)) (node (lf 1564859) (lf 8855446074954330406990) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 1004413780731969604) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 8117450188125295378468) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1613957) (lf 3178845) (lf 7674692309255023198258) (lf 1613957)) (node (lf 101716168335497) (lf 963862685005807656) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092566125265038) (lf 860280997248581652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175186128) (lf 666607518889443336) (lf 16175186128) (lf 16175186128))) (node (node (lf 13892706439) (lf 1008895936393117712) (lf 9002947960054632546364) (lf 13892706439)) (node (lf 7583670289) (lf 9298122878036193493036) (lf 7583670289) (lf 7583670289)) (node (lf 134704470319253) (lf 860285396503117862) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121131065) (lf 936823496532164616) (lf 8121131065) (lf 8121131065))) (node (node (lf 1515669) (lf 1008919579315667022) (lf 1515669) (lf 1515669)) (node (lf 11511308765289750364200) (lf 131953610063926) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14832853149) (lf 990896933328093234) (lf 14832853149) (lf 14832853149)) (node (lf 2023615) (lf 936830093601931284) (lf 2023615) (lf 2023615))) (node (node (lf 15100813469) (lf 9298140877041540218896) (lf 15100813469) (lf 15100813469)) (node (lf 15369543813) (lf 9298140915524447191126) (lf 15369543813) (lf 15369543813)) (node (lf 16443547845) (lf 909835989198389318) (lf 16443547845) (lf 16443547845)) (node (lf 3211569) (lf 945846088949710884) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 1098976173398786098) (lf 13356032135)) (node (lf 129204361732267) (lf 131952670539816) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448465) (lf 936830092729516052) (lf 14027448465) (lf 14027448465)) (node (lf 16846315699) (lf 6936723444023752441864) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 11543085091) (lf 8117504248913009967172) (lf 5570207763)) (node (lf 1089971177395601554) (lf 102266258800686) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16577650899) (lf 936853736994242598) (lf 16577650899) (lf 16577650899)) (node (lf 16980598971) (lf 738671709997269012) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 85771570872336) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 131955220676686) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 936853738202202168) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 6936741473815424745508) (lf 17249018081) (lf 17249018081))) (node (node (lf 88255274378863047984037892) (lf 8043555121041219354652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581701) (lf 120959097626716) (lf 581701) (lf 581701)) (node (lf 991345) (lf 936859779543466058) (lf 991345) (lf 991345)) (node (lf 3359035) (lf 8117414160427787976742) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 828755797172748330) (lf 1106053)) (node (lf 127005875314855) (lf 8265096193911231774748) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772377291) (lf 1004406080123928584) (lf 15772377291) (lf 15772377291)) (node (lf 13429734148749317144620) (lf 1099000918584492112) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624369291) (lf 3408249) (lf 9002920936257845018680) (lf 13624369291)) (node (lf 7315365933) (lf 11543150636) (lf 7315365933) (lf 7315365933)) (node (lf 120410953375891) (lf 846766894127480868) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576213) (lf 7305739390291907379208) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980840616371454885892) (lf 12483584058) (lf 1098987168515063878) (lf 83418980840616371454885892)) (node (lf 64325524299813) (lf 954865381221548084) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961242) (lf 891817740988891178) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067049149) (lf 7748461254658811691028) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414157133615939732) (lf 9664102416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399599773) (lf 138553498501216) (lf 103916399599773) (lf 103916399599773)) (node (lf 942187) (lf 990896933999181884) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 9002839860469435924516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 936842188229836842) (lf 1409359877)) (node (lf 2751782921) (lf 8264916056523206393896) (lf 2751782921) (lf 2751782921)) (node (lf 100949364644900102929465358) (lf 1004423672310235144) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 134155384815724) (lf 16040714415) (lf 16040714415))) (node (node (lf 774704907479498884) (lf 1597475) (lf 882808888305942588) (lf 774704907479498884)) (node (lf 1071961176664260774) (lf 131952938975276) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995510293) (lf 945846088077295652) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 7674728314962298044424) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 15033720928) (lf 14429642887) (lf 14429642887)) (node (lf 135801968418983) (lf 1080981565829988404) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 860290894866645042) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 8117450179329202356244) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826971) (lf 7896134284241535614992) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 8043744303011894837332) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 945863686705791044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260711) (lf 8117459195324550135844) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3318163) (lf 7305793456577180106802) (lf 1105927)) (node (lf 92919873962120) (lf 1134999473396023336) (lf 92919873962120) (lf 92919873962120)) (node (lf 7583965263) (lf 860288693830090772) (lf 7583965263) (lf 7583965263)) (node (lf 1990771) (lf 6567779555349635563528) (lf 1990771) (lf 1990771))) (node (node (lf 1140973577) (lf 837759151358033948) (lf 9003002003250161090620) (lf 1140973577)) (node (lf 1369155862324903952) (lf 8855446056262632734764) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 16443416773) (lf 1004403883113906214) (lf 16443416773) (lf 16443416773)) (node (lf 17249018101) (lf 9002956938666584981512) (lf 17249018101) (lf 17249018101))) (node (node (lf 1515657) (lf 981901277938794580) (lf 1515657) (lf 1515657)) (node (lf 16711622825) (lf 9298239977124063477814) (lf 16711622825) (lf 16711622825)) (node (lf 16980386013) (lf 1098983324385181746) (lf 16980386013) (lf 16980386013)) (node (lf 9445859000902036996286) (lf 9002956945263654748180) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 303139) (lf 9298239956233342550032) (lf 303139) (lf 303139)) (node (lf 6912860231) (lf 9150593986731289870426) (lf 6912860231) (lf 6912860231)) (node (lf 1892455) (lf 936857580520210502) (lf 1892455) (lf 1892455)) (node (lf 3227955) (lf 1098968476817391652) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2751602697) (lf 3195245) (lf 8117414170323392626744) (lf 2751602697)) (node (lf 129205167055019) (lf 8855364989270316662824) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174948497) (lf 1004418175557320724) (lf 16174948497) (lf 16174948497)) (node (lf 66528306159669) (lf 6789167505832317108232) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12013707411) (lf 1080958479508570156) (lf 945863681135755332) (lf 12013707411)) (node (lf 31339638579237) (lf 113261375242286) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 1004418176765280294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 9002758786880050085908) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 9297861653864642740240) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 119860995244116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 1004418177973239864) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 765702103854563364) (lf 3219847) (lf 3219847))) (node (node (lf 125905692598437) (lf 95667980976156) (lf 125905692598437) (lf 125905692598437)) (node (lf 581641) (lf 860277697908342792) (lf 581641) (lf 581641)) (node (lf 13282196226605658701864) (lf 111057922941002) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3522875) (lf 7674728331454972461094) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 8117414162626811232298) (lf 1597573)) (node (lf 8486322024707362447522) (lf 8855419025868775440412) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14832771275) (lf 891817738707189768) (lf 14832771275) (lf 14832771275)) (node (lf 1957999) (lf 115455969452114) (lf 1957999) (lf 1957999))) (node (node (lf 11611119755) (lf 3187075) (lf 9002947957855609290808) (lf 11611119755)) (node (lf 12684992683) (lf 1008900880973856812) (lf 12684992683) (lf 12684992683)) (node (lf 8043744303020015894674) (lf 882810541331480612) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461525) (lf 8117396129536604045320) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295474325) (lf 963872585778118714) (lf 1098989367538319434) (lf 14295474325)) (node (lf 93091568025198314593337364) (lf 14227767348) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675210) (lf 936842187357421610) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664395965) (lf 7231970434992514236436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 221207) (lf 100065222246416) (lf 221207) (lf 221207)) (node (lf 103916332482716) (lf 8043735292514105196622) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990885) (lf 122608163848252) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 7674692301558441803812) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 1098971775352274986) (lf 4630683653)) (node (lf 31338833158153) (lf 783718697629237288) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912858267791) (lf 1098983321566609416) (lf 114912858267791) (lf 114912858267791)) (node (lf 925807) (lf 6567707497755597504520) (lf 925807) (lf 925807))) (node (node (lf 5301985295) (lf 819744752043212816) (lf 891816087560699964) (lf 5301985295)) (node (lf 3154485289) (lf 9298086849239174463532) (lf 3154485289) (lf 3154485289)) (node (lf 14832804051) (lf 105014367191076) (lf 14832804051) (lf 14832804051)) (node (lf 16712130743) (lf 9002893888271801679880) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376969) (lf 16644333688) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 1080987063388209204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441861204) (lf 1004410480989077554) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105567) (lf 7748524305053594992660) (lf 2105567) (lf 2105567))) (node (node (lf 1564815) (lf 9298086833846011674640) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 9298140914424935563348) (lf 1614019) (lf 1614019)) (node (lf 827461) (lf 990899676537126980) (lf 827461) (lf 827461)) (node (lf 3195179) (lf 8117477209723059650596) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9002893911361545863218) (lf 9597689991)) (node (lf 1400875) (lf 102265856147496) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 1004406080929234964) (lf 62127843434513) (lf 62127843434513)) (node (lf 111830139851395719213236274) (lf 7305649318299359805448) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14026940559) (lf 954852741669879836) (lf 8117459212916736180292) (lf 14026940559)) (node (lf 92487031301390908245950482) (lf 9298276000423524368428) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206549) (lf 882810541465698342) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 6567779561946705330196) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 1080981569252753494) (lf 6107144219) (lf 6107144219)) (node (lf 94902964506261946789871642) (lf 119859250413626) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14832803997) (lf 882810542673657912) (lf 14832803997) (lf 14832803997)) (node (lf 8658067553) (lf 6567788577942053109796) (lf 8658067553) (lf 8658067553))) (node (node (lf 1351843) (lf 92369446043676) (lf 1351843) (lf 1351843)) (node (lf 118211393151111) (lf 9150666047623862812768) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 990900776048754758) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 6936804525309719674918) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9731907717) (lf 3342701) (lf 7453367412465659838520) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 8265123222106065813544) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 81371108990996) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 7674611221371986198536) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013756563) (lf 11678277678) (lf 1098986069003436100) (lf 12013756563)) (node (lf 33538661834773) (lf 123156980039726) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711950551) (lf 91266713640998) (lf 16711950551) (lf 16711950551)) (node (lf 68727732019293) (lf 7305676346494193844244) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127663781805736280084) (lf 8264898028930557345808) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 138552693194836) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450695200) (lf 122607895412792) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 7231925407792333471780) (lf 3318163) (lf 3318163))) (node (node (lf 8412490009117514285188) (lf 1134992876326256668) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 663561) (lf 747672311309844488) (lf 663561) (lf 663561)) (node (lf 7181262891) (lf 1099000918181838922) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 8117504232420335550502) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 6789203553321033809962) (lf 286725)) (node (lf 88859811120685952419553314) (lf 117658213859356) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12175256455500754599946) (lf 801715506838388744) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 990906273606893648) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3195253) (lf 9002893914660080746552) (lf 5033517067)) (node (lf 4094009387) (lf 9150666016837537234984) (lf 4094009387) (lf 4094009387)) (node (lf 102158438020455122562727954) (lf 860278799299035172) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389300) (lf 7305712368694143107080) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 29139004465171) (lf 837769597188259894) (lf 936857581392625734) (lf 29139004465171)) (node (lf 33538930286629) (lf 8855419035764380090414) (lf 33538930286629) (lf 33538930286629)) (node (lf 2040021) (lf 860288695306485802) (lf 2040021) (lf 2040021)) (node (lf 68726792364093) (lf 7674647256766074994708) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14832345243) (lf 7600833256674315042832) (lf 14832345243) (lf 14832345243)) (node (lf 33538661785629) (lf 138552827412566) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101206689) (lf 1004410481660166204) (lf 15101206689) (lf 15101206689)) (node (lf 3178773) (lf 9002812838871671652388) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3211601) (lf 8117450191423830261802) (lf 1204363)) (node (lf 2751782949) (lf 9298239962830412316700) (lf 2751782949) (lf 2751782949)) (node (lf 14832771269) (lf 1004413776705437704) (lf 14832771269) (lf 14832771269)) (node (lf 16175194343) (lf 120959097733212) (lf 16175194343) (lf 16175194343))) (node (node (lf 11611119761) (lf 3506557) (lf 9003002001051137835064) (lf 11611119761)) (node (lf 3154436111) (lf 102266124582956) (lf 3154436111) (lf 3154436111)) (node (lf 51132995625029) (lf 1004411579561197604) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135041812513980628) (lf 7453331357280361742344) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237139) (lf 13826023502) (lf 9003002014245277368400) (lf 1237139)) (node (lf 93696104730989123407855654) (lf 16643981364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 105014769844266) (lf 1810525) (lf 1810525)) (node (lf 1139548161054572732) (lf 8117414150532183326740) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1319063) (lf 117657408552976) (lf 1319063) (lf 1319063)) (node (lf 516155) (lf 8855401038958056620110) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 1004411581708681284) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 7305793448880598712356) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 828760195219259442) (lf 13221568645)) (node (lf 3825541129) (lf 11274715176) (lf 3825541129) (lf 3825541129)) (node (lf 8781650092566125297862) (lf 1004392886789505044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 925777) (lf 7674512142180183867400) (lf 925777) (lf 925777))) (node (node (lf 11745222795) (lf 954852740864573456) (lf 9002920938456868274236) (lf 11745222795)) (node (lf 7583686673) (lf 9298113870836938735660) (lf 7583686673) (lf 7583686673)) (node (lf 121510330785941) (lf 1099000915631702052) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577650871) (lf 8117477194329896861704) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319061) (lf 963883580894396494) (lf 1319061) (lf 1319061)) (node (lf 66524279136297) (lf 116560447045686) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853205) (lf 936853737799548978) (lf 14832853205) (lf 14832853205)) (node (lf 2056383) (lf 9002920916466635718676) (lf 2056383) (lf 2056383))) (node (node (lf 6509830161) (lf 8855401004873196158992) (lf 6509830161) (lf 6509830161)) (node (lf 11953940565910645915652) (lf 9298276022413756923988) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 1098986074036666436) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 936838889694953508) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 9002947954557074407474) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 117659019165736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12396716473473078771728) (lf 1004411578487455764) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577880275) (lf 9002749773083725561864) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 819747502097350696) (lf 909834884116725828) (lf 1204243)) (node (lf 133603213598867) (lf 1135002771930906670) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856248672278) (lf 909832139229970470) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 7674584206371291693076) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698127515) (lf 1080987066810892384) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393267) (lf 116562057658446) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 909832140437930040) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 747687705345048612) (lf 17249050865) (lf 17249050865))) (node (node (lf 29140078370853) (lf 9297915703657241051164) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575395639430) (lf 105015709261880) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 1098987168514957382) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 9002839861568947552294) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 7231952432688632627242) (lf 155659)) (node (lf 96218610196615) (lf 136349911810076) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698537163) (lf 1004403881100640264) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930605) (lf 122609506025552) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1663115) (lf 3342709) (lf 9002902921859335503928) (lf 1663115)) (node (lf 59927477723179) (lf 8264925065921484406828) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361361107) (lf 1004400584444756004) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676557187076642734132) (lf 9002812823478508863496) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10182836931262867980292) (lf 954863187500105782) (lf 9002956972751445442630) (lf 10182836931262867980292)) (node (lf 64325255864357) (lf 12214255668) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398278219) (lf 882810541734133802) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 7305739396888977145876) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14832345237) (lf 9297933711458680799248) (lf 14832345237) (lf 14832345237)) (node (lf 11658900734477227950124) (lf 138553095848026) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 942181) (lf 1004417078730031164) (lf 942181) (lf 942181)) (node (lf 3293461) (lf 7674674287159932289060) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3227987) (lf 891806191956049962) (lf 1597587)) (node (lf 3825541159) (lf 94569274638376) (lf 3825541159) (lf 3825541159)) (node (lf 120960239354052) (lf 945830694914506760) (lf 120960239354052) (lf 120960239354052)) (node (lf 16040943791) (lf 1099000919389798492) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286277) (lf 3408255) (lf 7674728343549600366652) (lf 1286277)) (node (lf 131403384971407) (lf 117659287601196) (lf 131403384971407) (lf 131403384971407)) (node (lf 46734814781461) (lf 936838888822538276) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 846751503984590856) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 14362894422) (lf 1098999263142969436) (lf 12282159251)) (node (lf 135802102669491) (lf 981901273039798324) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605909) (lf 1099000916034355242) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056879) (lf 7453367392674450538516) (lf 1056879) (lf 1056879))) (node (node (lf 1269911) (lf 136349106503696) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 9298167932724164952142) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 936856487451033668) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 882795694166409252) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3244381) (lf 8117414167024857743410) (lf 11074183301)) (node (lf 101716168319113) (lf 981877083783725096) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092016033906830) (lf 1004396185324437524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541456) (lf 9002677715489687502856) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892968591) (lf 1080953530431176720) (lf 8117513251714218213436) (lf 13892968591)) (node (lf 7583637521) (lf 8265123224305089069100) (lf 7583637521) (lf 7583637521)) (node (lf 14832804037) (lf 801731999512805414) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259515448) (lf 9002947931467330224136) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416458889) (lf 1080977171206242382) (lf 12416458889) (lf 12416458889)) (node (lf 12416639145) (lf 136351656640566) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766813) (lf 1004423675128807474) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 9002947938064399990804) (lf 1958111) (lf 1958111))) (node (node (lf 1319057) (lf 8855446040869469945872) (lf 1319057) (lf 1319057)) (node (lf 1026937276495052932) (lf 9298167937122211463254) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 909835982755938374) (lf 16443547813) (lf 16443547813)) (node (lf 3244337) (lf 9002956954059747770404) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7231970454783723536440) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 136350717116456) (lf 102815948431499) (lf 102815948431499)) (node (lf 132506252353743) (lf 1004417076045676564) (lf 132506252353743) (lf 132506252353743)) (node (lf 16309182643) (lf 7231871349203642138632) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 11544059948) (lf 936856481880997956) (lf 5570453523)) (node (lf 1089973376418857106) (lf 8043618181331607306286) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14430134423) (lf 936839988334166054) (lf 14430134423) (lf 14430134423)) (node (lf 16846315739) (lf 9002749779680795328532) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 8043483056850111528976) (lf 14698111115) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 136353267253326) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 936849883938816056) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 7231889378995314442276) (lf 17248952545) (lf 17248952545))) (node (node (lf 88255274414891845003001860) (lf 8264916049926136627228) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294601) (lf 860268901815189512) (lf 4765294601) (lf 4765294601)) (node (lf 8121098281) (lf 945866978798223434) (lf 8121098281) (lf 8121098281)) (node (lf 3391803) (lf 846767996659007526) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 9002839863767970807850) (lf 1138821)) (node (lf 127004935774343) (lf 9150539909450900865052) (lf 127004935774343) (lf 127004935774343)) (node (lf 14698504331) (lf 882810539452432392) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314407980) (lf 990907373118521426) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 3424633) (lf 7748569360841078079544) (lf 13624500363)) (node (lf 59927477723173) (lf 927836086473228332) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605092909203) (lf 860290893927120932) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 7453313342881852227592) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312403) (lf 13087752250) (lf 8117504252211544850506) (lf 10537312403)) (node (lf 64325524299797) (lf 1080966172666970164) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 1004411579963850794) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719069) (lf 8117396136133673811988) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270363) (lf 927820693310439440) (lf 270363) (lf 270363)) (node (lf 139100906021037) (lf 136355548954736) (lf 139100906021037) (lf 139100906021037)) (node (lf 106994141370981130044981282) (lf 1004423675799896124) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 7231970443788607258660) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 9002947950159027896362) (lf 2483101701)) (node (lf 3825541157) (lf 8855211866882985787432) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929432590) (lf 105012488142856) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 6051198663690790535176) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 1335363) (lf 9002893916859104002108) (lf 1171471)) (node (lf 1071961176664260750) (lf 136350985551916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045589) (lf 1004418176631062564) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 7748515291257270468616) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 15033983072) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 1008926169741606964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767837) (lf 1004406082942500914) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 882786898073387028) (lf 2105595) (lf 2105595))) (node (node (lf 1237135) (lf 8043708236831480463376) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 8265105231896812109908) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 945863680263340100) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 891802893421166628) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 7674728338052042227762) (lf 2617319431)) (node (lf 828755251310133384) (lf 100066832859176) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465169) (lf 828743701672427540) (lf 5436465169) (lf 5436465169)) (node (lf 7852679251) (lf 6789140484234552836104) (lf 7852679251) (lf 7852679251))) (node (node (lf 5435957257) (lf 10940022812) (lf 1098981670956924988) (lf 5435957257)) (node (lf 1466419) (lf 9298167914032467279916) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 860290894061338662) (lf 14295802005) (lf 14295802005)) (node (lf 16712114361) (lf 990866692060708872) (lf 16712114361) (lf 16712114361))) (node (node (lf 828750302433935496) (lf 1080980469741125716) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 136351858475176) (lf 113262180548666) (lf 136351858475176) (lf 136351858475176)) (node (lf 15101304989) (lf 1099000916571226162) (lf 15101304989) (lf 15101304989)) (node (lf 2105473) (lf 990873289130475540) (lf 2105473) (lf 2105473))) (node (node (lf 319523) (lf 6346436651858344083484) (lf 319523) (lf 319523)) (node (lf 5302181895) (lf 9298167939321234718810) (lf 5302181895) (lf 5302181895)) (node (lf 843847) (lf 1004417079401119814) (lf 843847) (lf 843847)) (node (lf 3309875) (lf 6936741474914936373286) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9731907719) (lf 3244397) (lf 846777892263657528) (lf 9731907719)) (node (lf 129204361715851) (lf 8265096200508301541416) (lf 129204361715851) (lf 129204361715851)) (node (lf 132506252353681) (lf 990873288258060308) (lf 132506252353681) (lf 132506252353681)) (node (lf 68727329415253) (lf 6936741458422261956616) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161191059) (lf 1080958476085649452) (lf 9002956971651933814852) (lf 14161191059)) (node (lf 31339638579221) (lf 116559910174766) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101255893) (lf 990896932522786854) (lf 15101255893) (lf 15101255893)) (node (lf 16846119099) (lf 6789167512429386874900) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 756683905725431824) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 123159530176596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 990893079467360312) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 9002776810074652622884) (lf 3252619) (lf 3252619))) (node (node (lf 125905424130181) (lf 8855220867485170778140) (lf 125905424130181) (lf 125905424130181)) (node (lf 663621) (lf 738665112055087112) (lf 663621) (lf 663621)) (node (lf 1925227) (lf 122609103372362) (lf 1925227) (lf 1925227)) (node (lf 3178813) (lf 8117450189224807006246) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 846770195682263082) (lf 1138823)) (node (lf 8486285992611741450374) (lf 9298140883638609985564) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712331) (lf 891787499385962504) (lf 1712331) (lf 1712331)) (node (lf 7584211023) (lf 122609640243282) (lf 7584211023) (lf 7584211023))) (node (node (lf 1286283) (lf 3219847) (lf 8117513249515194957880) (lf 1286283)) (node (lf 12684992677) (lf 1080958476085526572) (lf 12684992677) (lf 12684992677)) (node (lf 8929188018558074372242) (lf 882795693293994020) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 828737105475076104) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295408773) (lf 981886984287633466) (lf 8117513262709334491216) (lf 14295408773)) (node (lf 93091568025196665124454420) (lf 14362001460) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191345281055680184474) (lf 1004418177033715754) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975708) (lf 7305757411287486660628) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778267) (lf 102264245534736) (lf 778267) (lf 778267)) (node (lf 138551150198956) (lf 8265096221399022469198) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876163) (lf 1098983325056270396) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 7748479277853414228004) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 6936804531906789441586) (lf 4630814725)) (node (lf 3825541157) (lf 95668786282536) (lf 3825541157) (lf 3825541157)) (node (lf 131405666967695) (lf 1098953083654496264) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194641) (lf 6789068426640514777096) (lf 7584194641) (lf 7584194641))) (node (node (lf 9731956875) (lf 837759150552727568) (lf 9002902924058358759484) (lf 9731956875)) (node (lf 3154485265) (lf 8043735273822407524396) (lf 3154485265) (lf 3154485265)) (node (lf 14295916741) (lf 90167202013220) (lf 14295916741) (lf 14295916741)) (node (lf 16577880279) (lf 7674737322161552801800) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237129) (lf 16644595832) (lf 1237129) (lf 1237129)) (node (lf 9076653868811560468630) (lf 1135030259721961524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839366271999406669852) (lf 891817741525762098) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105535) (lf 8117459186528457113620) (lf 2105535) (lf 2105535))) (node (node (lf 1826959) (lf 8043735258429244735504) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 8855446078252865290324) (lf 1630403) (lf 1630403)) (node (lf 827429) (lf 1004423676336767044) (lf 827429) (lf 827429)) (node (lf 3244331) (lf 909817291930681380) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 7674737345251296985138) (lf 10134560903)) (node (lf 32438747504683) (lf 8855274917277769089064) (lf 32438747504683) (lf 32438747504683)) (node (lf 7584096337) (lf 882810540257738772) (lf 7584096337) (lf 7584096337)) (node (lf 16577896691) (lf 7453223270889304653832) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715081) (lf 963859940924637212) (lf 891820485607211076) (lf 10805715081)) (node (lf 92487031319405306755432466) (lf 819750793317351470) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470204565) (lf 882796792805621798) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615731) (lf 6789140490831622602772) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107389979) (lf 1135024764781297750) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 123157785346106) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 882806688410271800) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034801) (lf 6789149506826970382372) (lf 8658034801) (lf 8658034801))) (node (node (lf 1368227) (lf 7822176177757792567324) (lf 1368227) (lf 1368227)) (node (lf 127007486173319) (lf 9298240000213807661152) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911047) (lf 1004423676470984774) (lf 16040911047) (lf 16040911047)) (node (lf 3506485) (lf 7231952430489609371686) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11342520453) (lf 3285391) (lf 7674728341350577111096) (lf 11342520453)) (node (lf 8633913990596238000266) (lf 8855419032465845207080) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 63228026216531) (lf 122605479493652) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528305913909) (lf 765686710691774472) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161240211) (lf 13087653934) (lf 8117477228414757322822) (lf 14161240211)) (node (lf 64325524299827) (lf 131953073193006) (lf 64325524299827) (lf 64325524299827)) (node (lf 1843415) (lf 122606687453222) (lf 1843415) (lf 1843415)) (node (lf 70926889492573) (lf 6789203541226405904404) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10478164998020239958042) (lf 8855193839290336739344) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570860085) (lf 119861129461846) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471084095471648) (lf 1098983324787834936) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326211) (lf 7305712384087305895972) (lf 3326211) (lf 3326211))) (node (node (lf 1026913085091496068) (lf 100066027552796) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663051) (lf 1004393985495842824) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 945870283775557712) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 936839989206581286) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0c251449d8786127210dc1df04350f9e1df83e689eb15cc27a4337875e0cda19dc3af06750bc60f182f085d7078c17542ef83c60bba140c1e105010fa61df83e887cb0efc1f243e1877e0f821f1c3bf07c512861e184a08a4b15c429245218ae2148228fc5710a3d148e2b885228b1315bc2c45271877e49c2936c35324d948c61e19230a42f078490b52898b9e477a8ffc1dd23fd46ee0f191baa3270ebc8c9528781ca019410f42b7843608842f082b6a50b03dc090478f90aa1e3c08952838b4a1a82940c7e51083218442047e391321f8a93fc62b0c9549f60e780e4a4f7086c10e80150b3207fa93cd1f9111949de032926f043d49d62f286daa4e71d5415881c0a4e301b42f383e8a4df032c0638030804b169c012821ea4db0ebc35e812b067544fe0b6913ea4d70b2416589ac893f0f0c24f52698762030c8bd5267896243ca932c16f017e0702931c7610a6e493c930c1c510c605f43cdc7ff0f35497e0af86e508fa145292ec1cf02ad496e3768370a447488c7d58ee309563eb22c0c5670b010f3e02383cea4b315cc2b7850aa4af189c31285b4a4ab0ebc0958336a4a70584018525190b6225e44c8896a49f159c0e285370af949365328a6708fa29a276cc5d11db144ae7ac90fb095e44aa925c7390e821c7a24fc66f093d49263b38720a48f321471284af1b95491679590d1095e42da24fc101093d490e3b391bf245e16d21b9c3ad06e549060d281af02ad1f0e3fe87c2a47f06b40dd8156a47b48ac91dc1c9035e065291cc0f7094148de9179232a46b1cec392523380c20882918c5710ae6126a917c5e50bc21d52916c26906e10b760ed82dca45707240ab5229858e2c02913c3c301ee127a912c4af219d488e9108ee9094e3baa910c4b5095e3f2a90fc5fb03b20a3c8d451bf8ece46fa90ec3c3093d486e095833c86eb0eb41ba5219875a1bb41ba52178c0e025c13f52158eb219f438542b987620ae2100c1dd0b9e0802909c2b5242318cc31785b4a41f0774124833b044548361188e70a4171d6c3855209875a19843328376a40f0eb4330866506e148160ec808704cd480e0ee829f23e948062e183c69013215440451ff8ba2014c0ff51fd8b9e1a828fdd181022547e642a878ea3ef012c0fd51f5809608028f9c71d23e3134435147918ffa1e4276cc05303f93b4676884b709563b52768ced109623b628a3c5e7228d47be086817ca3db159c3b184650afd45962e09164a3d745a43d151e98fa21e1a8f3d1c90eca1d528f2c3bf0aea15cc1f451e383a6471a8f0c08704c91f4644e87d0a3bf077402781fea3bb0b144c851db8b92171487e51d99f5e17047d851d78202128a194c3a9065147561df8067019e0fa2172c031229a0b9419d51d3809607f28e8c03102c207023e2c8ad0f89473e2b3857f02f6473642c91cb914a1e528e4c6e90dce16d28e3c0c301c947162ff863683fb07740fe421f83be087a8a3c1df228d112e2ba80cf0895217e430885ea38701248ba8030a3831b940af835ea37f18943aa51bd8ae20eb437b8754a37719bc08082eca353165c8d48618a37316fc0f751b7812616a42d385a3050205a401851b58c56193a8d9c6ed0ea946c63b3871ea35f46643d34877848207b23bbc77710ee18528d6c23b050a07b28d5c59f0b320f928d4c873113a21928d3c701096e1a328d2c63f234717e430a51a1816a060c0c481c0a33f0da40e0519d8f5e21ca8cdc8052333224443b51978316037c05a5195847607b23bcc77911161a328c9c6c7026e0cea8c8c5a10b3a0d8c177481190222274400518f8c8218528c6c811113a1e8a8c5c5c7007a12e41e351898cda1bdc1775187896203b408a51858b920c640f85183838a068c2be879d115a215a8c0c7a90f1b21fc3c6517f88d645f6314864ea2f718ac15c51798dd6148230dc08d0169185e2d0859f030606243dc458d8c36163430b4653828a04e40e0464d8c9a1cec32951778bf218628bac0f301e207028b9c1dd049207ea8b8c7d1113a2212225c635089545be1d882b68e5315d431a844e8e4f1c9c39b8728a287078c8a151618012000c8b0515b8aea112a3dcd14b03811e063c087b88f77456c3dd516d913a2042003c00700021764104516b88523f1a8b4c89d0f75459e00380030bf609928b2c7030c3121be09681c090631de441847758eea21ba406c7751019458e2e89154a2c317e4204515f902a224441747b18f62227c3e947c18efa1f028aec81122b722744394819913e1ec2159c3b105651df63be88188f7b1ec444f87bca2b3135c8ab47af913a1eba8abc3bd079d1f563ea87bf91221efa8aac1dd0401454e07b84c30241454642e878591021e128a7c131026a00c28a6c133025e00c28a5c129024e00c28a4c6eb02ce14828a3c06d04411aa607a82ec8d471aa42ce86a28687451c5a7834314dd451e1a2834914ad45160ef82ab04f1450e07a866505d945062dd86cd0d0944f689e914120860bfc84e514186160bcc833513da09a41cc17c90cc83db07540f6513983be16941718222a26f44e489b913d1f4a0bd4829513f8e7e1cdc1378374a27344e418582f3060e3e1a89ec2f9061e3dea89dc93b11860b1c47f5137a26e44e689c82ff062a3de289ccf9505f6412289bcf89207e0c0c83c51358e7e1cf4899c06500d20702898c0490241) (ReplayFast.packedGroup 6 0x10d49b1c82310b94d8619b86c105dd4d7e07a82e8a6bb4a2c9add21b0e152c1605d80b9160948b63ae922ca6b349bc15c535787860f0428f5355819e0ae28f0c129024e02bc8f053538d6a0ca29a8c44b242e49929a7c41702de148a9a4c40f26914b9e9738820a69b049435a9200a69705ac0e053498e6e1cec29193478362456a9a2c683021a3d3a9a1c7390e764cca9a0c8a902fd1fce3cc87f2a573056c37192b902fd4cfe024861aa67b012405a47958a721e5299dc26b22dd4ce63209124a66f06c42915331841a0ad4159874926614cd620e8524a667083415c9331836e0cf2997c5e700da0f9a996c26924cb033c932532b88a21932994c27106e94c9e0d880e4a64b181c8ad52a58dd64a92991c4df22ad4c862cd85ab0d49474e2e791d2a63f166c13e531d84de4c4a98dc84710b115663b48558a6331d9c8da53178e864b0298ac21926270b8401852ef82b64bba988c16102c600c2977c38525dd4c3e03b8030a61b059490c530b8e721d0439253098ece192a983c7690dda1c92982c623086919a63348754a607013c1005301809e455297fc7750f494bf630282808deb1bd41ba52fb8dd6150c39252cb870a4b2a97cc74905754bde29c875d0afd4bd613487370e760dd40d892c0a5e71d0c1ba52f182b64bbe3718360a5db17348ab486f8ae621ba975c76f24254ba608d811700614b9e41e84e8a5cb1da42aa928ea5c711d432652e185660ae4317827ea5531bac95452df836245e296ec7ad10154b6e0db8156a5b311c48da52b18ece4ac296bd14d06794b5605e8436a5a71bdc29252d1a57e13d2967c3d3259b1ad409284e8a597056c29c92c9838a4a62963c12b06754b16238864ca52b187c94a52c38de205a41738376a58309a48b752bfa3760dda95ec8450f254aee0b88522a5731c34454c79b11514ade0af8516a56b0b8419b52b380c2087a916d22d0afd4ac62388555255f07442c44559839a15642c452ad8aaa1622909c1cd24254aae0b38522a553122c28e52a78c3e10d2952c40f0a454a8e8d78618a54305c437b8522a53f030c8b7529d808a07fa94dc69d0e3d4a668e6817ea52f030c9395295817610d2949c6eb0a454a4630f83d3086d4a3e0e984730b114a3602f8082a4ef0574370847d0a2949ce315916ea4cb18d48b7525f903a10da921c29f23ed48de4188806a45b1c3490dc88310b1484e2ab85888f871f0c3d0520f90ce215a02fc05d00be07023bdc77b0f3d48060d18868a3c3027c01851dd808a07ea8e7c62b05691fd63fa8862a37f1fb41af51b9820219bc17751ad802a008409051a783be490a8d0c3b124e5465e02491a0a30b483c10f42e5875e0b928c1c5672305185e0248616856f077c15b48b3875e486a458c3b1242522be0ef9236915b07148e748ab83be49da2bec7610af922962e091a6914715c4932489f8ad2497a44ec6e9237d22661d8922c91230b3c8ee488b876a4802440c5fd23c1218601d918490ab07548dc48498082465a3ffc5bf235907a60ea81e884c70764131426783b2099a132c1d904c910361dc840c8aff159c2bf432b87520caa105c1d70415081e0eb82068413075c104440987721022193c3a9064d0aa61d582a883df07540f741eb83aa07aa0f8c1d503e10b7e0ed82de878f0ed41e34485877612121ecc3b707b112061dd848089130eec24444838776120a28bc5690a2d10d62b684348f3b1ffc3ce47f58ffe1fd23f3c7ff0fcd068e43081a28f3321843cc482590c220923fec8611091004e3fe80128ff71ff43fd47ad8ffa1eb23ecc7fd0fb11dee42a877a90a72154429483390aa20ca411c8811045197644c865c906f226441b47dd91321f7241ec8991079220e45288a2908f229442347ef914a1fba433c8ad10cd1dfe456877e908b22b44224839915a20e240ec8ad10391fb645687ec8fc322b43f0487f90fe222a428c87f10a11fe643f87f88fd721fc3f5484f9122213a40ac89110291f3e44887ce904f227c41347e9913e1fa23e6c89f0f99219644e88648ee722743b9482b913a20aa39ac8b30e6921ae457873490d322c439a486791561cd232ec8830cb9165e433859690cb21942cb47a190d6165a3cfc8690b2d068e3cf81a28f3b1e840d1477f8f3a068a009c77f00251dee3bd80128ee71dcc0094795838a159c2bf8859114a1e540ad817d11461b8c3858857115a1fb4182835e86bb0e9c1ae435f874e0d7a1b0c3a706c114562b4851489cf15ac27344e98ad613a221bc56d086d101e1dc840688170ee4205440587721012243c3bb090d4a2e2b3857c8af3159c2bc457b8ace15ea92dc3ad24b50f3e1de83cea2f315c48bc52358e8648d2919c1df246548e61e19238a3eb07748fa51f783ba47da8f6c1c723d948162fe9204a3af19bc8eb518b876a462a8d5c063235546260f19188a3830e9c8e0517b876245ea8a4c54f229145ce0279172856b0ec415a42bb87620aea0ffc1dd03fd07ee0ee81fa889f15d4227427983c209e213ec1e104f909ee0f0827a8a3b15c428e441987821062354c1e30d5111262ba8448888f15d4223444d8aea113219cc3af06710cf61d7833c867f0ebc19f449b8786126a1bbc3ad06ed0dc61d6837086df0eb41b7422183be088210ec1df0439088e0ef822284ff078413f514581224512174c1e305d10bb60f182ec8947)) (q (ReplayFast.packedGroup 6 0x20241e34cd78c8229b2343c7a910fe1a1a666c42d032933261d683af020219bc1784c87875a0ec49f64c4980a617448ab4b19822649e4345408596320a0c9f780850006338c64383ad075e0a6c14f8cfb1992335c2fd8ce718924d7c666835b04ce45a44398cec963302140198ce3190e0eb41d783b122aa166c2ce85cf0ba209ec1758cfb19ba3324666803d163231240c6839c810b02146248cf719ae339c9f7ccfb0ea21cfc32593ee99ef338c6438cf70e8e0eb439f829f24060e742e793e383261c7a680c1b90356055a67bcce3190e0eb414f839e99db16e48c74ce7875a0ebc18b82fd1a023334195c66505d5021667d80851a020ebc1d6935f199a1d1c39f8ce706560eb46718c87053e0e72195c085075e0eb49af8ccd19c6321c02787470e7e0ec419591550b3609ec67d8cc91632064438f839e865733ec1d783ad26be33340428ced19920cac6718c8703ea480c58ccd010e8e0eb439f8cd70e420bfc381835b163133b66808ce3190e1d1c39f829919f6339e3908cd705fe2fee3818b28810b338c643804f0b9e455404280b317f5021667d8ce3190e173c25284df19ba222c40091690fa2480c0424bfb86562fec1aa8cd3829609625fdcce3190e013c09080270b9e45541d783ad26be33341d886a30d4a16ac1408cc919a6052c5fd4cd399c6321c67d8747075a1d4439f829f0156335c392835b085633b4327864501ae2682042ccd719c6321c02785cf22aa0a0c1d783ad26be333414d8cc906b617ec902826719ce003c04293e319a633dc3838b6499a7338c64385cf075e0eb49af8ccd09ba1a9c32a8cd2a7c71d1c39f84250e494f3637d86a699a7338c64385cf06560eb41d886a30d4e0d542d58cd305020bcc66493c986b60b7a671d3c9199a338c1808c4905ea4f329edc0512645338e9f18ce327b633729f8c18f22614fbe3208b2499c70cac0f28ce304a94fb60468278a79f17b45934ce399c612949e753e78f4a1dd43d391990b7e0a4c32093e6a79f4f8c1958225029231249e7803b27d7044c8c08854a7d319040f587a70f4a46643ba93e78c2a16462c885f499c74f8c195822502aa2fec01b88550f5647e46718d010b9a33ce026915699c70cac1aa815517f6053462493cf022612dc2588cf719e6338c285858327cd338e27583f519c54f9e1fe8ceca7cb00ec9e153e386560794129522789d6489a9e8c5cd09aa0f3a9e5c0432647173499153c9865608941d683af05d60ba48dd935f0cca039c6798c491a0212c418c803b0b924f0e8fd81ee8f1f21fc3d4432b8f1e321c9e483af06562c3a3c7c32b075e4f2c9f08ccd23fe33741958d0127a231249e7803d09724f0c32c82dd0f1e1f5a9f0c3ad075e4f7617582e927a7167400c81fea7874f0c1828ccca7a334041d683af26be4f4c66682f919a64f441ab53d980a2455a9e5d3cb161d4f562e683cea79f0eb41d780e701d60ba4666432ba7ba0d049ec8c8727aa4f3c0aa850117f609041fa8a4d0d6a0494195928109d14f7e3319238a7bb4f3c66993d9190e08fc52353d9a7aa06e40d593d92512173c0ff80450dae055a9ecd1ff19ba4f649edc15507f62fea9ecd3d527af1cfc3a686daa7ab4f3c1d78b2706ae334c1a38a46a7a734041d793d1164e0d5c3668cd2a7a31cfc3a6814d0db54f3e9e18ccd2792321c9e58d01060a0be462493cd829a334a9e4d3c3199a0ebc17a830319a64f2468053cba78633341d7928918920bdc66993c98dae0d5a9e3c045278b173c0ff53c3875a0ebc17582e926be16743328019189207fc6808319190d4f061d783b1277f018410d53bd874e1b8c43353bb8b4a0f9424b53b983c2077c15a4497892e13d29dbc76b0c9519a63368668864f1acc16c8345064d1c36371870ca76b3c4c84e83191f1d4cee018926f267507a601d81e8a767070c0bf53b18ede074c23b8588a75f1a5434e9210a6cb45bc15c826d042216d2982c0bd26094d6e39c87490c9520fe29586e10eba071497b838b26b5208e0e380bb26ca1602397c0bb107e20e44118857086e1cbc9cd53ad82e21bdc290535d8eba4d729d5c0bf018200c2987c07d261d4ea60e892ad8ed24ab29d3c15b0dc60d7a9d2c39724314e8e2aa876927430e5c392539f8d8a0cfa9cec75d0a5615fa89ac73b226a0ae29cdc1c708c21602195c6b5024a0caa978c38d04be4bc29ccc38d070a2aa29cbc53902fd4e563d687a094f314e453c521ba4361c3a95cc38525714e4e122823b1cad470e04681e123854e46299853117854a660e2815d0a5a4a649454361838a0d824f9c6b12716226c42f88410b02066427349ed93da2b4c29689f293db14ac29c89eca71f4b1c110538d826e13d2916c6e124594e2e35886ce81f703fc07d81c0a7130eb40b281c0a70f05941ba53858a0a455a20ac167082a148a992c7370c9d2f7613e862d26492ec65ee845317614e0e31a80cf08994d4e0929352a7034d7c89b530d87324c3295bc6e5256d4dfe33286a48fe7057429891ee86c3056c372852d06c21fcc0bf47e5824a1ad40d187e506514df6065821905714dee08c811f00614de602080b4a6db4db40b582e8a6ef015c10553558c6a4d529bac2b3036e0cfa9b6d1bb26da0baa9b9c59d24054dc6302827ea6df1b84386536d8cda14829b5c12f066d4da6159827322994d9e170926ea6cb) (q (ReplayFast.packedGroup 6 0x30f61d685ab07620a046458cc31886002464b8317054a384261bc009075a0ebc1d88cc91a860ba417593e1004e16ac2ce8281186e34fc6408d2d2406367c1528e0b1afe093c1fd8c3c9c170ec46f5c30915c530de1d683af05d616749018cc91a8630dc1d783ad05d616742d583b105d2009c1408deb1c161d1c39f87211c422fec6854e2180120a941888e1187622b8a705c0090e8e1cfc1d88c4d24061c8462d830b1c1537ae1d683af05d20bac2ce85ab0762009c1408c371a86332400487470ea21cfc6f58c4d24061c8462d864b0e060a943208b0c9bd70eb41d782e905d616742d583b1004e0a049f08c371a8600243a3873f1bd6343c90187211c0a360a705c703054a2b9a6f5d2031bd5381615283170e062b9a6f5c7470e7e1c845fd8d59049e30461fd8c1097f70c5c5fd4c379a8638c46648dc118f630dc6bc83111bd537fe14d8c869bd700241d683af07620bac2d58c231bd6349a61bd3e1049e0fec61b4deb854a2b8a6f0cde10b8e17046e04de1875a0ebc69f85c3065638c2042c2d7010a172c2e494109ba717ec30a4dcd878e466c30a4db5870a2d0a6d1c8092315357660581ec9a870eb41d7832a9a7f0b5ca084cc9875a0ebc9af4cad844e07ba638c2a505a1308e1d683b1281d02161d683af26be02123ffc6cd0d1502160428cc9075a0ebc3ff8c71184612b46564c23984634561fd8bee98470eb41d78c23195b0cac6404c23999231c432b8c2302aa50f2611c03f001208b442a87a910fe1a2c366815518a91ffe042803f001208b43ff88550f5620248c5803f001208b442a8cc9075a0ebc611832b1c41308e3d58809182f12bc1e347ff810a00fc66483ad075e0ec418c82e905d6009c2d58665050234b471084af0ffe302e66e87aa810b0b5c1d683af010a4d7ca08831918bd02166648db5077600242ec822d03ae0eb41d783b105d24d7c175802718be19542d5803b0502215468787a310ca17ec6e04009810a5054004808527ea34fc60583ed1a71302e68a8009195a305c60585bf1846106c0f68d511a861dde3d386410bf21dda68acc170012302c01f84291a71305e004808527ea305ca0a8d3e994707ac60ed1af0c29305e1f88085001250546a34009981616fc0ea8009182e308c0268429084610b460e83b70bae32b40f687a30f4e466465183f11bd638142fc917710ca1c0432d8e111bfe173426491569947307460b84291945307660b84230852308c0048c0b0b7e02149fa8de11ba6373431f85f90c2a21f43d681ed044a09049e08c1c995b08ec6054c178012302c2df80851a2a35746d18c17278208940f687a7233232b26d1c08527ea368a6aecd150012302c2df8d5d232a302c2df808527ea1e9c8cc83f707da374c20f943b231d357604293f507da378268acc0b010a4fd414193ed1aba0a141f68d149abb0214a188c0a80130024611cc0b05265102004cd5d010a302c2df8c232782089400481ea9847302c01b803f010a4fd46114d5d981600dc01f803303ca0bd41818d5d27fa305c9918c3c9abb302c04294171aba50bc9e58d7e8013302c01f87a723320024656cc0b0b7e37048c785fb0bf250b2004cc0b010a00dc01f93f50e8e06cc2148423085a148c0048c2398463072004ccad010a4fd41d783b100c2088c2d280090bf237341f88dea995b02149fa8de119470fc470540098f4e46643d18085181600dca06803b001216fc0ea88650cb2196c8c78c7b1c62386c26692389853142423c4c23810a4fd4a2383f507e210a46144c0b810a510c6058cbd284e0214a118751037a1cfc0d584290c92382c0728c370c8e035c4d64c0ba88a510c04293f5037a06ac61194231816039421494469847510c04293f51946327421483f11959302e3a8873f0c960214a118641181626b42fd85f9285a10a42118deb01ae308a605c04b010a0924a1187510e7e192c11293f50b7219044d6944d0c2a21d43ba94270ba210a46058dd301ae3072a26c3b128970afc57f544989aa455a605c5b90bae455c60586410be9302e1fa84d518155116042944527ea328c9e083f517e949ee0ef927aa88f305c6d1c3f51b45511604281df07620ebc93d5443810a4fd4a21942307da328aa21c08527ea5092a20c08505064fb41428d26a85f5054a178c55060234c2a17c30d285d4ff601d93fd17dd50fe331921ca87b0c3c18c8c5499f71c1c67d543b8bf23732a1cc5c3197950de01f803917e950d62d58280a8671c1c1c9543185060a149f68d0ea85f0bd4a0a8c50a85b343ca048da8a8570c3c0f754298bfa1f0c9025427a7ea368ca1183f5182d50961f683fb18394fb61d683af076209ec9f68278a847092c9e05421858e2bda605cc3d0d9a302aa0fc6db283b1b34593541b8b561a82a0cc66301ee133490e5417849a4f0297fd2ff0be950561d683af0762504e17582e90b4a00841115411875a0ebc6e3832b1a71503e0468280a81b4fd41d783b10baa175c11180611839502e2d18222a8130eb41d894078c0e025c14054058f1e2292a01c5fb10c950062fe8408a7ff09248ef53fd806e00d462153eb81d60c049f553fb90661eaa9fcc65b10c94fde3a381b3097e133c29053f5875e0ec49f9c5e700da088a9f7c03b061a4faa9f6c5a3003e088a67dc5c503e246bc8bb4cf789d6339e03183e699c7021c2fe840a99bb) (ReplayFast.packedGroup 6 0x102c001888aa81b0a7c6e65409898635329fec59b04fd479603191e4a7eb17e42878404a7c712fc2b9857127c3127491893cd80324f2e2ce9156a71b173426a83cf27b64dde91f93238dae4962975c5730aea350a3bcc779100d49e60a692398db6496291bc1bb0ae61d2c2ba927107c20cf48fdc5a505d947ce2658d4ca3d312fc1e751b3811e10628cac5ab09451e263c4880a943315bc2b88a19177a14b45e14e5586ee0e82718c7031541389e2b885751c43025c30384189c371c742b14e118cca0bba6fcc01f016937868a183729b9b173c8fa4dc786c60e7a6d1c5730ae235226ccc5730ae215d41f083e30b46364600f84189abb00fc6ae4d8ba4f21a325e6c5730ae214ac29a8bb4977315cc2b88bb90a522f326bfc74f0e7a192a0ccc1990b0135e615282089acf03dc251487190fe21c26a6c5730ae235326a8c6632461353607b849c9a930f0c8eb4d47863207ba6a1c06307c51c3e3ae870e942728642958a129a5b1bdc0b883749a4f17e4690c5c31b99346623892ea9a2b077c0ee82528afb159c29a867b0afa342e92886ce9a0b1d9c8d94cdd869e0cf2664c0eb0cb20c1408991e905bd330e07d84c1243932f61ac827e9973016c1044cb399660c0c1828e36996738f418c8e54995b47e40884c978e921922648c6eb0a39322e2d282208b2316443094c7b82a6317e0a081c098b7059c2924c37865a0882605c5d926ed2c4619682ec95cf1b1c9c6438f84de05b41b742d384120b4c3e787b2845f48dc1e34207807e172c1e34205845e0214102820715ce0e3c58882fb0602316a1c7c5cb007e12946288d3506260e3a573c207040a08bc04284a517ea2b9c588c5cb007e12941c74ae795ce31ec1808d5095cf172c01f83c710161eb45738c4d051a2c42573c30115ce34123bbc4a50225081e102822f010a34e462f83010076081c3bb85c51b81081e69c8c5f01d60c0401d84a523f5081610282071816317a611c5c90cb207bc16e87d10f45302e11780851a720c041d88ae317ea2c5668782a50011081e102822f010a081a1c7c009181632b216dc6d723e5081e58a820718a212d425c8d4d071e3552103cb1518460b6c00485d9045a172c01f8c3718aa0c9417a81ef0f461ebc1528206986f055468a42db801208b42e5803f060203ac25a84b903de1eac8fc82db02ea043a16dc009045a172c01f81ef0f4e46643d187af22d21eb41da83ad073a00242ec81d7050630dc71885fb054a1e8413182db040d30de1d6838f0742389c37d8c4298472fd462684b5097234841c78d2c962b2fd458a8c4d17ea34141808b1c97eb0a746434b1595ce31ec6a885cb007e0c04605828503e108a607782289623172c01f87d700112b9e14685cb007e00241e3880b0f5a1f5e11681ec871f0eb40c9871d074108a632d8486840b08bc04282051a6a360c62d803f0b960c043bb87ab101236644458d99007e172c69a8c5b06021ddc3d39199095e12e46c88d9f0cc608a46859409190e308c6c582830b364f348bb422998b6366401f85cb1a6a0c043bb87a322d200240eb828d0452362c1528880845312d42128d94840b08bc042822918be021469c82fb00120eb41d882051622343a102c0eb00760beca048c231b5237042fb859b0b560ee42e287770f461eb43e882050df60e3a102c00903ae0ec43538dc70cb21c0c3d082dd040a2b9a1c7c03b05f6171414b87770f521e9c3fc9199071e343c3eb8c22871f0d6c1c747e9801e0b7a3bbccad00110a2e60581f084530eb4114828b18a20bec58a835b186d0a2e1898b1c84531ddc1148d3102aa0fec602422998a212e46aa84af096a353418985cb007e002411481ef0f4e1e948cc87750fd20a2c5fa86fb1aa2310e2fd861897eb002435186cb1aa217642fa863f0856351a3f4cd551a92198c6828c871846354414185f70b361fa4353477780120ebc17d8bf5186e12bc25c84b50eee0c9458747778b9600fc6458c43052e1ddc0f84c439c6235e470d8d270cc61b5c6218c229917322ca048c231bf2359c2cd85ab191b1b5c3524c8b9a42109468c4c438b361a9261ec6d70d4530de2e5803f189a321c611828318f617dc2cd85ab03e21e9c8cc91650c324f346404bf585f600241d683b1162108be0428c9d045e32440aa83fb17e92c461ad82a515c12b7e16f87d90f411fa637d86188f131e44089422f875a08bc3f48adf0f1232cc2578c43031a0e823c4cadf0fd20eb43c483a1032632e256fcadf19191fa664687e915bf325c1798009064a0ebc58747e9991a1fa46598009064a0eb41d783b10f1232e438e819319860e7417c829d15bd1e2625a8c4300921e223f4c4ad094e330c38e8cb88faf17dc30c4789831a454a117d439045d0d2e2878486845f32341178c430696002419283ad075e0ec41798c97031a0e7414e8c8b054a2ba21a5cc4300120c943c480ef1966130c1a547899886002419287890fae330c26c834a8faf002419286590fad1e260a5943686970ebc588422f991a0024192822f05ee00f407581130f121fa41a54adf99160a9456f47d785ba33743eb4085810a378461b8c9d075a0ebc1d882e926be0bac0138c430b5619941408cc3191630f46a183a1073e064c6648cb90e0232f26a1ccc3193a310c3a383ad0e7e1bec6648d3fa7c60e72664c283197a17ec6d1887b0c31)))) (q (q (ReplayFast.packedGroup 6 0x84176544f8e9e06fc6728d89065a0bb4175802106c645bc111434d8ae615d41a653e1a7c20feca2753e180e2175c2ec85d519aa4f8451a9449288213546258c7f8066175c57785971a4a0bd41838d4118fe3622a24c033061e0c449ff53e1a886175466a80330bae1764a24944109aa1b5c2e686a50cca350418093e0a89300cc2eb85d906324f86a398d248067175c2ec803302aa2ffca2185d70bb251bca209449289e162c2b98571006a51e469294550f5647e4a3d93e10fd551ee07684b1022551e62ec85d700665124a2785d519aa51cea318ce4a8df5124a27803309aa4c8aa31c24923fd515612081eea893175c2ec803307f605545ff5443829a165a3c7c78f03dd4ffe5778d24a43f4bac6729185849a018461b4cf58d320e9266dc03b022533466c4927119b50d366a0927119a100ce0198c4b06991fae2b9857519ea49c46ed434da43e17642eb8a3500662ffc12391850b161d1439e8aef0b2e349407a914309b2012401b8323024207bc0c6818f0f521fac1a686cb0e4a1a8a90fc5d90bae28d439e874b2367507ca204c4b820a48fa2c9c23f03dd00ce8c28da30bae4bac6ed814b189646cc01980ed0bb228d42c581130f1a47e4403888d0b26510490f923989aa48e22c9c58b0b261ffa91cc73d0e964f5491c51b38bae176425284af0962513c9ea9440806700cc01d8d24806700cc2ec85d725d633940308aef049600f4a278ed90156020a8c2c5d90bae17540dd874b0676461462593ff19ca46cc01d80351a4a3084a01c24b24654ffe2ea8cd4a36746148d9521f878e513a8d9cc4b03761d2c19d85d70bb2175439e923f25d633946a09233044a092c69293eb094a496436d8d5127aa376c257944ea30b17642eb85d502962ffc66a83fb07fa4614a274bff8ae615d4610927117fd46162148dd699ab15cc2ba83e0946b15cc2ba8d6524e23352519c56f0ae228cc51a852d13ad365e12692329a4b15cc2ba945499ff023413e4c7f81ea31e60c6913098df31bc17a83071a6d31be6ad82fb1a652eae5ce8535175531ae2668d4c8b2f165c63f4c4f865a0baa2cbc59718d6107c2118d248b2f365c6428cff189e2bbc62385bf03aa312c1dc85972332514c631842d085231e463787010c7e18426cbd4531b2e17346314e2b8ae215d48d94c4f8bf217ec6358e27189d365ea298c631a9f0134a244aef898e2bbc216842b1a4b515c6314cff8ae615c432b865918ea352462948718d1621c42fa44c795de05342159457098d2ec62699258898f1d3c39e842b0c9210b467f856f0e9615d46e2944f1ac236cc31f84c70db6372c3668bb0898f10b42638db90776063c2b785712606137470d829b0ac6361c689946f0df6487a67fc5b90b7a10b46e24b0b837e06b40724b098bf22192578c1d90b72500a577c7450e7a2bbc38f940d0e492bbea39874f0e8a06fc39e856f036a15c4584918528c6510c14d864b22de0dd4a3c947b0b9e50bc9ff8b0b1c5633fc6ce8d2b1aa60a941ad8aef0a562bc2585c1b50e8a0dd40df874f22de2c2c6a78d971a4a33e4320835b054a2bca585c1bf0e9e45bc2b785710e0e336c5858d0ca887013c100947e96170a943208b070a562c2a8c2c74b0e7a510ca3e86db0b9e052c8c25443809e0804a21947ea8fb0a7ca3c947d28f551fea3c947b9c6a51ec7175185a30a013c12c9479251207f471a8e2f053e51ee3838da0a30b51ec3a793030b9e1d4c0df81bb0e96136435385a50cca0a6c8b79185004202cc898547d89b21a8aa3dd4791c6a38bc38394631b4151e6a3c87010e0a518c6ce54799c561c0c6cb9463853e510e0c683a4a2e70bb41bb4b09a8e61d3c39e864b161247cc8b994711c5547ce2b88b8ea2e70a0c2b9857122e6190432394431c1e0a7c14d841f1b3a34ac6fb947703b20ee41e191d723e6359c6a98dc50caa0d6c2de9428a2e715bc5ef94630a5204745e24b098e9e1cf4325804f0e96080458486db1732190471a8d7d0d9a2e6a584c04f22e64c040fd859b0b3a17441278d67161236fc61ac3fb1869518ea318a26961306fc3a782b90ae215d458491b328e251de6fb850f1c3d2c265698bdb05822c22a39cc7918fe51cc64287010e8a1cf438f8c7f0e9e1cf43259470a8eb519451354739b9a31e463f874f0e8a1cf414f8c5d0e4a192c38394718c822e62262c4c51aa151be2638745036a36e432b865b1b9634f470d8375285d51b626b85d1009e455aa35c67f178951a611291fea8cf195c34554438ae615d42ec85d728852e7e23e8b9ea8c351844f85453a8a60fb4633546597b6518e2968bdea8c315bc2b88ad50a5a2b428c7c5fb231d517e3668ab6a8bb176402b8235041121de2df8876a8b716fc0f64e1b832215bc2b884dd1c3551660a68c92a8af0fec1f683f71bae4bac61644c7898e3532a2ac5d90bae32266449271194d514e2b9857507f60f8c0318bf2989715cc2ba85d90bae312c9388c66a7c312fc9f054518032455aa27c5730aea17642eb944599c249c46d3544399fe49c46f254418ae615d468192711bd1359e2b985711acd50f661a943ba5d6377a93cc73d0e9649e2a1cc1551ac150de2e693d8a6ef17341e79376a863143c114542f8cca50b607a82eea84f0cb48a154238b9e505e02291549b17195c6c591869023204444554118bf220bc4188815100e) (q (ReplayFast.packedGroup 6 0x4dda675c23f048e32849e88bf899cb0c340f74ce18b9e09240ff45f790ca17dc7154c8d8ec24a62644ca35048a08ec607947319252cd61258082946b0d3451a8429069a0fc46784a3587da33823a9c1d510c247ac440449d8ea606fc18c8313061a0c0424e8d031b4236046ab8061049a0cb461b85a52471127618693d1287110061a68401146a127459a8313061a32246b08155184532262528d51096a12bc70c8d9305b635d259ac401069a2cd4635c3ed18470fd460d4b35869a0fb42528a35007616fc200856f0ae605546b0823f03de2cd49f38dc4893b28d401d8401094a0d342b9857117fe33846e58319096236e41e191d7093a48c469e80e70b4a0fd460d8c6b1b2e0c8c11d8c2298d7372c39e874b0db650746b04bff87da0d3259ac6cb0a1528d62008a35166a2ffc65084b9198d2ffe25281050ae615c45ff8c890972491c6358d02991312942b9857119c236e4635c249093a4f4c9184c4b8b3a07fa5ffc4a5020a06ec2b9874b0ae2312c6708bff1b71312e2528105037615cc3a585710972491c6818bff8786475c918923f06761694a014b35946a1004252834d1aa20fb46dc4a35880212bc2588ca119c2372c2e79473189609243f5c04b03fd169e2e78c8c88031004252859d2462173421685a6880312941e784a5069a15cc2b88401020a12941fa8c3109624ddc62045a78b4e38bc2588e188b4f12dc2558e248803514424e434d98d628d425f87eb099e0ef464494411a2e12942008bff069a1ddc5778035020a47fc2d38249247d169e02985d1166a339467c85a71b321e1c675882b0695322651a84d518d5169e59a811102ee455414f85a698d70d343bb8c49146b377c20083fb17fd1dde2b9857519110d363bb834d288231ac3f5840117fe00dc12085bf24f2165c59a831909624f0a3bbc34d288210045ff8037048216fc25283fb1bbe135c2cb8b3506324f0a1a6c40117fe09041a685971a4a079426c814d146a096c6eb8a4a869b31ac3f58105069a129425793771bbd0d362008bff006e09043bb93eb06991dde2008bff04822cd49f78a350cca1b5c01b85bf0ae615d49e183130eee49c4a27859907f61a9426a8dde8eef10043bb8bfe98d710045ff8037048215cc2b883c323ae0d3490f94411aa231ac25293eb0b2d487e2b985710786475c1a6921f272a129425c849d24624f346ef539588022ffc120803727d5487ea048596a3030e643914ddf8ae615d4a224dd780920c1c17a85a7069a06346e8c0f5024134962008bff0ae615d469292711ba20fec6d34dd18b2e12946a687eb0aea15cc6929271286e510425484ad1bbe10b46d34d258b2e129493c8597009210045ff8d2507f63382692c4a525d933461f1801522ad2ce62608d50966b03b40758d250fd619bc1a647778ade15cc1fd850b09aa33822d3c5730aea334223fd18119b5100697584011bae038497584011bae15bc2ba8d7f08f1100697593ff1b12191c39e84510e9e194467285a70eee168c0199473194e16fc11d82911c56374420085970626487a200c3b903aa15cc2b8857518d61faca0f8b2d166a2ce40f5840108fe4e52a0fc2fb060e0d34a138a34a7ff4bac323873d08a21d3c3288ce50b4e1ddc2d1857128e6329c11d93ff0b2e31ac70d8e2b0fd6377c6e8850f14fe2ce410a824d228628d417a834ca7ff4bac2d38ce528e6329c39e84510e9e194403087770b4a1d4c0df921f06020c341a68a35065a093491cc2eb06c60ada90fc6470ade15d45968d6788a62cf2087c7ab23f2043a692c5730ae2039c07684a30fd532f60c6933c8b4f1ddc2d394411a2e4bac65e4d178ae615c432b86590fd6475c1a64cbd9a4a329c0ea8ce500c251042dd87770b52169c2d285a3006648e49ff85970476010c6b3921f1c561fac6e883bb10ca17f468b808d0062039c07a8cbd06994ffe6928ca728821cf43a5831902aa507c51a52398b761e8c91c803b063207bc11f815514694f862f9868aa47322143d18ce50b761ddc2d285990b2e08ec021921f03de00fc6d38149146a1b3434584a522ad487e181830f069a28d419686a89a4b33943bb859904964a723bbc73d0e9647946728777069a487c51a8d25194e2bbca3994410db64616188941c9a4b1ddc1a6921f146a47946728d25230a0c3c1838597288236248d9c0f5031a13648984d258eee0d3490f8a3523ca1cf43a58d251b4e48e48d94d258eee0d3490f8a35047e16fc01f81ef0f56202401f85bf0eee0d346d187eb078e12bc0a5945298ff12c43454777a3ca339403080330e9e06fc0dd874b05ae055451a833b0442088c112824b194e45bc2df82f518fe51049f080eb007607bc3d187ab23f21ddc3f5865b197b389c6e883b903b60234692829d0fa2076c43282df0bee32f29f0cce50496329c2df822503b600cc2cb8c6b011a1fac32d8d25031a0a7404093789a4b389c6e883b91b120a440f587a310ca17e46f24c7f946a1cf43a58673283d1dde3bb8d508bab2a0c2298a74806717542ec85d727c22ffc8f280330b2e31fc1a693ff029228d263fc5d50bb2175c9f08bff23ca00cc2cb921f146a512463f84d9288100ce2ec85d727c22ffc01985d519ca4614692824b253a51cc2ce944106220c5c1828a35289e0d328c2c301061a0d348c28a34a8e7092c9e353ff80660bd417b93fea8df) (ReplayFast.packedGroup 6 0x39b237fd49321691bf611283410b6e1d0c39d861d085610a420f87252932190447b88f315b628ec64a8c991f423e5c7cd87010dfa1bfc2fc8ced10e621d43ba83fb1cb209347b085d9289a219251dc2250b36173c124824f273228ec2ec8057233a5244046827d054608243d9919907f633b42fc90aca33b176415285fb041246746765499a16a3e8c127949387f63aba4ebd49313ad525e21d91aa9587166c2cc8ac2a927166c3a1873b0856107c39291f7292a0a541438f75011a09f41568f670462330ca4954958e861cec3928fa11f4619041448f6d011a487c13e82ad1ec208c46618a8913ca14cc95d8a7ea92729c41c689dca92340743809020a91f17b451c548d809e07eaa45cedb0e0a3b5a7f5cfaf1f0b0fec7324aa98b3616647328061256630dc1568aa91f0a3dd41ad8aa699f303ac67c49d78e861cec215872513ae3fac8fb948b0c8228dc56d82310e0e3d92a45cf67046228ba7f5d1f71f463d843208231146d28ee7f687011fe1275e3a1873b08561c942ce859b0b323fac4eb8aa9145b0cb4a378c3693af2ad42f88cc3147628b41c289d69fd751547f553999d621c047564feba3ee3e8a30bc6171fd6522c14a9398a9174e64a2ac641156951362fa86ad10ce224c3675447a1e20fec76753999f8e174412790ef07f63b327f5cf9d0ba2093c85783fb1d512b0e156821f003e09f2554c74306e20dcc15689f1812609f230bc9f10c2e2aa4561829523ee3e72554c9f1155228dc3208ac3a3ee3f1a554c2311ffe3d8c7f586410b9e2b6c381900093e31d0c39d87210e4a4a4434b85cf0a4e15842aa854b1f8e3e74320829513e22b445618ad9153e2b540ae8761021a22b230bc59b0b32185c10f863725660194036844908463aca30bc5990e861d3c39d82ad0562185c1b88375270e0cb461b81a5011622bc00a80e50169185e156901b288e091430b804b0082398230bc2ad2036511c1228617289a2aa432081fb1f8d2aa64f8939915b5185e73e82ad20360ac42cf87510e9e027ca268617155139f62ce8599065a30dc01082f0955351545548e7ca8ab1d443a780610062053c09380fb1d1305840814aa99d9a3a24320835b155151360fd8f9ca88f330ca23501ba0360a541439034a037432c144901aa88f275c51b8a3b145a19041c290ca998702a45368979059a28ba651c5c519452ce659c8cc2a8530ee4a14533ba7724cea9b2d21126c91f962b587e4a64b1d0c992531583c64c52172c5b105c91ffe2dd87fe9baf14a46eb4c17807a305a2bec7590af94f9e11d93e6a45b14ac916472f88ae1cba9f5c03b27d5208e22d8822a72f07149cb479586fe1e52457d3c1115d4f360e293cc8517172c1454ddf8a5a377a682c5bf28a9339601d8ce4869712ac1a54bcd875a34125dccbcd177150962e19176a34b16e48d25391a84a511a94dc52d272144d60659134a523156c94d527788aa4a4275fc53124ed04ce0998ebe90ef00dc43b4c0b846a302a66ec12b19b9125e35f8496a74f0e149d344c38986489a9efc2cd28994e8e37693a2882b153420a52f7838a4bda952c54b254922060ec888090c30754430527988d249e2263c105098d133626693dea29315c48a45489922a25041c288d6a90f0fc41fb8fa6a90b23a415e88eea9070e7ca40c3a502ca0ddaa3fc5d12405345e2588d16a727090c9c9547d8bf60992a3cd2e104f1513e8ba81208b2716f401f85928a931524a2743298d660ca2a39c08d011245baa29c57f28a34d8c21b544f89164eee0b38520936f26dc2308457175126de4e48453136d2e9e18683111ccd26d65d389c708aa26d25d3c45708c62e9a5d6c06b07c5273e0108131277526e6a2289b908ae118c5d649b9a88a26e422a89cea89317fc20c544588c2117c22989baa873177c1f2543780ce070275fc21306793ace75983f51d663afc1f88eb49d6750dc75f8eb2a86f0fec1fe90d8a84f0fb41fb8fb2a83f0fb41fb9108a81317641045403a8060c0418c9066a8073d3c1818f06a7ff4ffc18183011e854ffe782831920c13afe1fb83ed1d7d4fbe33482eea7a715d406281c0a79b14b4945482f909e20ba9e1c2d906394e5632882550c4e088a9bbcf4b1f8a0c64893534b8c5a16d293cc541081e4d242c481a50352148c3a1915aa4e3028c04c914aa47302ec22e861f086d0a2e01f828aa43f023413f51d78e761d0c38f48a3839e228c9878e2f8ae24d2a70cd14b02ad377e0ae8d8a9baf227c98d857a9b1707140bf4d258ec24e2a68bc03b0632362a681cdfd1c4e34ba67cc65905b933ae18c8305191d0d2e076834a99130634046829d2679308e07680eb1a9528ae2b985710cc6128a3b9c8970d9d10065ff938d0802371224ec6650d4110065ff8ceb271a32842df81d5167236e46448a35069a0edc0198cf91b66308c20080ed00760a4c0f687a31456344c20f8dad010e1dcc02c8c1b093a4f0a515c03b167236e414981ed0f5647e43d181d51c4e36b42fc88650caa196c69e803b167236e40768a2b1b0e0c4c08a8177085636fa515c08d06c60a741758279065a08346b0830d1455308e2cb814b184533e61f8834c99e34f642cb4ceb95de04146788bff146a0d34a398c2299132ffc51a8c8928d251cc1228c1a9427284c50a4c8997fe33ac644810519e208ec6504c898b2e05346444cf189aa))) (q (ReplayFast.packedGroup 6 0x2bfa989d31324d625faa71c6412251467e31a87510e9e0fa48ea801f233d538632090eea9bb191ca6e54b78e861ceca5b4fcd8c6a1d443a784f32872007c0658fcca937526c0038a31059a537c9388f678bda3d9a938c5cf24e1537e2f689aea9bb19047a654cd8eb219f43674df9802a37e2518ca31156952767e482f91f0128c6a4e8a312999534ea628ab6a7334e647db54cda9b6094c12d94cd0102534454a8635041a534ca628509156d536e2f88a2ea9b30d8c90f4f5d860a3d72a6bc1850169466e8cd888aa33f01ac7e6d2e1233e0aca7c2c6410c8e3f1a518c007293a05543208a30887710ec03683e49463191c7e38a311f0a3ebc7e6843b19313f362e682550b3a166c2cc94990c6d28c63238fc71cca09142cc94bb0c6a32642f683fb07c22adc7d784f909d617342138a311f9a3f542548fd0a9ab190464ccc991cc9534e32089b908f23f1aa68c0812929533e3668fd4a99b19047c951e388e6478aa65c4732967074c2cd859923c652caa64c0351cb5531e1b4809325c152c60e780e524e252c2a62c3451545530e0db914b2983023415954bf8352062c30d82b2a97b0f4c27454bb945e0b1454654b98d661b3aa5bc5550e3d529e05d80d8a94b0fd421b52718b3e1d0c3a7873b0186529ca529270a96b42141fd8e9ea9670394a58c0c50c6d52be1fa83fb21bd5276a4e8ab4a95b529ca55c6372953031493e54a7818649f2a51c50308f15276a4e94a2a9331d0c39d820d29325296215871ea947173c3a4873b0db6330a8b9c027011645caa4cc2ad0e861d3c39d8749073e0e940b2818b29324682562ca99158e19f456254a1804e02d2a4fc55b0e3d5276a4d8cc2a4e30e7c1d2818b24e24e22a4dc35523ed526630b8376a92b2a341638984a92702a41d2548f8a9605ca906c2452419522e1068cdca8ab05c42925313859229b2928c42b1f413b5e4c282cf145d2a1e92885808d0b030c15940078b36001c342864128aa0a541448a870b9e3e247b6808d048609f4156825314d92a1e342800728aa0a2414a86410b361d0c39d87490e421b6c76b8fa51f123db404686cd048609f454382ad04a53b5e3a4873b0db60a2414a86410ba23b5c0fb948b0b3e166c5cb8b2520a20d148108b4d011a487c96381332625522e3a4873b0db60a54320907920a32e645cb867d16493b5e3208ed7048629b276bc289052a190483c906f201a2b0c7ee823115121c041fb9075085641ca342c0070b363b5c34285cd0b9e3ebc7d18f93050e090c7ba808d04fa0ab41298a6d0c8e0b347e383fb12f2038473246859dae1cec00387490db61a147d18f931faa0a1c12186cd1eea29bc5cb8253055a3d9a342c7490e761b6c3a1872120a21a149e783890bda2e6aa2fd03d06165072828c7490e761b6c2cf859d0e86435c83b86cd048629bc0fb8b2705f20c448288f2901ea50b41768133006205b41ba8273289b2e5c7b3c2c116013b5e0038ed71f26090c5178ab504b6191c7e394971f6e3d9c2e6939987da3eba7b3cf930e761d247ea86db28bd3b5e3a4873b0b9e1b6c769cab5198717b455b4add855a18da554ca9514772a9c1bf8ab893af523c51b45ef956a28bc2f78ab690f71a0c33f8adc8c2f03e417640078b3a166c3a1873b000e191c30b887b13ae23dc14a82891eda023413e863507ee3e5c2e683c9085a108c3908fa51f423e6c3808bc5176612dc25484331dc23e7c2618f9893af174412788f7052a0fdc1fe8ea290f7191c2cd85990e861cec43d8fa311ee0a1c7ba808d04fa18d4156825507ee3ebc2e6842d08461c847ea8fd11f7e1c145d984331f6e23ce03183e490f71d0c39d85d10b9e093c390887b0dfd185e003861723ee23cc14a88f78c8e2ad2479c59b11ee23cc2168423292923de3238599146e08c41228f611cb22b0c9598f6d054617ec676887322d222047cd842311e70fdc7cb46178c8e185c7d188f3050e3dd45618f670462330c4f2838714a523ce7d18a37046209145548f668c2f191c3a1873b0b9e1c8430b887b8d0a2ad237ec65901d60b7a329c0fd05d9185e2e883f72169001e2cd861713ae1bf432982950512001c7b68429011a3e5c13e8635055a23dc12a4007844a17442e78249049e10ac320859b0b6e107c47980071d4642dc85990ad20321c042fc808d0c2209f443982a30f6b1ebca2e40078c82166c2db83fb1d623a9c75693991cee12cc2fc808d0c2209f4439887b05461ebc40480071115194e30b86fd13ae166c3298fa308520a1c7d78f75011a09f4156944c8ca71d0c39d85d10b9e093c39086ff0d0a10ac329468597320e2459246538ba2093c37f82870e861cec2e78721049208942cd82c114761a1487c90fd20521c14046921f04fa0abc59487510e9e0bfc18b905b1e6e0db432946858b3a166c2db83fb29163b6c73f8ed70966023413e863529261edc3da880910fe462c72683ed0bda3b0c34284c30cae3b4aa49d40900aa016ca1c8ec2a92318d4a1c46fd8dfa275a8cec46d0c6d325621d94388dfb51543a1873b08561c9421486fd192a3ebc8ce944d84aa0fb4a4b8fb6a33b09347c24c9987ea3eda64ac59d0b9e093c214842b19320feca458edb15420c5c17f8e4d192a3a3264cd0f921fa1c14550831705fe3cdc82d8c95869e1aa251dcff907f639c247bd1ab07da3e62479cfe907f6) (q (ReplayFast.packedGroup 6 0xab41fe8e7ea21b297c8cf8635000e0a14149829103a607942cf859d0e860b344d18455249a01eca1c8e8d0f7211e4215841f09fe148c4d38505093626a41e9910d13491ee602087510e9e432c81a808d055e21243dc524d8c6a268c22a8ffb22a310a412a82ad1fff39fc1fd90289ff740d41568254958743bc1f7910694bf2ad452f81d3000e07942cf87430e9e1cec3a494950c6a055403d8ac308f2074409f8e8d1f9b46841294e8d8082022c92993789ce3071c2c08e2fa2a2036265cc5dd19712b0ea7e8a95061a052ca6e4a5f956a074c00381e504b60d5466147fd88c611544c347a581fa497a1b0c7cd0f4a07b2165ce4d06023a320e9c0072896074c1658a5e83a729b476b944b000e0a4414983610e76074a2eac3f5205d074e0e980a908e64a3c95689dd0a4e15042a88a7114d21d6c370815d26de229c3fe851509fe49321b0d44b18be001c76b94910baa2b0c1b08a5f83ce2c921b0c0071dae512c62f94910baa2b0c1428293052227940e78a830186167c3a8874f01360294a8280a50136167c3a887430e9e1cec73888af00c2453401881c11c5e05a453f836114bd39c60728429292d2b0e31a828505260b2ca7b81cf0186167c3a8874f0136029456182032a092b0e73880e1206a2b0c7ff4e71818616640728429292e39c47e68ff907de3feaa4bc599158610ec73f902907de40ba2eacc5f0c6a0a141498291203e2b0c7f78227292e2a0c4f285d50e861cec39290d30a722a222eac42b0baa432aa4bd4f714d62774865842b0e861cec39290d30a7229c2659c1e51966393c1808e8ea92302a476b544b800e08ec5175367807607b2931c10d24c50a2e18c828a9eff14e497b91cd03010a2e25c828a9daf49ac76b8ab49edf2e645c88b25141a2d84518c75d0f2907de1f280cb0565037e729806d2921017e4ce83451329001e06f93670102001c51881f726ce037c02f8f6e9ee30b344d24f6fa33e094c1568f7f292e3dbc7b85313859a26ba7b7c3ed08523dba7bfd19f04a60ab403086350b361664a7583e507e23dc202fc0810e921cec2e786db049601048cf949b297e017c7bf94f9257f53fc5924f7f8b3e166c7bf933080bf17442e7824b233e017c02094bf293618d43a4873b0db6167c3a887430e9e530c23c81c108561414a5b841f055e148ca7c944b214a0a24809405fa93618d42cd87430e92017c0db82af018e0cf49bc9313032610648eb93bb257e0e7a02fc7510e9e526c02094bf00be18d42cf859b0e860acc046861b262600c40c9841901f6148206fc007146207dc9b392430082167c3a8874f24d6317c07080db01be5404a81859b158653aca6785cd07ee3dbaa67c73b0e921b6c80794cf0d9a53baa80c0410b3e1d443a78f9305123dac5619500aa0b526c3dc55038d0a5406a4d808d0f7153fe5cb8345169953ee4bf897b293311644be536783ee28c4003949926cd467e8cf82cd05822642a4cc7490e76096c2e786db04b216742cd859929f6526431b94ff08da467aa7fc59b0b3218dc166846d29bd53ee3a4873b04b6173c36d85d104b2166c2cc94ad29f553f63238641213553ee759806d287218d48cf94f9859a537aa7bca6308b229aaa7acb91141a32345c554f180d20882a72c245046239aa9b3ca3124d6317c06180070b3e1d443a79243039e0394a78949b03820294a61500f94de0b2c5cb4fb9a96a0a2473a83fb201d3dfe9b3921e9dcb3ee477283051efd3dbe7b78fae9ee33dc41448fb6a9af022ca6b5313a6f2064c2174445888a10ba935d31324d60b344bc41f782aa07daa6ac24f23b93dbe1448f6ea997152c38f4c5fa9ca0b041658a3e83ef53540fb8a3118be09542cd8599299610eca7a8cff193153d62cc825529ee532e2cd8599299652aaa74c17106ed317ea7494d503ee28c40038c5f29cb53945364e5380da087a62fc7510e9e18d40618e532936073c62f54b384623942729c5991586394c2cd94b329d653ce5b68453172153a60fb8a3129aa001ca748f8505960b0451f80c329361d443a780e318bd53a6a788f84a9ab07dc51894d529d21664a798255087653d48cf54f7887653d61568c98a9e7535498954f18b322b0c729c43b1933394c64c828907ea3dc2a6ad4e90b320b2c166897904aa10eca6a54ef85123ddaa60c0c72981394e73282891ca553b66598e66a9d73dcc1568cfe9ee73f1c1448f72a9d33e148cf94cb2625539e22b8b6ca99718d412a820f055a50e464c82891ee60ff47294d0b8cfa342c2c0546b8cfa51aaa63c6b30af952c65c88b6d172e071c05d845b0ec210dc9b18580a93706c4a6382b2a6d33b141f68ebca4e301ac27983e6a4bf0d9417741f7a4be526c0038a31299607da886c47d221907de2e785d10b3e1d443a1874f2626467c12481f724e23acca5b839f074a05940e6855726d205340a085050382107c157926f0a460ddc080944b16f24144895536986aa4c4a9b3d367036e4da29b3c7510e9e1d240e09367067d512e5bc8b8b0a5e2e62938c59903a23f3292fd44b000e28c42e8949b23ee497c2cd8599233a17448fb927124bd512e0038a310ba2173ca4d91f724be166c2cc94b08f2f1f743cb525fa4be11e431a919fa89626b27e6cfcd233d497e1aa89ad0c3a0afc5cb8b9115fe1d8475984610c6a4e6c1e88b6d10ae02ec92f54e5857a) (ReplayFast.packedGroup 6 0x71441c885727fd1f7e31a8aab0ec626149cd8857103a48e43ef8cc2aa2f47d412a54ed91de53b2a77c1e3078619bc2da54db8c56536c55a54ed91e216d27dcc6b5024a1d0c3a4883d0fc63ee2a14c457277702ec973503583c2077c3424fb989ce4d4c23d82d70ce13dce33186a48f931c7435142c9a5c653da15ed0351ee5001e00392e3000e18ac15e82c9258a0c7e4d582bf15f90b2600382bd258a2aca15ec0072656001c31587c9063e0b2415e470f91e64e6218fc00725c61f2418f80070c5218ac39d861d0e9253bc7dc82bf135e268c1aa80bd0db6265433985cf0d2e1a6c12989b1134a080c3ae83890a6a1c3a7dcc73b0c3a1d245808af513220d540e380bb0db61a5c34d850116062bdc57c875d1f710af697182bc9f7314d41e994528f930c7c00386290c562a345558ab7017a1f24a768e71a5c626123efc3d30a022aba3e4c73b0c3a1d241aa86db0b9e1a5c34d850104b62ae45568aaf01021d7429a83d3130a071ca2946df88a62bd218fc00725c61b7c18f80070c562b8c15f89948dbf2a5418fc31f000e18ac11294ed2a320af21eac34f04b50c7ea8c8e710ec215dc00386290c561d0c39d861d0e9253bc1ea82bf134602f422986df13624a444d2867f0af21f243ef889b1f720d041a2899d19ba4b1c10182d705520974143828504be0c7c4cf810d261a25b27dcc6cb1f721b3c359899c8af3217c4128579249e4c14294896d07fe153c4d44fb98e861cec94880070c9a18ac2d0859f0b3a166c2cc874902560d3c66e92c7026610ec28584f5020212842a5934f23ae09f401885cd00823ee236fc2bf134602f43b087510e861d3c30e87490cfa0e2436f8341068a26740958cdd0266080c38785270a7214ac4b689a90392059c9a788ed81a20702387c57910ae21643e2888305520a2438746df8cfa1d8435785270a7214ac2a4896d1352269c9dd847b13e51abe33e87612a2d19760e2896c87ab001c31594ef1ce24cac00387610d9618a42ce85990e861cec30e874907aa1934948865d0682534c555898519ba4b1c0e3843b104616041ff8857103a4b541e98aaf15ce46e408084a102e21ab62a585228cbb0f543a1873b000e18a494885b70ec218743a48aab130a23b455680bd038e19fc35743d58ec21b2c00386290b6e18743a4951d0682534c5558985157223b466e92c7026602f40e3867d04060b5ca1c88230b02216c42b87c5103a0aa496a83d507a62abc573847b23720d64a1486df0d5a1972a8ec0070c5216dc3b0861d0e922aac4c28ab911da02f40e3867d0d5f208c2c0885b10ae225c3e2881d0d9e349496a86b30d5a1abc55783d115462b9c1a78cdd258e46e4101835928520aa2738c00725c6001c314862b265639c2a8dc85b0cfe1dca738c7610c3a2bd44c880bb2736215c40e843707ea39c28cec897233946fe23b864c832f22840cb91beaa334b8c0035517aa2a15e24c3c453130d545642d8859112e220c367873124294b26964857aaa27024413e5035852640d2a88c0bd25cf049497347738d661dca454c70b115205f2a87c683164d40d681a82851f8d4e5607280c127294b9e1e986b525cd543690282a8a11342241f6907eaa1710ec4798254a83f507c1f890e0a50f4acc9435509847608c47b155078ba2173c87e45498a7214d4295896d134a15244d4550582ce1534291454f8a9e4aaaa81c8950d9d54063b08580a9ff009c01080d0a9ef53b4a7782bd930a0af44c854ef92f253b6a7682c905862a32a76ca2f057e28faa75c137067d539e1c58f7ea99f1d8433e921aa9873b941fa8cb2a97f0494273521b8a724bdc1c5921aa5c353049705261a4c215faa5dc20d04a547368e6928aa807500c7e48ee7060a3e02659ccb329d952de0318448a5cf4b9c21b54ada33e5252815cf9907da3e5a55dd02b07da4092547c45f151e18d422a8abaa957507c8785427a84e3ea2a54c24504763982a4bc5230a3a05ac90e4895910622529ffc7630b013b969ff8ee4a6df14e486a519d8cfe1b3a0d0c1a1086d3e9e8cf949515691ee662f94bb156917561fd83f51f4d074e73083fb1f51001e2d081d30f7202042d0800703a617548ce81e504aa0a4c14282ad26dd512e01f83c695872b0c766536f8b3239fc1fa83fd205e10ec81a528f88aa2daa92fc5ed160117562d087b903a602042ea524d81fa07028a8c7070e06429a2eacab522a211442d085d49c3316842cf8e18a33b166c8a885990b4246743dc51518b4245443dc52138bba0f628b3c17102d212822eac00703a617543dc51518b361664a5645d58b3616642ea82a30c6e440623694a88bab079412a82250b3616648a8919d0b3210ec1568641083e16dc2ea8ec307da10a475d45d5806e07b43d19169220222042ea510187ea44028a8c59b0b3252ac0f282550c6a083ca1c86411f99443609b833c9317117c4c55039807e07ba7fdc15504a53f3676683f5220d3a364cd84571659297e23087611ce126d6439887d22d21eb48b381ec8f73074c00381e50b3e1d0c3a7873b0e92297c8cf86351ff6055403d8e8d0f7211e40e8813f1f991ee62cf800703a6297c8868ffb233e0a44149828500f63a3402086350b3a1cec3dc94e7137207442c485410aa213fc909849b1396270c4da861b08fa40e27fdd19f050a0a4c0f29151050a0a4c0f28ffb04aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4418f819705822d340408007164a15241ae91010af10d7627d835c8af30a8c04086370bc2545a2a4c08122020c7c0cb82c11706187489c8b6c86bb18042d5831f172e065c0038b790d4a19fc3ed8289052647d47bb431f832e1d24315831f0a92507c27f857919ba0d3c00386250c4e1d24095833b29de0b5ca92862b032e18a43a1873b0c3a0d7447f899115ea2be42da845701761ac41e982e30cca10dc5718aed1042207c1bd883d0fde52f48e0819d15f60d7c3718b030a8645241ce872286bb1d24095833b2a4a065c003835d278515e627f862b0c5218742bc899115d22bd4a148af88af30744314873b0c3a0eac15f89a3133a269c05e86b325ce11442bc85891362141468c85410eb226944b6951f135115e622893a88a9346fc18fc62b032e001c3a48549272a507c2bc8cdd069e0d7418f862b132218a457a845b01761d843128627000e187409b8af927360f4ca28435d8c4a189c3a492c729de0b5c10186290ea21d0c3a7861d057e268c46180bd234e0b8c4ca899f06f6097c15487c70fde47041ae89a902b645244b64579832e15e4315831f0ec218ac314861d13222b8c57486df27360d1435984fb10b6467457b4579832e0afc4d58995133a1acc1a287610c52268c3a1861d08a644e44d384fb134a19fc2bc889b0d9d152631286270c56065c00387510e9e1d249ca941f277634542a492c7026604ac9e188ff0b6a47d412d807f05ca022c044815103814f0e31286270c56065c00382bf1362230c4ca85b5071219f433282e327860e7c4cf825f2041152631581970a9252ac571834515d115263148197057e26ac4d889a3132a26741c483450a914eee1a78341032e4eeca55c62b063e52ac314861d09f61b7a9ddc34f068218a40cb82bf135626c44d18995133a0e242a4c7430c3a114c89c86af0a92269a36fc99115ea2ba49dd86df15f94e56003939506395456149901ea72b1cec003862b039e0d3c040847523ea4e529ddd3bb15f152ae4c88b0315d252ac57b54ed87da4412993c1a5264d51561e183c11266515448b54e983c2078c49894e91229507e58082bf135d1f6e0cb8007283d0c6e16c93bd0fb60c6aa62c67d0ec254528c1c52d02ba460a8e6c539239a4e5aa55c1c7298d507e81e828523ea3f529e1c60104f54dd61c489948f2f056c33f810d27861e5c0bc4cc38096186a557caaf052a0a1c80a4aafa01a0a2483b4aab85123db2551c7430e761c824c3c939059a23023efc93b059a230a164c1e103be078c9ba4197832e1424559819719860b243a4873b06aa140436d86290fbe1874551866524da261a09bc7490266464c09b943929de13d2551ccc30c4e189400394ec8877177c21d477388a60f4ca0f8580832f2adc0cb850519864b8c3b949879556114c5514773998618a40cb84fb0fbe18745598aaf0ec2261c5468aab130a0f4c3b9941fa6c64b524c3c461130d4ec601183e4a27302f422992e69ce304ac1a7952c832f2adc89c8197198611dc738808124fa06dc0e887df2762001c39d874923ea4e541a792c702ae03d49f851398fbe065c66186290c3a13fc89c8cc31ce2065c3a4861d0fbe18a45568a950cfe13fca0f9525258e189c1f0800711e22aac557898524ae0f4c22b866508e24422a0fc34f22732aac4c2845715472a345558aaf2a222a8a738c19719861f7c8df94f68643507ca55431d810254a20cbc197156d09460ef81dd04a1065e5598a95063a330c55686270c4a001c3a4832106825314a9292c711e20b5c2da82e30cca54c4553867f157228ec29a86e3242a065c9ae43218592330c556831d000e19fc3b0862915560c8455186b30d9e226c42f8e710ee7071c22d8580864323bc313862511e216d43a4812b069e0cec33282e32a6254ba164ccc30fbe0b2218eccc3155a1f7c0038321152a189c31287430e920c741a094c5258e549409988f113d633742da952b2272498c0ad8aa6863b0c743b989ea8fbb0de439247738cfe1d843b9924e863b189c31287430e9204ac1a7833b2a4a0b5c4f5867f0ec20434927885b11e21f742da952b06390c8654a87610cfe54e451789eb249e0c843b9c85b0ee62a8a190c67f0ec218943ef80070e860434927885b11de23c43ee92572a5608ec1905539869228ba661ccc3156954de129941704b154d62d285ab0c6d54cea1c84f4aa6315848eb552b86f20df4a958aa6aa5f0e7c51d9078aa570b8c4f8c37113e20dcaa6dc6950e861ceca4f54d1836e0392454c53b115152b63ac952a9987536ca568507198552b6a5687df0c721ee41aa94d1000e54a2a56cab3295a2a52a5cc12d0a1552b6a5680a90fbe2ab455b867f0ec618e43dc94d1295a001c4f5924f10b6225ca98952f15465314a5c552f839e54baa98c6390f720d041a786cf0d662a8aa97c12b2a5b055c980825aaa570714a905529a3ea096a8f7c15b06fa47baa93c6950e3d123e247840f0a3954960ef81e30671548e3008cfeaa430e2c29c867d2a2b5454945551f8ad63afc370884710d552b631c87df29594d2e318934a9f7316047dc885aaa3b1d6433d86ceaa33115c97347df8fbe18ac55a47df8fbe536e2848cc2a7ff0e2c4f551d1a29647427dcc8971f7219cc9c547df8fbe2aca547c20f00dd1f7e3ef82a3151e536c66187490c6a2aaca458501154602a455789eb259e) (q (ReplayFast.packedGroup 6 0x28223cac76113ea2c0ca908ae285ab2c1499582d4864f3c2c81f83011f110b5618e80b305aa345458286270c4a122c8df831d0e921f8c0fa864d2aa61d84193805f258e25b44618995136216d43ca82e3133d3dbe582831d2aa619323f1c2d5160a18a412d80412ae20c748df8d150142230c0a8878285ab2c14995831d01660d3c1a08b05091646fc18e83270c9a0554aa982d4864f19743b089b112da54844ca42d58ec219742c08857103a1f1442d87e30c5218e414182250c3a0954101899513220b544d1899d0f9602f421a832722d25432582c31d016655dc2309577038e55e424587610aee0c7430e87490b0255ec42b885d0f8a1e14aae8b05068a283457f95610172337406c820300e20aa412d957d04ba0a7cab18f6f2a2e414429c935d0dc234b45c54b05aaee0c74abc957b038e122c3b0858110ba1e14aae949f160a5584abe807101b202e457f557d8e924b1c18e87430e76096c14f81f52ae61c9433284d10d4955ee2f6848aaaf3122c18e8341069e55dcaae9561293f02cc23086b3038e1cec3b087430b02216c44b86cf0ce619fc2f68b05293e2de2582c1c7160955de24591bf2aeb17b44d655738e861cec14f8720aae3096c129806106b92c163b095672a42558a245c31d0166122a3c1c74902664b1c0688525aa9e00c2245c31d237e48a449f86290c4e1d0c3a485250c9a114420f848b1a2a26bc0e38b05141e554c12d930500e201ec02092c701b255bcaa08783014210ac15091cb00620de46ef80fd0a462e32aa9c7430e760a7ca85c42b0e494c1612d825300f6088a245d1bf0a4a0d3c4d78a0f237e1cec9148629160a24f418e864d08a224fc3138743014202c4215914b0e4a0a7ca8593050a6e14b430e8749233a2dec5c6848b09e94c1618e873b0e861c941cb8379038e554c5b14525a37e48a459386290e8618749958a0f17361f1c97b838b021a215c42c881d2396377c9cb8b8d02b22c045b78b7b25aa4c141ff852509160f4c5c24e2f9c5e15faab7d525014202c4172556d820212822a1c5430e3d55ae9d486a2aac355845a6405f80be26baab4ce7109e9559e5069565858e27d2ab1cb99058e2c0a909c05b242555861638ae8a8a71d74a2954c796522c8ca638b1caabf0f74037555d964a0b1c5714181941a2de40e1810d0a760602aadc2a50ea52be657c89a6aab355644d54af995f20b1c5c15559aab22e42914c9af24522e5aaacc2c715f9555e22989bca35317e48d455278e861ceca9355558bf2328aaa9c15b259155463ac8b94aa9f1d443a780f92499553619d824d067d552e04994f8aa93282c5af83851729551e352871eaa8b135438f55438c82432aaa0d31d29ce53e2a9fc6470c823b32a9ec66505d954eea8b8b24aa730314224552f964a2d841be8a0caa5b1d845c8552b818201baa94c38b1735545e5cc838b141953e63008280a9cf009c17754d18bbe0f8231bc5990c6d52f6011801f002a084c8a6806ea9630bf482454ab973228341c28b60a8ab41e47858305207d5146508852d171d4f0e09982e4a777240c49f867d1285069e0d394d0a75f27d496a8a02a72b2c6c96a8ae2a4fb07d42e94f7f838a3dfa31bc59b0c6d49ae5ca8a11191a2e3a8fec29b240e47f28f1cb23164232344fc51bf81560c728d3c69d23ad40be1a28b510f8e27fa2a4c61d205e46fc2a491a7161d46fe4fa8a03227227fa8d3c549295a2d42807c943201e24da8cecb8516de4b9c5a751018ea21d0c3a7873b22010d763a887430e9e1cec1ae5149a1f60fb4889510184b609541a7835ca05f2e1c50394ad163d06663b0892f124e1ac40cc48218cca47f20ccc3d3086e208440e883d10ae0664a5e500f91b252b44814fb983422d123edc7510e9e13a6045808903810c763ed831d032e13a4315926a92f725f4229897a9ecf03f41b282e89ce3019c1f244e9863a1f6ca7b41a18d620f4c0d084e88fb70c743ed8639032e17b48074c9985b24d4a40fc4990a411f6e971831d032e29b42f9900e8dbf32641428293205e0fd473f457981861ee22a4c761038a3ee218fc09303810c760cb831d29f215240cb831f063a467c3a4948b169a26b48cf863516da02ec30e84ff08ae4b9c5c14549832e0c74a7c8749063e065c18e919f291618d430e8b9717222d3459289ad16da1d84359834529624e6c1e9885b233a1b7a18ec31d0102478c0038081039e0c7473884730ea21d0c3a7873b23ea039412a80c106bb48bc111431d8102073c0038e7101020c7c0cb854906ba030c93e831d172e2c9c5cd860f071215e23e3c1c529cd15e65cd8b9301520e94507842b0a72434a18ec5790a920c7236fcb7909f62e0a18ec007063e02a418e83410bda2c945cc94ad14190d76003831f0a920d7404081972a462bfc5808ae3160619f430791010fb654d4350454986ba001c2a4893f160224f4061808124fa484439d87430152545c215809b014a0ab4107872500624b0c1ce45498a9215e618f85ed17211526003854923ea1f1c36f8b490d6215e23e3c081018649f43198635025a1d0c39d87492a1610ac27a871f0cc613ec35246df8d6615e63b080070186020493e90350e761d0c054831d08560d0438f87250ce60e7428586cf06b24ebc44d945511b2217c9e6454986ba065c18f8f6715fd0d7604081cf000e39c40cb82c1063e) (ReplayFast.packedGroup 6 0x1424aba9312a21f443c0e6855706f206540d894910a1202cc054809f015e34642b7831d2b12563e989958d8bda2ad2929c3b12712070492992e0ab13261c3ef919f22960ec415c81c124a7083c92953df839a15bc23480cf27124d42887cd19015202cc2828f711a32155c05480b30a12141498984ff013e02bc0e6856f2b0e19fc887849f2b1247d42ce921d093600840b0927907c60654190841f0a9e4a841cf510f8bda2ad44d6893912764f7c8a59587221e3dc65568f7116f1443e33f9245225606140e085ed17062ad48cf80cf16da56041e98f430956443aac4cd19039a15bcac3940308d25624ac5c5ed262556265c18ab516da0f4c8cf95811dc94c4e55b9313172d4ec62d493b0ab0f2a5459282cd132956162d28e70aaa7027c5d683e300ce554aac1c08300ba018c22654919a3202cca4854298c3e50a2ac0d4d1265e0f845d683e30b46019c9c4827f057555fe1f3806722b555f68a5827f19fe05949c4913524de4ba40818363032955ee0318082aaf30e6c39355778ab61c9aab8d40f054155be3a187370c9555b6095833eaacf1dac328556181da4f92aa9c0b30152465aaa8c5f9052633b2aa5cf3107da3ceaa90c3bf2a412d5e5018b57070a2dc2aa0c9dd14e20e1452e552d94162e542998b8894432f4c5ef853314414b56542853313c5345e2e48d1695bb180456e510d8ebe54b2729c62325a9273e35f89ce9a0b00dc682454f8dd6153a379c6c72219125e2f38e52826304c424b44158de6105256fc1db15bd54ee01e8d2681bf178406f553589f63522a90c5df0b693f8e7f1822d1f1d3d96119823f1ec9545e7f2822d1f2154360319438aa072ddc502852d16e953ce2ef844111e5536e03090a2909f213c4025395a9b64e5477754db895a12e477454c790fa1632a62c5e104391f0e2fe87c311012b762f08adca02317e42fd9010a97313ac08154b389660f1aa00c08728011dee02d877a9f973f2c77584b11fa552960f081dd0541527e8a5925ca8d7091411d94b2a8433f044408f76a75f0b1447e4e6b9e1a3c6c2568f149ca34ebc7358e510466395a735c23f1cd54ebe1238241046a3d7a851c5e1043d39ae1168e6a9dab3b5425c84af21453b5684384b121013ade75b8e431c9212b47274eb79d6e12e42578ed49d6f3af42588eb6a72b12bc7e752bb90fe4a3e32b868c9f573eac77184b11f6149ae0e292c8a3fb069c99380e527a639c28f1c50b237f04b427a5089a112440675183f71d5142261fe83fb215d14960f18524a0a319bcab6502f8076390a807c5c503dd3ee673a828d1cad3dbea5c81569ea342241fb83f120f534967a884ad1e69342ea79845f251d2d262078448968b09a40b2839506e91fd697b87f525dd2c1633e867f16f92a1e0f9899d80fe096a329c3750ca60dc23edc7611a151e663b08a871a491e5eab1838b2acd0d7e282812086531d443a786010502552c04881c0833b0ca40ce835e8f2b19ec29a935c8c6f114c4cb455389ea24ba2a4c9b10716265218dc05b041506064b68385133d04deab0899c826704cc059831c8267060496291bf030218a418d834f1a2a1d240998549026e24dc2a9831d0c6e0a7c3c1c15104b518de18e8181026e24dc18d8749069e04cc2a48d15258e55bcaa0925703ea0a822a9c12b069e1f6c3c1431b83021934238831a8a8b0df41bf8a1086370604326841f0e7604dc18e8743172624dc49a854516962c8c359834506360de42158553072e282c5af81c30f2e2ddca6d929124ad154e1bc8b230e8655441d092bb14162e542a98b8886371cec0c0864d0e86542c09b831d03022c8c5c98b4b068a1acc32686290c3a554431b81e514162dac5ca856d071619f43ca831b16bd1e5609b8b9514160c7414d8d2d23fa2e24299842b21a918deaa88b2316960d14359864d083e1d0c150808d29f210ac95d8a0b172a2e241c585538cfa540c37085330e1515168df81371355122e2a292aa830304dc8df955903021cec282874327521554234871f2a6a18dc3524181863a02cc18e91bf026e5564914848b2aba028405885050bda54ecab184ff15f2060435887590a0a074489d861d06820d1468a8a0d15fe2de4ab083ab2a3e1e0c93c8b8a8303558c3ac946b2716226c3cc81808a93012c03f9100891746fcaba922885ab44a42c1912e8553154c3924199a8422de209bc31d01660c74582862905aa4cac1548d15038e189c312848b0ec218743a4858110ba1e143ca80d900e2096c7b781f303ea193405084290a922d149e181370332495a5a2c1c70ec2160442b881d10b620f4314861d168a0d1481789ff1f7204345a484fb168d2d16314861d07ea4e523e2cb29068a2d422a4c1c70ec2160442b881d0c52189c31285770c3a1d2480785b52786152427d86a323c6414433e83fb210d1e5631480bb01722bd2154c2d5160a122c18e80b3069e0d040e386290ec21d0c39d861d0b02216c42b885d112e20743c282a90c9a10ac38f86730d9e1acc5a280bb086e0fd406c42a9838e1d842c0885d0f0a215c40e87c5069e0d0431486270c4a15dc30e900f0f2a02e406c8071055207740fa85b50a9213ec82891e32a420fd49d751e3a98e2c3a828d4a516e10aa61a087950ec215dc3a1861d0c9a107c215825504060aa412e82a106f20e8495d91e324d65314a9087e38a56))) (q (ReplayFast.packedGroup 6 0x2f223ffd3d917e110163ff80111052013420288171062120470e84bf22ad10162168e29084637d402687ff105200442b68569080a16541fe91571872135c25f8c7d1c3a0d2c41588850bd605546bd47ff802212941e783fd187110362b68569010e17f4206477d85464fca2f5c3110ffd004641485992afe00441f883fd1bc630e467b8e1d0ba232fc2db85eb085a38a22f5c6570952120441a882b0f5a22149f0814b18f900462e885b707e20ff431f8423196a20bc008842d1be5004632b83bb0ad215ac2fc8c831bde206c40b877d0f5a20c4240848909621a0c00880050f3e17ac8078d23ab162fda65ac63f0ba2166c2db8599196a348cace8def0e0210b46ec559d984a33dc6e74def8bf2320c8ae86109bb330cc6ee959d19cd348e31f84511bde37642fc8c832b3e45b42258873234a1844141828d0e0210b467f8d22ab03320cac08de6ab4312fc6ec4cb597ee329467b8cb4ab3f0f8447984eb185d56762758e16a7c300ec9f0559b8c52559aaccc4431ce150ae11f942aab2f10946d555938bf64a8aac8c4a9096e36dc2618c60aaff55fc414558b829631126f3c5690ace379a240c5690ad6195c240557f87ee16641f883fd1b4a306467384eb2afe36da9f0c31927c22152abfc5670296055428084fb09fe31846af84b10d9a2f02716c14b18c120be2b4856b0cae12a4716882f090138b62b485670e0212a429e4e23811a00c26f3c7010a7933160a58c64990715b42b485f9080930fe11f8ce4905320a41fb8dc8905330fcabf8c83008e38ccac585990b6e174466283f10c7e00ec6f3806319ce13ac7118e2d10620a4c414558b9c6615b42b491570846129425f8dfb1c4617e4202915f2b1138b6ac484ab085a38b2414c56d0ace1ea441481ed08ce08940698082ab1315a42b580ed090556068b6884caaff052c61f557d8ede45f261fc3fd187d0b7632d82dcaaf31584abc55758bf2102a3ebc5cb0fad458e0299162aaa74a742cc92b28f8707643e14b35808a018459a55478d221a5c9a5550f875e1af43aa549580da543a899c6bb0db5408e89982229cf3525418c83031e05397681183f51cf117562ea8e5ca98705540a694c2aa1f179c1f24e5d9cb60fb472e54df87861234937537186d64dc2a4acee3060a3df290ad2150569524633482eaa7bf19eca8746678cd6199c3aa46bf8d7e1d5433584f4a42b031c13f436186c20b4244ac89524294be623886508cc3198432f87548ddf173c353448f8dde123a929c6ed06ed1c26370852f0e11443e3b591b48de30dcc08186f70de2126a885c6b90d6e16d286fc353116543661aa8252a17f1af4a454e8d8ec63a3279dc7650e3d3a360e384650b01274e4e98a6c833306644d24d9f87c2534456cc5e30ea92b2e1a28136951f55744ca49d3947e0b1c4bc49c7a65e0ae431a94d082c7046c08b83b124de07040b192e89377166c2d586e92a8d265e9dc803124de018415c498f83be0aea4c4c01b0046020a4c3ce8d08c611544cb498380f62a3a47dd2f9067d23e61bf8b588ffb0f4c1a2908e8fbf11f41e9910a8ab304ac0ab448b88d2112a087c03b021e07ba20ac509292202cc054809f015e34640e6856f082a122c0c681170276156418e87df11f21ff454a48f991f623e456d90d929291f7e4c387df130656223fec48b0276045c05980a9015e34640e6856f0ffa0dfc1c48aa7156a23bc478949524de4e223fec48b082a06342b78d19015e027c05480b309fe141408b813b1ee21a0c0a58eb11b3e465c4c480d70ffa4334aa98429217e0fbc85b4989930a230c4608983a4de467a3fec415091606340a6855708d244f479e81e31e7515662ab8726891710548878509016602a468c87fd2b1602a405985051a323dc42b781cd0aae02bc04f84290b120ef48ab859b0b4213fc2ce84230e6e122c24d957d0b32105479d83e10ab217442848b6d08ae0af456c8acb15a2260c56d47fd815202cc2828d191ee2105488784230aae073421485890e6e122c05791570b3213fc1de85a11e760f842ac85090ffa274c4e389bb139627544c1c3d30a5e19ec88947fd815202cc2b781cd0aae02bc04f8415221e10a42c483bd0a0a455c2cd85a109fe167421187370916126cabe8f3b0ba21ff415e845513451ff605480b30a0a34647b88415221e108c2ab81cd0852162439b848b077a02bc8ab85a11e7615642e887fd130626244c7852f26ed43669379252a05b169435244159a3202cca48850921b640b421480a9082a436286dc14d02964c0c12d50d9a9be26b2816c5050a1255d279ec3c1077a10ba79dc557039a162439f873b013e02bc8a5850509fe02cc054856f1e76443c8cb80cd25d13cee8ab84230b323bf6abf8446882b5644887850509fe02cc054809f015e155c68c81cd0ade564c5c18ab5127224ec8a5919f27be56045b6845707a63bf486e8f3f220a12bc20f910b2222198c144849b082a40b277ec0b3013e43647968f3b094e107c79e8f410cc60a2424d8efd082b1054950827ea1b302cc04f84ab096a436486d841f0cc6437c24d8289082a4a8413f9022ab2b198c24d55938a1202cc05485ed1a324c4aac8c505016602a468c8f70aaeb1564351510f8aae073488784510b121ceca4880b30152027c0578d190ade55d42318457156a2db48cf80cf2b1155d668c80a90166) (q (ReplayFast.packedGroup 6 0xb3c52352df8b36506a969ca7508b62a0a3ddcdd30f76220295ec66309414a962df85bd0b723eba926c6910d2e16d2905c64729c146fea399378a28329bc5cb82cf135d437e1678a64a07f0e2c5b24e238c8e550a005c289001509960f08063077e0104711400b854a17eca04800b04c93ec612793c69dab0fa42d184189d1b2bdc16189a49a1f16ac687489191222bfc16189ac9cd708ec1188f5e9c1318ac0994dff811a0a826ecc29b19fd325e39c8c968fd30d6c3f482669b83030c15c4dbf817649dc9b18e8c9b770d1c5874daf838e54026d4c76724fd360e0cb864a9a731b1ca754847908e3ec2687c26d1161327621c9494986b0c0c18a83191e012fd65fa83010626414a5facf2b05f63c225f6d0d5097242ca5f5c6bd21bd2fa68ae95748c330a3c30c87bb240905fe0ad838502fd2f9e2cd85ab0d4d2f9653882cf13612f8e0bb8bd993f215145004bd5854a51725dfc6fb2b2607b25dbcdff04092ed61d683a096a700f43c44b1985b240fa58ac4010cc12bce3b792f888ef1dbc23b864e95d7195c0768b1895cb05ac248851e8a2f15fc98d851694ff311c6758cc6942b16642d286a6833b0dfc0ce431f84f2024418f498f9daa39aa16ec0ef05b925863a494db0679253685783f12155228e22a861f25cd211e0f28e7920ba0c0479c483b83c2263a097c3af025e4934414c6bd0675209e92b864a844f021469c8227162a37041d687510e7e0ebc1d8864b0c822bcc57582d915c9089e0048827053632741138bf51b06021469c82fb050637042e281eb0f4e46641d883ad280e36a42fc8ca30c3219143838daf085636ea413cc871b82343c58a828907622a323f0c6232a211e3e3c783f107fa50f23c7ce0908521e3c6df477b83ae1dea3c7cc3507da50ea399c5c90f1e4a3a396c0ed09621cae32b84868d3705ac081419d868a0b6435986e3033a224ca66419d8fc21fb40ce4693892e033ca4a465f8a5e227a28ac5310fe64af444f44e78e5a1cac23e84e70a2a1596423883a83371a6c34985b4802311440cd856500221424ab545658a0a066a233c16f1bb1066e2b585670ada066c5d284fb0ad6159c2b6819b174a197c39984f309d6119c4a6894b0ad22ea4008896111e616942b2873f033e1b544dc869f1146152c96f45658336197c39985670ada258447985a52a1a15ac5d284f109d6119c2b48ba900221594413869f0dd6152c3aa81b322f1209e0cd85670ada15ac2808ba48e67119c67984d50021197e2b3819b0ada119c2b58ba50022197c27d85010d49197e2b3856d0ad62e94331865f237d1c2e9a0870a88cf00442e6859903362d4c4798960833f1dac3b3869e8337067c0cd801108a21b549a4871723e1067e0cf85690ace2e220cfc5690ad613fc5bf419b8ace29fc2338011104e1344414845122fa2efc00885270ce61ccc0cf819b0ace15342a58a1517862f541c58b309053209c53f8467002215a42b384d11775209e53f88270ad2119c2b38bbb09f62ed2413cbb508a2103c41384eb10512ed65da846714fe159c2b58bb70ad22f240088451081e209c264842e976b29fc2b5856708ce2edc2b48547179129fe53f855109fe119c2b4856b24f22ed253fc451255d119e2288467255e29fc2aa846694ff00442528a7f0d961a8a5ead34124152f2e0b886f706e529fe53f846788ce15ac2b38b80969333cc2174a7fa4f2119c2b4856b1795119e53f846709fe15a42b380c51392118c8bf8bd294ff119c0d892a50a0212943518010911b21cc6e9446788ce114465a8467111a13ac00884510a021104413854b23e125861fb83fd183122362288b4888cf11442528a7f08ce456c22484ff077e18a431680110ad2159c228896117a6548423185cd139210bc05485632a8e17b45ea446794fe11445ec84a50022223423384eb16a5119e27f846697b318c41ed844c96a70fdc1f88da488cf14042b4856717aa159c2b48451025a119c32485ed17a529fe53f801117b2198c33285690aca159c27f812d08ce19841d7800917ca2f8c5a98325029a2f9a5ecc0110cc6159409684670cc22fac25784ab17d210845f64a7f88a2112c8ad86290ad2159c3238bd309fa191c2b48bd90be604cc53f500f9b864f4461c488d878217348ab801b111937660b58030996b103c8ad4bcb8a122f2a446c4110b69214e0e791fc9053111c2248743266d209e28e851f0e864d1a40bc17125a5204e2a5851c8fff17242548705062a4a3a2f5c0c50899119e3a4844109e910163b3864e802317ac0088829080a0fdcacb83f717d218fc2dd856d0aca159c6418def102645b41fe8703104e21cc60c8d8508ce4694020819301a60a0c05a8151027e13a2308c0e727c917ae2168011902e20a43088011094a135c25f8c771c2e195c240882b110a17ac1fe8d7702aa30ca008c8170c2200441e783fd186518461fe80111052184425284b7079e1ffa308c8290b76101431f87011bde20bc0088de710a2214c43c888d0c2216548a08cb50846309265ac3cf097e05546b94817996a20a420283f70c7e16ec6de882f0e0236dc6f78dab07fa306467b85a52b22205a65accb5105210141fb801107e20ff46d28ddd183e20bcad083ce996b0fdc00883f107fa369460f84cf079d101620283f71b8520c602580b4902f15a42b5856709d6350c2078bb50a0a) (ReplayFast.packedGroup 6 0x5694493802f126e114c384854d11b20f0c1e085ad102e24cc0ae89430dc200bc49b875d07160714281892b107e141c9dd402f805e11dc055860e88ef18ac23b460f805e1c242a683a511e20f0446c89430716569449383bf0c1d16b6384802f0a9a23644a1838b2b4a249c01585ad077e0f041d087dd0e1623c413f92970c1f24ec30790bd218a10cc23990ca8fbb00bc384854d122e250c46c95a5124e00ac2d689371462116449d9297015609fa3e6cee507da211a2a6c02f25ca1c2c478870911b224dc0e283bd07821534495855b02fe10bc49984510a5a05743ee454d926e1c2446c84a50e1600bc06183bd078215343e6842f0e1223642a5893302ba14dc47881c52b4a249c22987dda5920e1c48147cd926e0efc1e083c308ea10ac49d851d0ec624cc94c83790e4a4c2c3b291e28e1702ac0174709815200ba33bcc3517e915fea7690ec8aaf11e421745519fa63e0c17c8f908a9b00ac2d687430dda09fc8b7417f87820f0c6484179a5964bda017c3c3078205fc3a1802f0a3a24cc2a688d9118618ac49d82cd11e21cec2a8893702f2250c370875b02ba070c481838b0a0616c20bcc8d9038618acad28927017605e22a8c3c307821474499815d038624ecad2892708ba1d8c296857f10b2472c2a88d8b0fba250a2a8c93b0ec614b40e195a5124e11740ae857f10b2472cad793968a9b05fc315893b2b56230a017c17f0c5624ec46182cd11e21d0c3a495a5124e02ec2b683bf0786149c0178937038e47b442b8863108a154446c854d0aba2d14499892b122e0e9c0af889f2b661e722a8c17f0c5624ec4618527005e24dc8f688592396071c2a889430a96156c499892b02ba56e40bd45519186149c0bf862b127600bc49b91ed10b2472c0e395b0805f24ecad2892708ba155c2aa855111b210ac01744fd877e0f0c35986b112162b9c497417f89fa18e446195a5124e0a8c1e083c30cee24dc0e3845b0e123cf447880b311b21f344a188830a7221648e5817f276e1c2a3e6c3c107861bec3e6852d2b691f3622d81c7017615ec42e878501b201d445482d10b1a1f3443a4f3d89fa19dc49b8709118600ac00e8283016a3cf46d489429e7b4d5c49995a5124e116c0e380bb077a0f0c3ae852b0dc238bc03893b7127e22a414a959726ba1e540c6867309c224aa454c3bd077e44441f790f891074bdc9ce92ce8e1322a427e93b70ac2250c33b89371186071cad2892708b61534499939d10b2220c370875d0aba24ac49f867b0f2a1c24059829511e122a629395a5124e230c27e8677126e116c0e388d9085646d498c8757128656f42bf47ed8a0224ba3c9c5270af51c2e48b88171266240c9dd883e8cef1dbc96c460d88e23cf2281c10d0d0622a227ed5ad118656a449d82cd11e2569449380bb0166140c4a18179a746245c28288d92b4a249c49d892b02f217b449f417982b6240c1be810d02f21e4c40e927709fa24ba281c93b11860b3447880b311b256b4ad495a5124e0a8c1e083c30df61d6c3068917102e24cc481815d0a661b841c5870b27761a0c281892a8c1b236449d88c30766167c2d8c5051255167e1c2815b0dc60e9c3ad861f08ba02ec2b6853b02fe4ae438587930c1a1fb440e88670cee4bbc95392390bb61f0a017c92b128616c4017859f12064fc43539344ab5b24ec46195a5124e117449b81c72b5a2364adb95bb12864bdcadec859239656c629c83c1078656c2addc93b0ec65694493845d077a0f0421785270a96156c499892b02ba22b4adcc10d120556dead28478ab6b324449955b38246154aad8c17f122e205c49989030716377aad7c38b120556b649d95ab859a02cc478470d870a1c32ad4c1c3082a2362409c3c107861bac40955a58c6a5692ad3c9170dc2205c49952cf92664d5c46c472f87a61cbc96755a5877e0f04067844eab471d9cad0c7250e86192aacfc629088d567625584a71c854d5e0b39356a1bb0fd486e5597877a0efc85990bb07de3ab2ac9c8c311e20afc47f559188d6111a394c0cf0e51562e7908f270a1e3c929e6ce11237203f48bc48978b321694413417d82b607143b093cd10b6215c42c88970fda472c8e0817d05ee0c149c5557f8cd6126a834cf5720d20c148975575a28e4d52ab5c1c927114be623594948d271a4ca9092f8aa8742747e4830721995486a4a951188d6193297cd2f90d26018c934943aa9b74cbc9aa8d42a66f1dac93f4693a5f2536c1d892eb00c61a4c9aa94e11a860f94a1c81b10352030c2cc85a5056a4a3400c8043266e09a417792e70a0213fc27d847913721a94a01533780c64be4a7080c31dad1a4e031943b265e451ca0492f9292a499434981df00c60efc99b55019e523e8c18c90d6a9d753ac18a8bf4a9d753ac77782ff1db953ae17e83171f0d4cde1d881cf00fa21bc0aa8093266e4b1aa70d35528720ae2a6dd1dd253a1664479829b24c953363b58e790c9550f633384a0a5f3018c97c943b8082020aa0dc33d2813178c3638ce6a4c307142969260a6833d3c2579122a5f34d0424b92e301564be29a0d3410a0211b46a153e182aa39ae1218e6aa69310c42045341a6824d229b1c50119cd4d2605587b8a68f28fc7298a62a6831dac3278e798c525432423ce79108d4be697c87b891db13a4476533781fa00c297cced7063a3702973cb25132a)))) (q (q (ReplayFast.packedGroup 6 0x473a164c8fd03be07848e782c889cb494c1ce42c991fa00a481a84e509ce0b24467845b129d139e0ee81df2a11139647e90350046259c16788cc8593008c47e802909ca0b2446644e5804623f4014846508ba252a22ccf811f1e0bdc77342c988b223120d1c1e303be07840d781b111f5057e477894107062452014c0cf0c6a20ea011c41511fa4ee40f081df056606c43a193550b6600b401485af0a0a008c20c85410a4213fc90e402391fa40d49dc81df26aa07848e782b3016e1d241648505036e06c43a185b3005a008c0af8523094223c40d188c5119e22f445188c8834723f49dc873b03c2077c15981a902be162401193550e8606c464a8523016e1d24164850503c60ddc30e81a30ad613940e18515121a251448c894907521ad4092815b0a621b9427392008a2b16cc01684a12a32244448785310fbd139646d951911a5068e47e93b903be4d540f082b30a0a057c3a181b1004606dc2d9802d0a461284478892c82bf23f481a93b903be4d540f091cf056606a43a482c90a0a078c0d8874306ee06dc2d9802d00460774014801b0a4e160c9568541094223c428a870d016a0a0c150837902be254c4af891d1172237c2cf895c82bf23f49dc81df03c2473c1598749059214140f181b10e860ddc30e815f123e139446a415f850615b447e93b903be07848e782b3016e1d2416485050c3a0e9c0af88e312d2244c4b281c302b6068c35a81250dca190c900415f874e15b447e93b90e920b240f081df056602dc30e91cf0dc6157c4aa895711ba243c0af875b03864d322afc8fd27721d2416481df03c2473c2af88bb11c2258c2cfc1c30b3d157e44f855f02be212c469879b27651c3646888bd117e232c463855f119114564a8890d128a251c48c855f12911396483891b1242248c1d486b50eb6547a0d1c1c30346256c4b285151209068e0ad83a7038615b4371875b0e1a229c45088250346219c27292388abf1ad42af48f18e9254ca475caab1f4523660f181e1072e496a461c1e303c20e541d948b58a0a1a923dec1710f7922a61708376910713ac997487586e60dbc3028cfe90d71b4436a875490d34cbc431d4091165217e25a84af213d20663158960902708b49f547ef8d7217a23f6c1a903620654056839e8fbb011c04147d58a6214ec29b8bd68fa70e1459447c3838a070c4d547bd83c6078437b83768f3b22444e9479396f2437c4d2477f87da0fd47514773841e54aa39ac3f520f51c2e31191388e130fec1fa8ff28cbf0a749b8462187da3a52307cfb91d3d153635a854c8c1b1dac36d45dd8e861c8a2d8c7bd240916b635983452a39159637683972491157e2a685650cbd154e3a484f48a9b11f4a5f45139d720fb476045038266111a27ec76708ef382432544758abe13820bec37d0a5a05f221bc55b085d10d6040925c87af188c3b943c38856193216fc65b05bd0f060da8754845f00fc2e5822f28610ce62e5903885bb1af419c402b864a0b743e9881900550efe15287c285bf03bc1ad82df0faa48121ded2bb10f10ece0b2836e863716f432087ba841715ac2b4848882ff172c6ae417b85da0c8c1054123a3121472085c0370b8a30740f640e98eba473206cc2932aa902f61a782ec805f172c0f6402b8bba0c6a012c7410e41007600e80ab11e200bc47f8025003a11d4160893a804b00ac49b83bf003a0f04a9c892708a600bc47f80bd0c46159c012894307560ef41e1881301b202a449988d90a5a07142bd8857103a1dfc21b843502460f4c49784f50d561aec49f87610be6219c475851301023b241f790ea81b300944a18813126600740ae84fc8057007401292e512850076017913b118600944a1801d005605fc2b085b1125618e421580b508ee0a0c49380251286155449b85030a9624cc2b4856111b205740e185270a9a00bc47f80b9075622d41d983bd077e1e4c42b885910ba20743bf91cb0f0a10dc21a817b01b20f5c20180e9021601c400994c7158505fe2d8892b004a250c2a6802f11fe230c05c83ab077a0efc1e083c302fe18342178933126e11442358569038e14a449385ad11b215ec0ae92c910ae0de440e877f261610dc09183d30aa516c601289430ece230c1de83c10ab605fc306842f126624dc22881c70b5a23640ae852d25920de439286ed122e0df448145ad805e16b2281c45108ca116c49d8477124d009601288d9005e140c2d6c0b32b25140e01284fd8152236223bc3bf0782567a012c60f005e23fc1d58477127e13f43ac854d0b5a24dc310870910d61fbc97888f1004a070c05588c2804b188423b893f0eb2183c2a6802f11fe0eac27e85ad126e1c2443587ef274e0b5c39a815b0a060f041e1879d024613fc4978125121616c449985410a3a1d04963833f069e0092384c5690ada24cc93c89268c430f0c1e08917102e24cc2d8c477127e1d6427e802f11fe0eac2a685ad126e13fc497951f0b61183e1e083c30dc6569a2d6c54d08ee24fc3ac84fd005e23fc1d583c10786159c0e285392516215c42f8869277a569a2a6c02f11fe0efc1e0861d0c42188c49d9591124d11de28384768a0700bc47f83bf078202e405e88c3124e11b4a9c44778a1224dc0e2875d07820f0c4958477102e245c0ad83850dc6140c48144779256142449b89330fda14e40e2875d1d7e4c6c945402f9206) (q (ReplayFast.packedGroup 6 0x8a41e9852b16f90f4e2b88bbd07122cba114cd4d0ae215d46c98d8f0852107c6c38d8d1b3a129c2879411173a2ef411487011a6e368407a91430d460d4c91b83d31b1111f645b80b30ade15c4460847d107e363c214841f1b0e1ef46c6447d8ade15cc2b88ac9159e11f4560483f8fa2230441f856f071223642978b3091b315bc2b88b36918322dc3e88527035a06d40ca8d4d016615bc6c98e0311d210a420f8db928ee1c1c56b8bc3052e12cc65b93031c4922de3e88527035a06d40ca8d4d016602a42b787e9116e364c47488d9158223045e148e98ade15c45678bd707122cda46cc56f0aea14bc46bcbaf08ae274245bc0a90fa21fa42b785730ae215d445b8ba9173e2e9245bc7d101521fa42b788b708ae2702460c389166122de3f4883f0ade15c42ba852f136d20fe2b785730ae22f3c5eb847d17851fa62ba87e90a5214ac5d1845b13891fa62b885750fd2116c5d547e9937e14d44e647d18a4e1d1439e87248f7b143c2538bba8ef732ac2878cb68ef351646234773a5023262371c5730ae235346d1959514fd1ad600f80828d430c0c64946818d023214623830318a51a066758d570602331a33cc05700b20d32327c6710b69176e2dd85bf198d16ce6dc85839b4634f228bc3ad0ade1da437685de8a2b19642e087030bf61a3444291690fa21fa2201c31115d500b62e384b30e021de4445401b920223a400d85150806008c0f181dd03be00b41528f5f1fce0c0c7ec44038036078c0ee8403029a0554659440383ba077c038825486bf078c0ef834f24a90b7618c8efe85931baca65402983c6077c014402d83c607740f090071ed60c0c80b401b8d6a230400d802d06bd006e00d862902be16cc2d086a10e32192a15fc46f2af900b601681dd0213077c12a401b8036230422b8924820f310c8ae8ce28037006c16482dd1182042449a88d7038e159c01180b902be0de41d588b7124a245431187bd11b224c44a0890102ba14b497b875d0b06041c9164109857e2302083d453107e215c28b92610bf2219c34086790ee6100c08481070bb61dea16ec2c90036235c49a815b11821ad449282dd02f2250216ec35f038e008c0af837905461d9c48082dd026624f4327876124c610ac20f83d7253224a449692a912610b760ee81df21b10afe01182bf11dd0b2600d815f004607740ef82c911820d7c49288ef126a15b43118395073624544a089010dc61d7416e8909033a436449e42dd80460eac0f181df1a720b74496893d0d62483c6d7401b8d6a4ac400d48e986be230200dc41500350d7e01182c311d1006e48085a10b66006c28486a0805b07740ef90d91311006e0f181dd003611c4a01401b805a006c1af406b80d650da04bc0970c0e09f24a5c1c9032925267d283051ef5251e06680308f2b071c3ca4945892e250e22594948fbb018c3ee451782ba071428b400d88ba5262000c001001a044a49fcae316362c3c3f08b1e927727d44ff8a030fc2281a40bd3ad084a205a49cc7490e761b6a49bc2491cfa07fa499c30703d524be14c91628bbf177c56c401d803a493244bc01d112d24ae00e9358924f0074687419b803a066a413c01d104d119e00e8466924700744cb4921803a4c4248fc01d2215058e00e8162923b007496b491b803a551a48cc01d293d149600e8524922f007498e4913803a52f2488c01d2695243e00e930e921b007499d490b803a4eaa483c01d26c9241600e92e8920700749bd48ff803a470a47ec01d242123ee00e91e091e3007498a48ab803a22aa473c01d24ad22c600e88b091c700748f348e1803a472246fc01d2299237600e914a91b700748a74031803a00c22dac01d0b69235600e83b128e647449bc48d38e021632468d1a30b1a43a438090e48ee7078c0ee81df06323d721e0c0eb0cb22b7a0d9c1b3078103a60e280e880f301e43b9422f894e08ba467c37929d523360048b14919716fca1547d7807e1f5a464c0cb13051c362d9870c8c3b0a3430e425f8b66097a454c169115100be01f802e8d5b1bac35648c78b7e30fa462c24b2aa5123e2a3848e8cbf023432f4011802231b2461c0111b6122fe0088c2a917b004470348bb802233ba45cc0111add229e0088d1c91430044657489f80223832425c0111bd920ee0088e008fcb004470947df802237523cdc01d0546008c937475b838e38ba386c6c127851b963ae921a8dbb521ca13461d8b8a26d22cfc66316710ece1d487e485cb1d844f9425f8d820b920afc1e103ba1874011815f0766097c2cf46b58046230416389388c8703148ad461d82be5294477837b1201057e0f181e102be496c48a45af8ed24bea273c34f066d0ecea5288ee8593008c15f88c082bf07840af84e703ba077c164815f09ce07740f083b30b3f54547b643b3854a008a0afc94109ce0a0c0f181e1071a057c1d988d68b071b7437086e329d1139e27385831a2a0d542cf42dd83c6077c1a882dc8b3f24044a080230b6616840ef81e1127a1a8433e8ff1054a40822c1c8ef0b0623bc4a088c311ae0e2c4804583816652222afc8e91272008c15193ae89cf07740f082a1290a008a164cfd71ec20a347f7402391fa077c0f08685004500a692a88e6804723f401480230592139c23c42c9859223a447e81df03c2473c49c8d1506aa17b449e451586823452273c1df03c2) (ReplayFast.packedGroup 6 0x23a626c811491b300b408a873d0e96136436d48c1835a06ec038802d020a055a45bc8b7007a00e45f948b798c600d460d483f99b6039c1768c22907b0a346214813902620f462c830718b920f618683131ab5204e6498c470612326a3f4c30f191d1dde17c82f5198d08e605480b31f4d042e14982390215079e8ca8418805b05540168203069a079c1fa802d04060d3421483f11859079e016820318d60d3202ac77717f20fbc650402d82aa01540168bf903ce045426a817b87f6328202ac1e7022a135441e81e7080208b40168115094a15cc3a585710aea13040aa881300aa36e43f48c1b0cca0fd46d383e31b3200846d682ed0a1e337453440558b7e10041168033022a12942b9857507da512c1fd8801184230243d783e30cca0154010817a907b079c08a880389b2165a3f8c52b13c11fa665088131a791f462b985711a8a35246f8477b8ae615c46a98d491c3d1a36346859522c919d6a2592dd067111f666385270e9e1d1439e856f0ae215d42148cb10e3e192466089b90e0218fc054947483cf35fc51a8231005a11f429387450e7a1c7c0f38cc10c821c04544854d82aa09520f3ca3508fa19d40f382310ade15d423c80ab0152038412a8a3305261f4461d41e78a4e15bc2ba842f1c4e079c4dc8647015602a4a30854d19820a1469546758a4e1d1439e856f0ae235fc214871f0bb632c470782930c821c0456d8bdf17b602cc2968a268bb710a40df856f035a15d44dc864701ca02ac05492eb28c215341f88de48a9b1cf43a285270e3e15bc2b882930e02519429387450e7a1c7c66086410e02289a23ec5db198e11f46e58d7f0ade15d42148e151c6a26e43238293015602a4a30447d84760454252944b10161eb401782931c690cfe1fd8dca805b11f4127854d098e06fc3a782b90cea00b43a581bb022a149c2708da3067e1d1439e877b08a21c7c32587d107f619043f487011b951fa62b9857517a22ecc58687e116a91f461fd8dc48f3f37f4697864105120a943dd477b898e045429384e10a4e15cc2b88575085e38ac04785ab0946008476a8eb2805b131c08a852709c2368c5778c411836302401e83050cb200b461d46759afe19d2371c1bf0ade06b42ba80e5137230b233ac5270e8a06fc39e856f035a15d421480e50e3e26e470a8e0f0e0251c22e5c97512de14ac4b8454da81a11f40d68527036a131c0ca8aef049e04543a284d50dae15341b987d117c630541fd8d868a9b149c3a2873d0e4a208223ec1150a4e1d140dd873d0e9611f42e781ff23ee006428886d7067e20849d08e1088fb04543a581bb098e11f419f85118a0e0d5a23ec1150a4e15cc2b88d4923fe138222dc5bd007a0f1a1d9cb532315079ea2b8db2822b079c2b78571022a540a114c3ed1ac9079e0f383b30b9a08a42558cf0876708a425384ab03ce06ec3a58c63029a35840a58c1b08022bbc11a820319420cf412b91431a7a0c9417a8a428453079c6a882291b7212d463a814b07f630c2114d38d03cf079c29387450e7a1c7a0f3c11503ce236450c41e78ade15c43ea81e70a5214bc51241e78ae215bc3ea8a1f0a6a286a08ac1e7045204546fe88b70a4e1d3c3a2873d0e3e37dc32587010c822f1208ac229116e079c41f80af08fa0a0c0ba8e271c56108c2cd85ab22aa48c422d83b3022a03b468f828d1c3d0ece29380af08fa0a0c715859b22aa08a439e87450e3e107c45b80a919621fa41d94115807a172ca25880b0f22045418c8d03051a38d222dcdcb1b72371465087011a2d08a60f3883f1aa208a425584b51be2108c6dc42299aa202a423e857507662304114829328ee107c70789a508b62d9a114c229281a079c655841f084632c41fb8ca0876715bc5bb41e783ce14442a683b31181153637181e70a22149c11487450e7a15c433a854d165e14ac38f8b328ceb079c28883ff0cea1dec460467583ce14442b886750a1e2dd233ac5270452480c0199243044a16dc39e87450e3e51fc0f38511077220fc054847d1c4a387c6dc87010bf2462c4ac8b33138a200c404879f0eea19d416685f48dc7079c28883ff0a4e08a43a2873d0ade15c45988bbb0a1e0ecc2a68e2528ee1c7c3808bc28a9b15cc2b8849b26e61b8a288c83f045212ac45b8d51281a32da1d9c1e707fe08a46a8940d0ef5079e2b785710766079c172c5350a5e2e220f3c83f076612ac23e82290ade0b945ca8379037615bc2b9874b0ae20e645af8b8917022c8c186830103ce470453587f1107a15345a5834f067635246ba42e5876602a42b88529135214a42b8857516d2116c294883f095612dc23e85730ae22c8418681e716fe29a41728b8d06aa23a21d9c8c1107e02a423e856f0a1e14445bb85730aea2dcc5b38b1d134a0c64186830103ce071c05d845b076629943cc8b4716f60d44474cd811aa235d246cc56f16ee15c42958b74907f20fc2cb48c18ae22dd245bc83f116e12dc25584b51c4a4f8c6e548b7990a12a42598c7527c6318a23ec47d0ade02cc559483f831a08a223ec47d045215c429a8529171e0e6c558447d8ae211f40598abe88fb11f441f80b3158d20fe114839b155911f62b7852b01662b02114c57101661f4423e822907a61ef6563852b157d0f4e29a852915a508a63e8847d045214d429491f2845306d429381ad032a1f4445b847d1772))) (q (ReplayFast.packedGroup 6 0x133c2cc8cd0836b045463383191bd106b608a8c4106322fca0c8c1151b960c6463141158026015401682db0f1d016e8cc95508027004c016878f09a2004c99180548027004c02d8cc71b420c4c0c88c8480b704540098c9b0632016a0c8c14d00a904560098315062e0452009c01300aa131c0bd802d0f1e1d140d681b50322355c69b83731f6230241fd8d3d199a109c3268d53037f1904a9741918e8a06d4075837500260154016878f0322093c7d88045253a24dc2db8e35146a10943cf41918e8a06d40758375002600b43c7842d03220cfc620419180aa1d2c33285cf032106ee2de8c168323384462782eb003233740ff401395de0c5c0758d0d03b2004a075c04b00aa1d3c0df829b22aa47dc2cd824905723762009c5710ae6131c0758d4915de0c5c6c980ed0cae0eec2dd803303221e840dd8c15006a19e41fd80131b0e021c2118d8c837701545778317049e47fc94e8d870b320fb48f28d88832317ec6ce40eb82f634dc18b8c5280ab01540dd8d8101d6356c18a8317040103ae02a80eb0322480c649419180aa06ec6c085bb006615c42b9817b1a6635246ba8657077600b43c781d50322358425684251afa512c1148d6a832300b4216878e81d706ec02a8d8102f634cc016878f07d2324c2e98319079a316407a819101d50fa66be859b006615c42b98d491aea195c1dd8aef0ba235848c5880115e2342414c83632322009c13f4229961220020ddc05502f634cc016878f037615cc3a585750cca1004101833d22860bb4010847d10261c7424e85990b9a0fa41148d60893b1994016878f09a21a9a23ec05502f634cc332874b03761004101833d05da006417581e30b9e45540ff940d0e9e15cc3a5857508fa16d412c8d430bd111f63a281b5265105ee02a817b05fa0beca21820195de324a0bdc05502f60c141008d5b1b4200b43c784d1264508060bd820100aa0c146c08301281a324a130c25923fd08060bd810505ae00b43c7820105b61a02100c201049e490a100c17b005a1e3c16d83051882480c2e8833e82f7016c2cb802d0f1e386c02a84c7029a1a846c0411580aa1de202dc0551ab6053462e405580aa1d3c0df8aef06220c2402d8401146a0d346d08115053245bc1fa88c5188104568b183ed1b95016e02a8aef0622016c1848da1053e1d2c1a0873d0db606ec101833d098e1d3c0df82b9068610d43258fa680b7015457782f70612173c1018341005a1e3c268805b093a00b43c784d10b9e1d2c0dd833d03ba1d3c3a281b50cca1bbc17682eb0e3a00641ba915503fe09c400e825925d61fba02dc02d0f1e1f2435286651a6d0156016878f00b605ec08a820101ea0984663830b19360644269814b0242014402a426182f6045410080f500b60c3c18394411b4200b43c7819109a6052c0908c4100a20fbc6e542018eee1fa46ab417b8802016e02d8341102600b43c781150e3a15bc2b884d10326158a08ac115198e0c446234115861a0c3c642405b86821d2c0dd8203067a1cf402d86db005a2ec43c740eb89b6048202dc341005a1e3c8a18e1b18de323c1798c9a805b045407584d5005a11f408a84a5040203ac200822d09be4fac699810503ca16fc2b885731a9235d407693e510261d2c0dd8203067a199417583631a120eec01d817b181e07546b0944b25d620044058d650f5e1eb402d8cb903da098400944df88fa00b43a581bb01d61004101833d040216fc0ea8033022a12942b9859709be50648a18d611aea34cc1da944b045e196c40085f71ad511f60758115100600b43a581bb01d61004101833d040208b42df8115094a339418693e50f56039c8fc8a2b1846199441f40eb840216fc08a84a50a4e11f4075823f0bb6041418693eb09c219d42c145db81d608040bd85970bb60c3c0a58c408bb70804075823f08fa1d2c016873d0db616fc08a84a50cea50746e540eb82f600b460780eb0296165a075c2010b7e0454252802d08fa3584a25880b0f2200fc293810501d613846d18d3288fb08040f2847d005a36043a7873d085235c432485da88fb23042cb811508fa4bac10085bf094a08fc18688c727d64f943d480ed10fe2364366868f0e021dea460c4d7022911f63a5802d0e7a1b6c100817b181e3104187941c840300b40dd81ad08fa131c0ab88c127a200b4460847d15de131c1008527035a06d46b0940d032a361c184817713f1230623e8aef040200b439e874b0db623046b091851b95230647492eb0e9600b439e86db11822362474c02d25d6359421483f11ae123666f4842907e23852460d18515dd11f6100817b17f232849e8847c840305ec100803d15de2302100c17b040223065fc92eb07da329a100cbff15de131c2de8115094a0f1c4058791078a00b42938203040213846d1923f25d603ac1f68d4081d700b408a84a501d6044c17b83051b010806016874b03760cf457785bd022a12941e3880b0f2205ec460817704021274075811307da0bdc60792eb1ac91276a068d368403173c016874b03760cf40ee81150e9e15cc0da85750cca0bb41758019004208041f185e90b6a09c49d285070939230608880e701d603b4515953d1a9505ee4608597005a045426b817b07f635820bdc1151182165c46c84d715de23a44778901061e05ea480c8c10b2e045426b88e9067d23be59386cd067d) (q (ReplayFast.packedGroup 6 0xc74365897b0f5e21b42fa896f0c8e19e485a497ba8ba32e4757950d217925c6387895726aa0a441498285203e02341418971085242d41f683fb217a3abca86826526f20ae40b089758856257a4b8d0cb0c9a0fc41fe89b9217a3abc27f94da92af0a441498285203e1c3c15582ad12ae25bc85a842912de42d486583f1217a5254211915a92df0fdc1fd90cb01c23aba4a1c423128525a6020806126f207242c1495785260a44142901f0e1e0aac04683b102be0a0c4ab8429216a0fb41fd90bd1d5e01b4997804126f225964908964867f023419f818900d20eea4abc29305220a1480f870f055602340af828321960fc41fe90bd1d5e52544ab935092cf0fec7524965839221ba4b1d07906323c2a173c2e70b69258685c8ea907de42ba4afc04103521e6c4aec1170329255e0209379127b23742b8470f927a1c3c4ab829512ba10a47f5495d927a255c14a870f12b739941fe8fc692af24f43878e5912ae10a41fd8f9692af24f44a8870f927a255c14382951eea0a0c67f85a32a46025c38780e10c863f1c47983f11f6d1c3e1418cff0b463e9c326846b08521c3a4abc93d05063e8c1448f6d19fe168ca91809712ae03843218f9d11e625661f88f9892af24f41418fa305123db467f85a31f4e1934235842911e640aa4aac287052a3dd24a9c3fb1cb1053e0a7813d09b525467ce894987fa396249ec293052224f44a480e1129f3abc21483fb2169252649e8293050a0a44141901f19fe168c21490b505063e9c1fd8eaf08d610a447990b507da42f249ec29305220a0c4a4893d012e548c67f90cb0c86168c1fe83f11d5e23cc85e4949850625063268fa6927b0a4c1428291203d24de19693f2926b1184591493186223e92496c1c1044524a60a88925827e028a48ac9210145242607a803092030174a5b48ff91c21c7a477c345169511fea698a9483d311fc0f448ed88ce1482474c2b51f4d238e0bb870713f92366093810291af0c341888fc891ab1c1c382912891830b0c57140d98632036245bc5c90076351a457d1af11a52276380873281b3191406c486b8c8a234a41fc027125518de31b8998879b0f341764813902611546b34813965a117c59548038c0610620d9c51b036518662fd86188fdf235c23095568fd32b3455e8a9115ae1c2c55243bd8b821c041de88d28697195c1a547d1a3724a846a447c982da00c23d0c0a70e3e2ed23cfc79f061a0bd4783479f9e260c048214417882e147a3c7c0fb00611e260b6877b82d200c23bcc97b08ae1184539477783524b6a3aac3af0256028a3a7d34324fd1d2ea4083708397072c1df4745876204b40e4816310de055c03f89208cef073c06180a28bd719dc4a48ee088a7114c22f845512fa17ac5394453950625fc22985eb14e91cf6139816d25e645ba371c79b05751afe0348065014519be080866f16211a8614d8dcc8d03135462446798852432a33ac30519f119a626e93f08ccf199c3348f5509663cca334c4a709523ce2333cd251eb1198604980a28bef0ab4a7c45df8b8a07aa035c343148d004e009806a8bb7004c2ef45b3802621aa2cbc0132921160e00988d48aeb004c4764573802650f22b8c0132ad515be0098c7a863f004c18f412f802604ba274c0130d7d137e00993ee82c7004c0b144db802613a2263c0130ccd13160098660897b004c6cf449d8026408a23ec0132519109e009950e8803004ca2743e980262f321e6c0130cd10efe00993888777004c47f40fb802603ea1a6c01323410cfe00991968453004c44e41c1802648ba0ddc013115d06d600988e2835b004c8ba40a780261d52051c0130381026600980a30132237405381c90762030c0e0956b1242083c97040eb8586269a019c44b17b900b6009806b07c9004e11485750ae603ac6a181ad002600b43c7873d0e96165c01e83ed006649640aa86db098a376c25780ed0f1206ea019c1ad0aea15cc0758d4307da08a42cb8013005a1e3c25284d1097a37a40198dda835b06b40da80eb005a1e3c39e856f0ae61d2c267850b02aa1b6a114c14b01d508068d791a283b3119453941b5a71a06b607592eb1b4e06b41f88db281d700b43c781b501d610ac61640eb836a00b43c7842d035a03aa0dac4510e9e1cf42b78575036a19444dc41b588a22c2a0c8c29b22c505ee14d8cff0b3647d208ac29b23ed00ce07683b28027004c016878f032600ca075c3fb1b6501562678c48806701540098191098e165c0ee817b005a1e3c3a787450ade1d2c2b880eb094a158c37d81b503b210842e8916328c617a41e78283053228d4019860903ae16d432a8115096216ec3bd87d1077246a208ac11518820fd46f441b58322131c08a817b0ae615c40da8d571a92491a0dac191098e165c0bd84b1097216ca075c1b504020d340c891630452371408a819122c6372c0bd85b30cae0eec2dd8033005a1e3c07584251a2636b414483be845301540c884c729aa458c45b802d0f1e0fec61d864101d610946018c270512349a100c013053e06420dac1ad036a1d3c39e864907ea1b8a0d6c02d08561e3a0c8c055029a00b43c78191035a0fc465883ed084e32820d6c19100aa05541fa81ac836b055402a4191840206d497581ad03b20fec0c841d9805a1e3c2b9857503b10806016878f0ae615d465392eb17f20fec65081d999aa) (ReplayFast.packedGroup 6 0xa8c011831d0c5e0fce00e893886d70a0c0d28291049227f415a42cd9e6e0fec7264291834a0a1c1418abd154a0dac55e8a91050606948b182a300460a1c1cf82cd06c609cc1b48a3504b20114148807b22aa237401882af120a166408183f314ea15fa51acabd034a20fe025897086d72af414181a5050e09241a78355293620fc18e82b9036e032c0e482a30046058c1cf836b04e60d8c1d8804b240600c42cc841502061dc405384ed14692af6548828319860692557c76505912aae26085a6907f0a0c143839900960a8c01191550b36001c41f827e95230694143828301862a44552839d039e012c4924aa58732280e501920285230114125829122a92a461438283292525a6263895181f6487238dc71b014d15fe9aa82830afe3dc4282849108f23884217457f85064d542bf841512a115fe4b48479137214d42bf4a7f8852069a1d1c369030a0e8a53ac193237d28d6013812726e2040c05384c70d9128ce51984b5096e421a519d0830972429a514c4b31e2d285e5e08bc70a72285a511ca290a6a288a518c5db07c928ae51583fb07da3912515ce4307ea3cb24e2cf17214e12c484f46c58d8a1b042da49258546008c1d8827306d22374051458388ce148a0d2c583034a27141d8828705060104a6b8a2b04a628cc0c5850914622492301c603014d28ce1518023050e0a0c8df800711fa24e434883a48b070a0c18e81a5138a0a8c0118287008246fca398923031600845158253082a160c518c969019e0aaca228479057928ae0aa81a584b60d540d2825504b627141d8828705060c74a398a2b030a289c155856e94570ec41438283016a0e740268a2714320aac1b4886f265d0b364d882cd173106960d481a504b60ec42b7496992d22e424e2c0811389289e93294950dbd28662ea82931311280e2cd921e938b271412d828313fb0d5418e49c5850e4a7ca3982a300460a0c04c839d06d202944e249f3897212dc87c49e188f20c824e9cf8b07da3e324b8c2a300460aac139893c92df211c1fd8cb292d30b344d549659f163e4425a8ede92c3165c081495782061e6a3a2c36907391b4e1b480a287e706c40db879b297247521f5c6d30db2029a148c00705710a1e1488283050e47da19fc961067e3a941f58ea2867f0fcc1fc90aa852b11ac1f2428785220a0c8fa8dcd0b36001c19f8cff0e8a2abc4ab895f050e507c36690d705124082143c287052a517a4afd3b71f4d255e141829123ea166c19f8cff22c6257c4ab896907ee038480d495f850e0a5481483f707f6406c0708e7e8e8b0a0c14891f50b360cfc67f9163049e25a414382951ffd0cfe3a28283052247d4003947313a616648b1895f04964d5415c88f3067e25324afc28313a60a448fa800728e6012c05a91630b321d144af83b102be09644b4877f041e0aac4b283e692bf09241279355057239c43bf474585060a448fa800728e6274c2cc9163052a1d14326846b12be25bc125833f057125be12c94951311257e124824f13c11d1614a82830522012c8fa800728e6274c05a85991b9a458c4f987450496248c9aa82b902c223cc4af833f0ac225c4190896f06162c923a2c28313a60a448fa800728e6012c05a89f30b32458c0af82591312083ca4a83e7019e1d124f9c283052247d4003859922c60924127935513c30ae4738898893a70a0c14891f5000e51cc2cd804b02be370494f820f243e00c40b489c58762237433b49c1835606f407249bf81ca06f48fe49b7812203424dac3f720dd269e39f87510c9525a64b483fb12ad265e6088226929b25341fb83ed21712626a578ebb07da3b0a4c1ce5d07da0fec73d497592ea260c754497592ea260e1f883fd1d4925ee74883fd20e5247e48f86da92cf04ec0a380a28eff1dfc4b390aa92eb0fd485c4971a10a0fdc84d496f859a4dd44d849699d5e0a2473b4957a0320a2485a4953811602d24a8d4c126f1250e49c93b691d71af436d470f8ece192c003831d11ce1a4449c46078eca1c82156c16901450a46141870f052223ac046860712860ab44a8829508523e5c9aa895307da0cfc7cc950d05712546141870f052223ac0468607128610a41568feb27320cfc03194e0867f06c44ba9378855b0a0c30388eb128610a404682910e1e0ec40af82ab055a0cfc4ab89511f463e5c01e89691cb20fbc7cc8883193a52547cf8f9b086212bc445880122da4fd49284951852a0a44141860711d6250c214870f055a0aac0af8feb008201840a885829287181c14880e10852250c14a89531f2d250e303842901c20a447f5460791d60234387828312de25444a193550c0e4de420a895b8c9a26e24acc0211245181e387894326aa25444b7829101860ae4a86895905220a0c4a1870f01860ae400392690c6623ac04689511f0a4d543a186072a1a25bc14a8b6d1f6e10cc7df49438e1e25bc1488943052a0fdc1f8895a92870fdc1f88faf12863eda4b7c2911f3a0a547e34951852225424adcf9712863e624a8c95b052a25424aac1b10352065240bc7410e6e1b6a0e9c1d307ee0ff472d46078c0e106440b85190c0e485c40b94ef06e523ae148895511d5255e1488eed052a3b8219fc08d067e4cf2436c8d71dcd205e0468607242e205c20c45f589f64cba148c29305221c3c1518283047616fc4ab93551fde17644b880c30572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2450848d786aa096a436c86d11ae0c3c7a74a1d943a0be41888f06943b3d3c17b906694331b1419d49fd8d8a4b1a48cc36305d616ac90f43b389720eca452c6090b69211e049827e8dbf029404d89188da73b9442383ef19650c7650789f9068a27fa160d4750a7214ac50e42ada2e22292143c741063901ce46e82ac800f001c039828329ee001c03992e318bd038e369831e800f001c039828705061b7c160864d134e01ec020813f02a211ac07149f3a0fe1b348784959a35645523f1c5390fc5214e93a86db0d7a088a36fc00700e60a0c0408fa6863b182436242c18102001a071d4d70ae9001e14180e30dbe006c32680070ece192c18e86270c4a0074144c42b23ad001e07182870506214c144876b0c96001c901428990a6038c32686df00e60a0ca7b82c104b2458c4ac92f905112566141895885831b7c03980e305060c7432594f70e6e214c3268287073e458c4f9874b051211ac1a782c093e70a0c4298959850e01cc491ccff0b36480a429c0730dbe0a0c07194f70c9a09542359495085228623fed193265d1c6e263921c8827104c8ad46dfa5c6038a342c59909390f5601380d086d3131435285990d910b061609155002a00648fd83e4858316642ce946f07c909e600a801f263e4552071c28704f251fc1438279281a012c3428073233e0a0c8aa800701c64c9c0c2839d25ca10ac376817124961e843b282c10e35038e14182870d0a09e4a068073233e012c1ea91550b3633fc144859901c60da21eac73f075a1d1c69f40e381c611b4016436984f201cc8cf804b050645542cd8cff051216644e0885284f301cc8cf8c5f04aa0f54101800900e60a1c14193f30dbe023467f82790b460da40e7849c8d0b0a0c0398685050d0b06143837905821ff4a268afd191a2bea477c1c1093922568dd90f48ffb0b044fa471b850e0de4a7a944c8d0b08e41d2457f8e2a1c6a04cd3ed035202620d2c0e301ba028a06fd49709350266a8985a3093901ce03981a501be15fc3159297013250ea2bfc07301be06941518023050e0a0c76b929f0d0a1cec3a18007037623f43fe81550afd21262df810e81bf037c0d291cf034a49940398283292a212206fc1a500e60a0c76b929f0d0a037c424ca271db20a2241fc6c5014d20c63a0836706751ff61cf82e30e951ed61d882b522de01942be479580ca088204cc01f01311cbe7ca8f79060a3b7a1d1c01307c506963ca927f0ece1934315807307620a1c141808d07461cbc3fe81a48e5f0384424804108f9069614182870f2a49fc3b3808d0ede1dac315807306f24b8c9218cbd0f6a4d5415c946b14e229ac0d28a5714c6299c3978978834b1ddc1a084fb03491ff69be842924861934143828308d628641f283e3292a168ca6c8d388f6b01cc3ca828724861934214914714311e5614180731dae02a4143879505060e722bfc6330afd1e560e780c3014a2492357c05122b118be27594d0834b25e40d28a6e8afb07041104333838a070c4be42e58666029a0d2c2e514c901ce0d28287050601cc93f8767073d12464f9912e86d712d433342938cce12e48954073834a36a40d28073239e08341089273018e06c405b929724ca18ac141864d24fe4edc22887570e721cdc3b7837706d601c44188d97008246fc491841f08520404a4a8c5b23c61294149805f13fa1c24398429393a60a14149901486d706940399273239e019406382a300460a1c14183a5120a1ddc1248a2680e706946d48072813300544ac407380e601c40d2862b0546008c14382830afa0114125824f266e24ac9aa917b24d2526c0138021016e06dc9b89163074a0e7c8aa8363256a173c326927f08a246ac3ab876f120a040c1b58099094a537c24889fd0e122c8c5c98b8116962dac33e87fc81330a1c1bc850b092a026458e89fd16ea2dec5bb8b470a560d143574099850e0de4317852701321d6c398cb2311de2e4a1b5c451050e0a0c1d2837900be064c20f852306d51c2652f875b0a562e32317c62f17262e345cd852f0eb518be52f8b89172a14bc33d91488afb01cc1438283074a0e7c03f89711ff50a4682d83011e6d01ce0d28da9052206941438283266e0e941cf827306d201cc41f825880e70a1c14183a5034a49fc0e49135281a01ca04cc09927be15f45c98b8d038e18ba2bec2e516462e245a586e1112a16b2172c1c70f2a1cc42be4099972a2e6c5948b512a364e6a039c28705060e941518023120a0694124917b24fe1dbc326809926aa02dc1a08175073e458c39c948b08a20de402592030326107c01885992542039c738836b05ca27f40398b7b17262d3c5b784fb0e5e2e12039c249054628ac0398a5f26d219f459140738e1201cc08887b50f0d27f65ca8b5116fa2dc427d872f170d0b961728b9b17262e349ef81c70a6a18be370935c85cb18bc9ef82e5229118be5ca8b29171e19fc294914886d726c44d58995135e26a429586ae852306946d4825b04aa0aac1d8828705060e7c1b4856e834b0a0c0d28291106218bc1518023050e0dac12c8211041e27f451a916f0e86001c49c88fd0afe1994a414a358eee031c1518023120927f6141831d22de06a406382870096480c0c68e188513260c14489889063011412582b5000e4552317c283034a0a4414383a506d60964108857f253e45bc06388308aff) (ReplayFast.packedGroup 6 0x1aa63ace511a021ddc12c864d22f655bc537862118e211be27f876f08de12f2638c3d108a24b8c4bc8a6b08d636bc42b881d268d2bee57d92e30092254c99e808918e12bee12c8afa98e3269c4b34c638112259a5c4cb8906220be47804b899e560bdc8294b51807a00e47204afba5c61ddc5c449ff8026028c04880308d8b0724971801b1a32318c2854347868e2bea1c2c6c511650d1e1c2834713fe36d45a84c6fa3361632636c0ad013a31ae46e922a8cc3024433045df8b1a46bc2ef4c6780325282631c11d11f6055a62fc13b18bb136c99e4c5b81ea137a201c6cd0b76100a548d32522fa2a4425e8eb28e6b28145ba853316f9188639a83fb0c412c2e2388555161524d649a899498b31c4c2d943f3a5c6006c312862707e530ee61d8a2e98a710ac0ca4c4ba2a242a438290a4946741bc1fd8e90826b04d4066955e8a9315244b64a2994663c345148f1a8a37321c28d921e8e6b1cd47494c478bf6348261dcc3b14e13106376839c987f0bfc18b8efe98770e2452347f18a721fc261ac6950d3a16d260ec5c5183a07c2618cea1063238fa263c4c70935295631585f0948b294452a89d90fea2912616c62b125522be2e288af03d90ef625483bc9857008461546f3a92a1bca5b1cb6320852eb60038a2e867b1b1419e46f38de60f845d685e30679200e04788029857007c0b986be984f00e401e8e3e8d1f4a84828468981f20bc22c7c68f0b1e1a22611c31520e52d8e84e83031f1d272629989c892c7258c7c44a1f8faa14d450f4385941e2d8c1c28b9a973b2e7458e4c218602412a60dd05f07da415a60bc4ab216130569ca8faa919f127c33345eb919e17aa162c0070589304697187b9032e37025fac18b030a028a143c749050d23d62cc9282858b008c47282c511e92d5e01880f981f22d5a5d1c6270bd12e2676b917b29ed199e5c48667096e2e8a5f9c76d0ed21a8a2b9cbf517e506ce0d98572981f4a848dc4343aa7a199407e80f906860baa36dc7650db5294e33286a68c07066c00e85628bff17fc301497792ee294c2328a509813065c94f87b89807200ca24842697ff1b5c8f8438d871a2ca25fcc69703690ca62248447270606a40db832897eb17cc5cbc2b7172d2fce15b8a6c923f1d9448f483f875e20fa5f1d57527050db61b6943505e1114e228845297bb018c64a41d98ff621f2006d4fb25a653ec00681d897b723f415c4bd7a0e20fb483745f1a6fa243215bc5f10bda29ba061d3c100c24efc06182b697a31b1448e4bcf9efa3b8c17e8f968f8322043e08ce28aef4d6c48e42c18aee0b02201c4b10805145617f85148637001c18d41638392058a5afc00718e1289e5138b5e92470a7c4914919853a2462501c29d140502661558098907b171441e492ba77224aa5e6c0071b05249e2cd8926978f001c6764907978a241a458cbc511610b4600382d09753013c5d44b2d8cda2cb220bc29b198505be0b784168e7b031c39e4677876219da22ec45d25291f5e00387d6919304a44644bc5a06a006a5e1c3630b3a0a642cd94e704fd070610181c095d712c457546f182d21bc21b0c00706c10b4e00382d28f77170c3dd4285850a556a48bc1e3122d065e003819697830c4c18a8f1a9773034405142e782d20b9a452d2e3003622925dace8d14c92e7e43693b48d6b41fc78984b92139005e00b86b4972b2e7c5ca4bb18676549446f4a199432077c19b4baf84763e725d5d529141d2ea6625942c974712ac1b590f6973f2c8c1c58a0a973b2df41c58a04923b549448e4b5b8e062952173c15f05ce0dd25abc0fd014507160e2954894af05a40d249ff941e0d1c4ff470b848a3a420ceca6f14ae2974538819d148d07165ab870b12760e143ae81c515da0f5c5ad49cf85d2273c17542e784e20b9c1b94b93842e09523e9c7d3162515162a2903e971f1c2c1c5893e971b0a6c90386ee914b239c4524b89a2560a4c9338666970f236c275806e8ae703ec2b94b859d960fec87648979a2a1d9c4d3935b112e250c114801c96ff239c0534b7796d2088a5b8cb5f15292dbe3b5889696d3080c0048061264e1afa328c0070ed619425afd3ff15712d56aa782e896a71d9c3924b4f8baa28ac189877e9673001c3b58d82965b0d9c1754b1586ce137a0e5c3a503960e7a328c1970ca12c361c28aa696171d9c20287430e492c261f88ec495f7091c1198e6c95e312e425890b089cb13941d24acd875a2b3256fd1a715bd2bbe101821d038300240e04adfaa4e239a56dcbad092e4e7c1f046498c9245f4a244ad98a5e2b3a569cea3046a3fa2039c04100e600c2566c789125129e6233851e93bf29e44ef4ac9944e27e21c0c38113f10f361ba8169079a0dc2563ce9d04823e42385cb7116a22e1c3858b02938b12dc4e24ac38a6e14d44f34abf8d8617a224cc49922f10d0e1d680a280d70d0c035472182be00743904abd8a025342552c0490801124625a849095231cfc3a88648943f14a450f4a4da91a4972524d3d10db5290e26a86a28d3f16642d2869e947b02542338418946b441c1f690ee94233f341f883fd1d85100e01a84028c0b28d450083831421146e30280a689d329345218a3d14a21c2c52444a182560ebc3638ae709d2029c07f81af09f613d428d84a080d701ac6dd8b2694eb08640184a35871a0e045b24a27870e)) (q (ReplayFast.packedGroup 6 0xb0c58046f98df216ca3bdc23b1f11071e0e38b22871f0dbc1c7877a918323045234b318476091471b49b7855626da58ac247047e398a335cfa1209e0bd483a452f85c2336a294c66b0a522cfc2978b36959f44141fa8eca959324840814a3b926250b489b4a1394263732005c231001527be9c0893086db1ca4675409381260db228acbc517b50dae39b89ee85270a4c293836a89330a3c28a4389871228ea0b5c16b09312a760328ccc943718c450d409983620262493c5a916dd18065e28926855f1804157490983c62422384c75d0e1101ce1d68072943f00545c343698e720da2438c5bb10e1284e14f8b8c87830c141e049ef8e862c52390c7650e410a4e1e2829286d70f141b543e99426287c1f4466b8cd62cc21c3cad7159e14cc4f7437b870e0dec50049e9954227a429c8a9c871b2dc41c68ac887130dec1c48b64871b0e345b84d17832e23a268ac2ed05d603f490c4d138d920d321c0cb1307022a52157c2af2a2534361a7855898471e6c47e916e97834df410c87491239258e163899e9263258c6868bc112623b825e0c30b06123bba4b1c96317823e5418b8ede838f071c4ca4a619846550c185830f1f39276e4ed8a6106fa279a687c67b2281308eaa18c231f1d19760e3865c9a1b0c34183830f1e552e265c494548dc71d243714d09809e1002681c0f905d12eae5d58b269a0306f43a8915a99f33c9c7d0831921a933c68ad84490c620f9a347c68f2371334666884b709523d22677c1d101f12a468a38729152133b65968f6711dd033622584970199270e4a3891122b526ce4e18455136533ae223844900ca0d72659d40307fa32ca66dd13f00612f965f28b9899ab334488f84b11e9533467a791230956449a666c2ab0435331e28789ca986f083c4864b1180322c442d28c36998715144a645858b0a1dc2638c4b718e1330685d83ed216523e647c85bd23b132f64a3844c93373c7418c90b6933326644cd846116792666231845f1331104e0188947082527fe04989fe99731a4ca86935502650e8e9e983a294af0eb452b4cb783ee4fca658d0e507da43fa657c319145532ae1f68e8695b734e456d47d3a88e0fdc3e94ca78d063286ab189b083ef49940fb49c7938e032c06783e2993722c49618be098eb3cc41fd8e4683ef31d4a4a859903ed0ca6a0383288927124c4ab40678122019c0684b55a826165c1588b5495872b0c2b244939162124c5f04131916204c45f0c79b0565288e1078030942f08c41228e728a77285c51185370a762f82649c2450476398a1ead1ad08020f540904c91848a08ec72d4797951e1e5c2a44c8f807200f471b4c8784aa0d449f94b57840600240f082ab041e09ac5ab40ad813a02b40184c85a44a42ca63dc255069e4fca066c449088e03348514bb989d6127a198c6bf06622ee20c0d4ab2a822f94167818098eb4994a4a88b12b0a0aca5cecb9d0a8a13a43334c7189663c72636cf2b096a42da61dc20d04a92fb61118351043d255e15981b1036e255a5ecc23b048a399a5c7c79b22dd2cbe1fd8e6693b70e2c4ed4afb848208b473947d387fa3af22a2c7d30a8a2f62548c49704365314032844e8fa71f4c5ec49db86fe276a53bc38b14e125fe230845f12fd251e06489469467019422645dd8e761772512d56d06ad286e1ed8abe93c70c4c18a8f3893bf4d7c354866d270d24ee375957e91f316f48ed48ad9d5a0fec85942dfa0b2409c87982df21c919ae599852b165d14d647c8b7c8a5314a429a8b3a8acb277c53b44e99a5a41441b8836f0cd6459a1f9cbed1e4d0fa6512852f14350d1e8288d2d237108d673382351ed1071610c812b02c648aa08ec905245503a6074811d07e64eda08ec8ad023a071405983a0838b03a44f185090a0218a455e89390c5618944568259023a1dac5f592e300362a443bf84512ae24a2463681c4823b03a4456811d07e6159436883e8823b22b40748beb25c6006c08e839502ca31b44f187431bc224e208ec8ad04b20eb408e80e90ed62fac971927f0a02141c284893b13c61d0c3148939097a28cc72884e90baa0c345158147027646b41a38c7894670a6437792892482482249dc0e90a1214043b5927f075a2fac4f187430c5212f4548877f08a22e545c7893a93c74edc0744965862221ba456cb3901d121be9b483fb07ea43823e2c019004e4ff40fe46c58bf2307208ec0e90ed6192c3148abd0c4103a607480b3023a4b8c00d870e823b096463d80e90d8a047408b8c7904b252347288c3b14651b160748d01039249043bb886f0d8918be3e28b9a88df2c745a3834516f5042e29d89e281d30f0c97180e9028e04ec085876724fe55bc4d3864b236218a426c9131235a0d1e0798574821709649ad88b300d60d1c32692e304b211c420b91cf29ca042c310434784b203a408283c31ca21934228841f08e229c44ee8a6b0eba14e47bf88ad2a8205749508a68821731c453740e995f60f0c074876702160a7cad0410b84b231ec57d80e90ece49fc680825907864b8c00d86390c9a55bc9ad864b0e4a46c411486270c52107c14e8c35176a1884a5a89650c5e40440858e9d2b3a3a6a074cd0124822bec12c92e318ea105c14f864d2ade4d6c1ba88b3190a0d1c53889dd2a8229740ad877f01d211bc5354c85a9ca55045194c7584b231d463dd35b1166) (q (ReplayFast.packedGroup 6 0x77c0ee8e6b11c90306789907f095e425a05fd2e3181102960e780a501ba03944e091c7264e02fc06080e30eee0124484926d19b6096c8fa868504b1038e0e7835519b503760528029039e03740d281a7036607748e993d701c506ce0d381a527262eb20d3c1a504a2037401481cf04b2080c00480e2834b10a4052814d02820d541a991f7040a30448a3855e814b02940d281b30396069c52641cb88e6069405281b30052073ca468f6e836706940529393000e28e497185ed146d06960e780a519b602948fb814d005202940a08357085211cc236850b034a0cb460841a5840a34e4a4a855e81c72a9436f40a5814a096412d80291892038c27f932f1d6611cc071c0a504b2080c004825b009600a40e7850b1ede04b426d80e3238e4c9c5b48909093a47d2071c1cf014a096c0258259040600240148f6f01ba1002052c0a523ea16648b181cf01c611cc1d140e3814a47d42cc9163039e0e8c05282491b9a458c02581dd01ba00a4285814d039e026c2158007155a199c2758a1f27221e3a052c34f04aa029427f932f0e8a3acc23980a58282073c12a834f01c6471c10786770e8a00a40e782030012136c0ef80a5085611b4018949514ae03fc1ce91e326160dea071c34f04aa1d14014850b040600240a0814d044a31ec071822306ba168c2d286c3018633fc27a866f1d6600a428584f5039e136c97180dd034a06cc07d91670b0a0e7419b40e38e8a080c00481cf0182072c07180070869072e9528007086a28ac2ea89831312072c01d8bbe8e8b00a40e78cf3085216648e38b768def0434515449d8b32464c24e46d3a7be21ec55045eb896a305a2b9c1df00da00c2229c369014d0cde393925b291d0b16841885f1e2d08de09d81e1035a259c3e4831e8213080c00485592482127206dc71f18821c9a062cb15158d030e2cc902c80f31bdc99a93ac80e7199468a40298152073c03c83af0256136c061807700fa020406d80e100520774018807301f203140aa833b150a0cda062c29b0f8900a6061815500f213ec434814b0a0a038406d808100fa01dc09581cf075e136c19180c5094a4b8c06986dd1ea2001c11b80290062039c07c833b0e92114caa5879f03d1030e05580c325c60b140618573039e01e409583af09b604244814573818601e409584fb075e0314608932f0abf47dc9718eb3000e065c3dc80dd034a45bc3a28435969e2a52084d2e3182208643dc40c380f204ac0e783af09b60d3c21a835f1206084c12c40798156042406d807d00ee01e40af81cf0186023403988dd0abd030e0848081018630422afcc1d28f10426055810883470964997877e82d33cdc18b90fc823f30847cb410980f2057c0e78109023e046448580e5021205a4980859d0d52136426980790e4e523409d814d0a0a13ec0af80c5039e114412c8203265e002426d890308da083c0d141698212141c0b481bd829a096a084c079021213ec06281cf009645542cc81bd074726fc75941bd809645542cc8dcd08da55dc1f0837a821301e40af86df0a22031428384fb00f24b8c12a932f169e001c59385ed153d01e6084814b015601e20d1c86f1312188400387e903461c0417c8e8b07f6416203cc0790a0e05a203cc07909f6096499780c50a0e001c2f54109815604220b4d2e30ae50426084808101b601f403b92e30abd042603c9241124a1b7a03cc0ab00f206f40db81cf01b613ec0d883a301ba0314759407980f202041d2855b021101e604d807882130d5c1d2839d19ea333203cc14d09f614441ce83ad039e05042b78f670e8a05a4072807903ba012c8aa824900621664a95846d07c101e60a0839d074a1bb41aa80c5014a0424018841f0fc254ac03c82170da630d409986088da71b4c0038a948fc34cbc12a46e38dc622ca19bc3370676179494344598f3e116213dc27b0b4649c22afc39d0abe2b322f5c47f0c411466553837d13d50dee1c6877e83fb1c0c4c4409581fe02520f3c37b0701068e54b8a9b15261f845454095812a14640f340c58152296c03e8081018a174405581fc818b02ac97180c514b60204162807701b6141c03e81cf013600c40d189d7278203e20d1c09b0792296c07084fb084601dc06d8cf1097e135c09f85070a0a133c971808100fa031426a81cf00e600c40818a190b46275c60e92b30676068c92589310a8a204c5d785ea943302049718a19183a275e73589d694e713ec6a14a5b839e031453f864e924b07840f184e502bd193e26b81568c7b3a741fa908a8c5b16fc2dd85b91fa9031621484fb0a0e14140aa81cf018a02ac66d40c582aa0d3c0e780e5018a02dc8e392e31a1618f20d1c1a3074a0e748eb892502d229d415d45eb82be108c25292e30bd6296c4098cf10c8654e41ef87490e8618b41e4864e94b73c8c7ce93eb209918f652d85ed0c7a46724ebc00713ad296e5b68aff169a1f845c14a41948229ec52d87e114e5336e97191c70f7133363768f3a8127028c07c8092983b02049df9233018619dc2d18846870f27b41c34bdb836e040c4a348c1918226525d2d0b720960c1478e4b8d8fc651425c3c03b18392dc61069354944f065c7d383b1014d0e36513838c9593006c0188ac901692dbe04480d096cb12ac8404b3f8332328433d92289587159c2b5856d17492a163a4916e82172b0c0858a84966f) (ReplayFast.packedGroup 6 0x63e506956512d901de059865100ee0224045896680ef1e740fa829b053e012403b841f037e1364abb8ca10f2e053400d818f0a0e28720dfc14b0852012414d829f003619448d68147071e34241ea843d0efe06fc4c44077a8da1e7414f8077235a052c0a684fb09b203c6abb8797034501de03b879d03ea006c024803101e203cc217801b0ca205340a3814b0aea10444fe83f90f3901de3ce81f50536006c024842d084a01dc3348027085605340a5818f07f309649f98eb2831f0a1c5d84077885a063c547829b053e006c02484d3235a0e3c21583f9029a44f438780772a5e1914842470fa0de412c17c90b687f32a3c3ce870f24da0d542848137227a55640a5845f07f211844d0952f05b23a0a387c199151e48a433f870f029a052c89e8a392a5e0bcc32290a894730fe47584a1d951e48a44b0867d20f1277e1ad8ae090eb269c1d887b980521e72328c029134e0ec43ce814d0296002410182588b0b269c3ce44dd8e9a00a451343d38012080c1294385989641e483a870120ed0a06a05828087070f4c56c8ad686cf16d410a8384855f013ca1784dd0b9e3744048937e83270e2459486fb15520e0c58940c1888e0abc22440918052006c0e4809111f60efa048c0b30052030404880cf1f4d046e0578ac8818302442c2959a812302cc2c286510122030405985850a0e1404284802913723dc40c981cb093e561c50e86f102361ad20c9c9bf039202440b280c1032a02cc2c281930de21dda0c9c509005226e428083ad1a860554aa58f51032e561c17b831118360c841b385b28183064c060411b8a0e046a378c0290bdf0d5476b411b989200a43bb93d10bdd030604880af02361e6c0db85070a021bc424f80cb07c610b405985850a1200a4354910f13723dc4ac380c12a960c244a646a982aa3aca08dc091013e02cc01484ef0eee0d54a7b4091823605941d68967022e1e6c014801b128e063409d81c9016615d443a806517d6277c35485ab012116160b283ad0052006c51c87b9147211ac01481c902ca314c2c283951f4d161651c841f0a021612258d0f521fa12c479b4a398a1200a423c80b316711ee608b811b0f7128de83986cd219928ce3c49218945b2e34a964899a62e2262385c2430e1519ee54c867b1541287e32b8c7e8abf4cbc9c1855e937f17346a74961a4522b2c54743b386220eca4afc5c9006e0c3c11e81ee8fbb26fc83387dd07fa3a3a3eec02912be25844df906707ee0fc482e90611ff61f7250cc0292af51f5e2e2800704021f5a4dfc9bf085241724dfc96112be0fec1f68e8f20c23fec3494961937e41b44b0906114320fc48334a198852287a4b0ca1f12c2108c831895f1f0e08ec00391a510e6286443e4a1f92be3e1c11d85bf000e417401787a72332468c1f6906320c20fdc64e9066943345b43d6949528b610c48b0405b80b61e9a4ffc06113e3010404149e380c2020a4cdc1471335270635e86da933700a462f495f8e1e0a7c387916320ba012c901895f1d1e35541fb83ed20ce418407091ab29ae10f4494495fa2c6257a387c9c120a6266c824870f000e065c54a83091e1252348368641156a4d6c9db933329a51c3e4e09053133641240ee8007152a0c24784930120da166c3208ab52ade1c3c4f88aa89383414c4cd90490536402c4e0905d07f60fdc1f68e8f20ce41840708b3503ee052c7ed8f09054a37aa4e0d06d0c8227044ebc4290c992706829906d085a41ac3938707173126fe320906c9337055474783fb07fa41744b0c42920cd257e1fd905c92a3141c1e7859926c524962fd85f9206105160c6814502723172487c5fb178d0e2e4ee838b148d242e43782251216285c24b81f7044a0452485c23b165e3242477c7671dad23961ab8ae7237234e2451c6eb0b6521ee61f94b11e3521a658992b716411ce608b8e88804b1ce4012484f93c60cda41ec691104d204e39387250186173c47047e9898e25823e4d2e311de15d40a080e881cb039405147c5909e0f1a3dcc94712cd1e7e40b871e8f1f187441e46878b920c3c34381ee8e8b1b5c9bf47239eca545a37ec73f0e8e1c8a36fc41508f11b0e2ce859914591a168dd93ad26d919de0cb895e8cdf080c00481df17f117be5cf95868bb720041e344538d461c4c229456596ce2dcc4518b468217042c2b240838052020a2cbc18d0092023414e8029016915c62538206846f029c1978596812304ec08d8117039207842b8801f0122058c11b457184fe09f43cd85708b0b271c3944579860a1bf22afd3f31466088a28cc0190042020a277c05d01a112762758abe88e715cc27989fe85cb4d5431a82e488db125c56d44359d620fec85b44018ac21c9a1d1c373281d0e062168726866f266c7cb425187fa0fc476041e787fa2c220e7cecf07ea44220e5ccd119a906ce657886e834f246465b41a589c213ac3e8412f83ce14641c040e589de2542071cb0d157103766058ff88153143c0834029815200a205fc5db07cd02961228eb68137092414d82b28103205c303407d8dda181a03bc30b05e64172014c0ab014a02048ee80a501024b8c2bc81cf01c6001c052814b027e0554040807d00ee03745668029040a136c487812f183a39ac5174029814a01f403b808102aa001c06e8acd005233cc04d859b04fe02fa071c0a501024b8c00385ee81bb)))) (q (q (ReplayFast.packedGroup 6 0x21bc18b8a2a819b03344dc4903808e278a452d1e90b3233da451c0291669214e4708724908712b4237483980420064041481f8e86109440f94488fd31e4c6878be48fcf00140f847c9a2d20d6413343698e920da23cdc15f1465051632881448e73170c8d143bb8ca20eea2a1c7690a851c3e09387388e1701944db436b8e8e0daa384d2e30036080c004876716fd1976014865c8dc70de45ce46b588c21c22198c3af0661190e643825a879b0eb41e643698e9a0da231bcbc5184518c6a0a8b548be3155439345ad803a3cea2a1c6eb0a8516a61aa88968a3b55bc971801b0ece1c7c34a882689970144265928483cf079c0e74517895239221fccfcb07f23bbc2558fce87f312a425b8ee887170e2c53843db87ee390a1c7c5bf0b7a3ea219ec28d202d0b5e28283ce819318c4321844b128218c4321844b019219343ce40c98c9a18c422383db0c86112c064850915f22a3c91485e30bce0f4466e8505026e25840cc92cd108620e43f38893193217b42d68ca10a2e2d82064c631088e0f6c321844b0192179c2f18cdd07a22be4aac9229026e443496688390bda215c9cd89ac819318c48ad80c9036e06c422383db07be179c3218d01089616a42d285a30b320d54129833d04b207cc4a88a8f0062141c0a5819905ae0e3c28e86ef0b661b541fc86ed0fd11476547822f021a0bdc0c787dd01220baa1c7c5a90b4616643398683123e328216bc631088e0f44321844b07b62be42d185990bce456c0db85a9067a04dc96688430fce066454781b11a0216949a982d717b6126c1fc891f194e0e3a1fcc8a30ddd0e3e84383f70d690b061f88f8c8527350c27f89b8845f08bc7a7851d07ee3ce2117c22f1c9e1474371422f8be20384020801b058210ac7ac851d0526174c7778f3919020e3c7a1806302a204fc26d803107f210f407d80f91eaa08bc3ee45a1887223ca28ec4290c6e393c7ad8f4f0c7e108c3cd842d1eb23d1c02382c10a3a0f3c2cc85a107e23d0c67b8ce71eaa29e4287870b139613fc387479b9e9e018c1f88f428a3b12fc7a784231e8e10b47ac8f550a1e18dc727804707e23d0c031879b0a3e29e428e81b127621d0c65a479b9e9e3d6c31f82c10e16272c282870f88c22f4a385c2c10156001c568463787fa18da160c2c11c9e275c371c3fb1e7117c620f8f46858319342f88f4308520b022f8c5f113ae3ce2334c87310fa45b43d6916128b517c62f883f71e9d17c634992f905263fea160c3ed1e71098e8f5826285270b043348f3907da3d0c73c815512864b8c59a813f28363c6c2f88f4f08d6350c47984fb093a11bc21582928cd317c47a782c118920e3c2358a731e8517c699582c0871f0fc41f68f4f08523ce2160c2c1049e3c6c0148b35071e0fdc1f88f391e86312409f84fb0a0e506c4e38960871f0114160824f071e07d47a783f900522cd42f88f1b00f63bd40ee8c81027e054431b8f3907da3d0ca0d843d026e028c19287891a061f7231bc4291e9d0fe6014847909fe350c1fc45f180524d5423c84ff138e0fe67a183ed270a3ce2160c6931e860fb41608f38871f47741c7824b00520fe423bc0072b1d0fe601485070a1214047d38c4926aa271c4f0438fa3ba093c78d92e3166a001c9ad894319ba11fa160c5d1253906b620e8728833b0bd43ee41898ede11da0c1c25303824c120b6c63708ae1184595413b8a8a09a4547411785822882078c5391391032e3b5885280ef05340a580cb0312060c03b91f70036194412c86bf18c62412065c077013b19444cd4077829a02840788077004a0a6c00d8049028e02740d880f314460aca04ec01b004a03c403b809d0092237414d933124ca07d414f865101461e6c07a8119019607dc08b824b0422006c62484d31d661514215847911c21c945f98726822f334c012409d8ca2060c0c4809d120a004c4644025829a03c414d829f0092009407a8ba90fd61674176811706ea1d0c2f88076822f045c012804901ea2ea43f5859d05da03c40b688f100ed045e012804901ea0a6c3f5859d05da03c43718076804b0fe414f928901e20a6c08b88170a02141c1b88c4900ee00944e3877e822f04ec328814709b60fe414f928901e20a6c00d804900ee450406580250e16045c0d682b322de00c410c8aa30339045e944879b25ce04643c9867f19ae435a065c38f01962262012c29f01e201dc944829b009200945f082b5022e2a8c2a24025853e4a2407880b303021facabb80250b3246b49c743f9966a03c414d80490a322f8403b40f18296193421483f9029a03c49ad92c7053603a4334806524e649ea334c2210b321faa1fcc1f50c9a0534078829b053e006c05980a10852107c215846b07f219a4481807b042e0962334c29f053603c40a680b30c9a10a4215846b2ade0dc45a9854526b64b1c328804909a6050c59a91cf07a9134e12c8cb70efd0fe6ab7837116a64d6c9638651009222941fc84d3024246b435180f30ed64cdc0a581470f91134e2a2890309f601ec0d143f9aade4d6c8a9867081e3053414f80f50536006c3288049029604ec0a384db006202cc6e884d909ae13ec07480650ae61934939845108d603c4489893f0c42068c185886e81e32304310886f06161dfa03bc14d00ee0a7c024879d07f202cc6e884d909ae13ec07843f9809201ec0dfc0a11211) (q (ReplayFast.packedGroup 6 0x19460148fa68bc3002434885090d2e1a643b2860d0052006c3a185e111fa1acc429892d0ac237e2306c6c306a61af430686508d87065c00485b32ade1942359c5e100361c7434b891b0e1223f48e28479169118161d28091073d038e30280e28ca300a476b90bf1f4d193e207872881c7038c4f541fd90de07f43bf46378b861f7418b8f0307f638f22e1c2fd05fe08ba2d0c24903ea07cc258452f8012072448a44cd986e24aa24ecb9f0656116200cc01905c22ec21dad2c708dd0e4600484eb0b3d0d1e0238a1885e7141c1e742af801200a40a8847c846300a4460411581ce0eca012c23104860894012869327c205547f083ed23fe3f7a012c2af28d6089408a8245004a12e402593c5142d0abe122946b044a08c48ff8e6e822b091408a8025a8d6089411880251c710456122800728d608942de823108b620148cc8115241a463c734426f8cc62aaa133c1e1006209bc8aa41f186b60bec2e287070bf60e443fb87f922d21ea4133800303e109c612486c303fd013e905804f281a42ba060c029151d013e9449303009e173c1bc815f029a0304332942d228603d415790ed04e2409431b8d2d099a43ac326800902be2bfc5c582a51fea143c19a82150426438c2da852f0bfd09c648b821304e1030682b907f05e619345924097a706025c060409381260ed20ebc00710ed024e0eb80931e3a10b4794831b01263c747938423068e3c8c24e822f0e021c9c023815f07e23c7c03188a502aa562c53c89311675127604993d11e390c6e18d83b59e460d1e04984291e390c6e228864d01263c740148f2907e2312478f84d5099e55dc1178f2709f61c044e38ca083af0ff4720409381260fdc791409380520fec7208093166a3b8404983fb1c823ca4003864104760fb40178f1f0f4e179c2d091990e723c82049cef307f639047948007046219041f68f1f01263b843eb8f2107ee3c8ca7984390b4210746a1849d068d067e8b487af0015024e7948ef301263be4152831b1e420fb478f83f7033e10e4791409380120fec7208ef307da3c7c349824f008a018c2ec8f290c82001c0eb85c3076a057c0cf935507ee3c8c09f8151087210f4a0d86611e42028c04980310bf21ce407f8f0110e64fe4792419f87f639041f68f1f0d26093c785802907ee23cc379950d1a863c8c2cc85a50a0213fc24e84fb08f23c943258843033e08ba2c4c0e90f3916161468dd28af312cc117454d9316263226ec30705e60c2476e44c380f6055a258c26919350f4e22b846317410ebe96283ae876300a45da43af875e14142318b78875f141401489a4875b00a40cc427184e209bc5e8436f84d20dbc0d88898844f0024677420580f601fc3c441b9841e2f820d5c6cd045d05f63d4887f143d02169ec859d098500260be80850012080c2a6887482fb00a41d8858507a60216042822709ba269c1028c4900520ec45478fa7010a06e41d6873f03560ebc3a6864f0a0a02cc5249559245216c42bc8d6d0bda11849fb84fb12e626844e5817d15f1081601483b11f4e2a3c04287470ea21cfc0d5874d06820d542bc85892ab2081405984d527ee1c7c3d08ca10fc612c22bcc029076248a40428c49010a11441d78029076204dc3598fa70e8e1cfc28280b32ab219743ed9545194113768ff8084844f08142678084840b3124042c2270ea21cfc1d88651010a08142bc81550c96137414f8029151e0fec4cb8c0505fa2fba26ec7510e7e192c3a384dc8af31d1c3a8873f0e9a00a42bc80290ca2081404287b10ea21cfc1d783b1053e192c09b8a8f112a1e1c62683091a0d22560048d59064a34d23dfc37d133d1ece01484788f6319445db478780120a941d683b10f0e315469882fd13bd1e1e00483af0762382c574832518a11bf603d807f006116c601489608af3192c51344b1875a1bf42a28d94889313aca1f43479e4e3c94253817e85a7251c224420989923dca0b4c6d71485044e014807681af16c45ea40d381ae40a42bc90b505a605a4069905b01bb0d6c58940d385a605a41048f3701a646e487a80ed068e12c43d881130f0e1ebc0aa8ebb01ba4f720b4c2091e6e034c2bc90b505fa05a482d8347a78a006470842d381a60b4ca8387ea85a7035c2bc8d2d06b2082479b80d3216a19cc2dd831705a61ecc82d87b10f7e1b2c0aa8ebb068e43d407681130f0e1ebc1ab80dd86460cb406e4347aa6a0d1a3dfcb2715d60d4c44a47b184121ec479b47b399921ec601a892285a7129427484b08413034c012d48d0052009206bc11501a715e41128249049e3fe475d80570bb2266c08280d301ae0a8c169920b0052082206bc0d702f640a206bc0d3049e3aec1248ff90bb2015c0038225054a2f5416987b31302482a069c99b020a09247fc85d9049e3aec02b8007044a15e406980d721de08240bd89b684133fe415182090f661efc3d89029082e0a6c215819712aa0ae23d8c2a3000e1ec24dbd029054a2f543d989818f7e1ec2491c1551d7515e62bc940d21f915e69218007049e3aec1248ff900520a7c03b81971e6e15e481482b5054a2f544c087b301ae1efc87787b19102107c8734579a406248c5018bc305460d6482d945d0f6215e24cdc14d1e6d259e578924492a327742f98a0e92831e4c6168bb48d1b1c0c2e0868c87b731d41fe83da927f0d6c30c49138efe) (ReplayFast.packedGroup 6 0x12401c85690ad6159c69d9143285e374457393ad082a2f2221cc42b1b791036630842900210e462758d43087a0e42115c4af2b11082e28086a2822b12acac440ef8cb603bc105408f901e20546414039807210a421c403988721f9448a8029022a00e40478dc31b7a12dc6308077193e08ac3d1895f029a357a115d16d083e05166418daa811f00e408a8029122a10e43f284b3095a22547148e1700ee32ec04787a322da0fbc64187c4811f257c0a68d76807324544178115007200a4115807711321f942e38439083e0f1c40587ad12be023c71488111be5023e3f285c7078e201c428880122da15a42b3808f0a7a37d46bd8705081a366c694829d028908ae48a882f022a00e401484390fca15a42b3884d0bb60fbc8b6882b1246120420f88ed231637d47148e1d1016201c20688830f5a21446948cfd0a7e05d420b8cbf045622da2edc82f022a00e43f285c70bb5248e3f28ddd011e378a44cc7e51976023c65f484d8fca31dc0478c7c905f245421c87e51b8621346de4115922a10e43f281151b8636f4417884dab02107c6d5482f822a306448a8dbd0fca12dc7164115922a1f9408a84b31132225208ac029122a10e408a8e29109a31dc03b8cbb007e20ba426c9151c5210e401e882f9022248a08ac0290fca20bc01e808f187201043f2803d011e006c1f68de300c604fc0aa8151077635ec08a8030905f00a421c87e5125200fc691807718fa379c417884d18e645b41f68c8318ca004c63449298fca023c63e814b1871248e20f8df2811f171c04748ed8fca171c1e3880710a210e44088de71c2e1f166f980131bb9023e3e28de6811b023c04688ec922f00e401e8bf0902320446414915885610e63f2889f0872245448b88c3097200440a58029029a22fc03b8425117222844258c83231a257a48bc42d0871245621c8915085a230a48ac4390fca227c2e08917114200fc48a83c6922f10e43f2889f022600448c58915900245b46418425109510e63f2889f117a10e448a88c31bce21444038207231622840898010922b22f421c889f0fca108cac0884a8873227c3f287010b8212cc4618423109619046f740958ada15ac909401389d610e41f18ac3012a161c00948ed9a2210346d548cd87ea3062465c23b02fd22660a58c32848f08fc1238bf6912b12cc25c8c7690eb29ac1618afc8fcb38cc3f284291b92001c320887510ef320c8ae873890eb107c6fd45358a6a2c72421c6cd25fe232a297c029003601fc03d852e8ff300a400d843d00c614ba3fbc01307c51efe4b687bf13291e4e01487928fc700c424a88ec8fb7171495181ec8faf4c2c2f488528fab065c8b78fa68e5f46648d245158422145216ec72f05ba08bc18087dc85bb0c0c16e43d387a626ca28bced1045e145c72541c393d6070c4c247b196362c945879429163d1e1e1968b2c8ea315543b48429255d1c6e5f4858c829f053c7f14233888615d20a7c23f04663d8a004c009029d1a2600486888cc3002433044538012114a37cc00919d908de0048236817f002405f42e580120b92239c00908e51afe0048d088d37002468143d580120f52335c00918b5180e0048c58898f002426345ff80121c6a2d9c009185503e600480f88b3f00245fa457f801217fa2bec0090afd15d600489288adf00245184563801215f21f5c00907d5137e00486be805b002401640138012004a26dc0090b6513160048574897b00242b7431f80120c7a23ec00909bd0eee00484da8747002426242f1801212f2155c00908f908a6004859e81f7002407d4203801208a20dac0090369029e00480a68147002405141e1801225a2072c00901c9050e351800d840609f414d800d020b052c12d400d8ea2080c0248dd1011a09f414d8203009200340828751053a0a0c0f082f1028628545f3838b0e821cdc3a1940f055646f4284860285e3080c3a891ac843714242b14143809202340f0803101e62f9c1d14105804a4e4c030821b121249b2006c751040609f414e829b050609a499b942f24da00340129393153a01840a183ba801b0414014954105561094215844b0a12388c00689e515063dfc54442ab8d961424085866b1f42434c2df93e884071a8c101827d053a1d4428489bf0536096c9c9810b07161e1a101c6a30a1209f414d829d05e22f9c50a86a324da01043a8802903c24f54101826917964c1430183e92af648cc391838b1981080e13e86a305e20a6c50a8be724da02340208029281e4cdc0a88203246600949aa86b308f21274973420380121b540f088dd0986094c0188203055617dc07d869b119a1be2178c6a304fa0a6c01482f104d21ec41708519142a4c123d8c041011a0784018806117d654f2178c66500821a8c04681e10f6200c4178806117d51ec635180290a322f9c19590bf281d1e860bb810e8f0f22b421590888ea302cc13e43e987d24a6c3ea8bbd0a722eea13ec029011a1a8c50a8be70d42183490f827d01224cfc6fc93790eee096c1108197057115e625a85788e9b043433f822e8e8f0bd41868f0307da3c1239fc2f5061a3c0a0b5c02726421a940b584188e13135497646f1861e08ba361c37d012517be0db95688bc300a42f085ef0db51ace4bf897d08c62a0a2f0c6f10bc1145690a85148bc31a5c2f080252a6e2eb22f0c5e1005219bc32882111dad))) (q (ReplayFast.packedGroup 6 0x2341cd8a870bba13340b0895c81cb05140eb8561012a0234014801b082a475c0729265056a45bc10781b7018e058c08e824b08f226e415e849d15290396014808d012a15840a291d724961c9c0eb81c9082a485c2a7818d243e166c2d5827723ea061428d8919226a07640f780e509f6128c129914501f503960e480e5019e155a0f7c029012a15840a28727031a072490f859b04ee06140eb89192496475c28d913503b211d43338f7083b3006c0268c6b006247a446c414583921584014801b02ca4c341cc8273028a065489a890483af1584046924b291505163769180822b1d943cf40ef8a9a11842318ad4812b025401480d708020e6c23b40dd8052006c47d859e81af1d9ca98864a812b0d54046c0b300523b5c4778bcc80b3429c7c883032089015e6388c6c80731cdc3b3948280271dac34b92e3003620f2008c32111e61f4a007c00f281a42cc0258011278a33843508e0926123fdc8e790272ade2084152905906e20d6c5764011801e503485992e300ee3cd4841830900220a6cab7902716a6208482c837101b900466e6800fa1f64b8c03b8f3521f255bc00791b1230a420c0aa8eb9048a004492190b3062e2d6a008c64d25c601dc79a800f230a420c0aa8eb921f209247fb8011053e0a6c8599027239e3812008c5c100ee3cd4003841f21ca17e400890b3062e38c2008c3b90bb2001c1cf8359078241641b180d7204d003e00790f921f61dac97180771e6a55bc5e691b1053e2fec859400f8ed64b8c03b8f35281a1b5c85990830612503485985cf25c6006c00388270c9a2f3433186650536107c16f40018002003c3ef801108523692007c00f002601641fd88c280270044009800f00e2015c01c856b00b210ac64f8d5f1b7a09040468db7098213ac2248883093e095c66f936b1a760c9452c408d80b2003c02b8c9f048216fc0098d5f012a318404680f51a760bd407793fb1a09023601c805918c213640098d5f00ae327c046830718f23612046c03900b2318426c8049001e015c64f8241002601c42b38d050f4645b4415808d01de15cc69d82571ba210545284095861a03b425593e48027003c02b803900221b5c02c88c3193e10ac0a68dbd18c2004c6db8115106a1eb40eb4013885600e433184c109d61124009849b004203fc949869f07cd023e21e84bc80230fec007c057007215a42b3808f001e055445f8bf7085605346198bf1096a081c400880710562144115853d185e1bec2608c3c801f023c00080390ad2003c60688b91ac610ac20f8d77029635a40a88c57072212d46bd8d7328225622007c08f0b7a015c0008039001e307c45f8bf7048e10ac61980110f5620241038571094a12d46178bf10cc6489a008c0390672339417a830717e2301c8d98c12801f023c02b80010072003c3ef88a10296004446387a3105608ac41d84c119ee13ac2248d4301fe08cc064400f811e015c000800f198a015c000808f001e329446387ab1012051425a8094828b116c047400f81c20f6400d8041007210ac031841f2af6052c018822502a2039c1c8800f007a05149108ca9102232fa007c0e10036010463b8c4518e6129c00741458b7a231c18687a327ca45b425a8df3190638a2047c0570072023c9e88c9f028a052c0aa881b18c2357c3d688c6811f00e44df8c1880af00e4a068057011e07bc4618d851abe08f421583091b7a05dc0ec81451036001c3fd9433201d076601c940d03de3614461823d085636f40bb8d5f0612044c0388007080e0a6c6888dc30bf616e432087070c2607641c94407a47a27aa047c3fb011d09be3fe8cb6811f00041378407183e22fc5fe8883022630bc64e891717e212bc047440784de228c45d8cfd083e101c674426f80721a841374407800e190443b426f800e09bc4538d29083e190443b8d1a84df001c2b482a504de227c20f87c11be909be00385bd033e190444640578072012c7d893c519c208943508057080e2ff46008c390f9619045af41ef8d0200e202bc43900721a840258ce10b9e50342b4856b081a12941fd826f0b4e1d1432a848101da122441a87810fb2015c6678ccb19b20bf49e4405780721a8402593c5044a015c2ec81ef1af23442240cdb7085220ea206c40d087310e41fd823c88730534008423d822608f2206c3fb03de00e4350804b19c2337c688826f17aa36dc3db88332b11101e01c804b19c21a845fe8c01033e30e20a2c145118507be214842d117a15b421181ef113e212c9fa915f022908f62148c60812b10ac6ee408f984a204461c400f800215b42b4856b083e081c400916d1056120c00780e7080e00c40318dce8003023c0008438811f08f424080e1081a00041f68dab011e025466f81551abe2cd464f814b18c2231c3d1916d028912061f68001119910e61f68dc2881b107c11e4145883e05146e143d98112022c2ba423d80020fb44614001800207be01c85cd19e610a4264883a8003000402cc04d0e1200e2000c3ed0072000463084d900b100060f783ed1186562441a882d0f22203400080e11199000604a8cdf0ada15ac1fa85d718320f640aa8b350002357c1868c9e83df0fb446184a500b21034255843880b30fb4461847b07a210ac24080ef106a20b43d6880d0ada15ac014814b029a01dc60c8d5f193e016411e82f5006e0f642c581ee8903) (q (ReplayFast.packedGroup 6 0x2b02194d38306510cbe2e0858f0d161c0432b911e8637432c38090c885df0ea41d38b42844316cc11042e58a0e140490e40e192060092005c32f1e1a3c641988edf00960b9478983fb05de38fc43980e1166a45a43d78ef107da002c7878ef7082e0a6c18d813f082a1fe423c4331800e3c3401f82ef047646bca2d42ef85ca3c4c003864105dd0cbe17284291e250c96014801a85cb0fdc786845105c90c6e31c8f19000e0b7c112864d08d6010420f84291e223c3439c887d0f5a00bc1f68edf12b23c3a177c739083e3c42172c2e51c7e00a432684231e323c4c32380071e2246941f888731e1e45b42168f1705de115c9fa88a51e290bbe7888f170036011c1f88f0f114a018c78a8a79198d0b961fe8f1285bf00a416f8197276e3b5a16fc007156e17cc51742bd857a078c61842bd9cae2e9c71b42afa24a1c0c89340a78e221c5c05342a990ea26aa13bc4a928cd09ce18a85c90cae1ffc2878885111e20ac3d687e7090d0906003886a843f00a435941ad835a11e20cdc2990565050e0f18eeb06223f4a065c57d022900ae59c842b085209040158943029a05543b5864b25c6006c493956f0c4a16b41418639131221bc5158bfb0efe0a7c14e85d513060c64139402b843e0d5410f92e30036249c3b5864b0c4a066c215956f0b5a02cc21481430056096412d80cb053e284c109854509a500ae12092e308e202c4050801b124e10acab7876b0c9618942d6819b043e140411293370166107c23584ef00f6052c0a885750452032c2c18525040a094c1f4854507420c6c827907521763fb486782f70055087e971801b124e1dac3258625033610acab785ad266e02c4059847108d610a410f94c5004a042c1c586d7004a114407482af0a020564520926b13b9087e971801b124e1dac3258625033610acab785ad014202c405984710852090446f8353105220643328dd10dde4e4c0858a470baa18f41868a2a81974cdc065892717d9032e05880a125c6006c018846b266e01943b580cb0026249c9ad864b043e088c312870d1762066c37780fd0aea096a032c06516dd09ce2fd8b86848f008423e42418ed611ac55e864a817f1d0435d80be847b18045e8423780061c6a119c57902fd08ae01b902e844f20ac1a5420184024d9a101c03b040503c62e580f1139a14b44e84207895212ac1174203916e1eac8fc87a310560c64399872d0a66461a0f7c4f5087a17ba0f1c30d0de1076649084c483af171ca594195966e29ba0c2c379030a05aca9782cf0f7d061676b879d04d20a820c1ca8f04d2561a0b5ca4713ba0df452e41618ed20aa209ec029003b04f400e8719072e2f3209ec08d003a0e5c633866505da1c64389813d066a289a09ec39706c6345a00ed40d0cca1c7438c8713011a1beca1782ef0042319c14e813d0852058400e847108d215bc28282ef0a3246e40b59393189e51aa0b5ca6524461e744c1898905461e3a00ec161011a1994177813d083e10a4633829d0cca0bbc01082eb23721c64389818302d60cbc11b8c9515ce1e7433281e30406239c313801d0d3a142a0c1c71903ee1ca493f847882d719941778519004216240b1c1c1043d058633282eb02c236a41a7889702664c220b0c13d0cca0bbc1758021004e50340b08335041a03940b1846901a2089a0b1c1e308f2246c0994161869e094a09ec08d0cca0bbc633829d05d6503438c81e3027a1734211828701ca008c4738161069e096c524813282c31734011879c827b5034046866505de319c14e871d085e1c649e680270c92199417780270e3a4f3417587190e26078c0b18161030605ac09e891b084d04f633282eb0e321c4c099813d01c905ae01384191806166c0b54183a6620b94a24823682c7008428c816324ca1e720b1c56f1d65058633282ef004e1c749e682eb0e321c4c0f1869d02c22444208883e82c31064a24857f027b08dc19a825282731b74087954a812b4b8c00d88e680470a8c01188fc811b0254046411da47a48ec4aa852e823704e40b140018002219a072c7190e26029a06ec3bb0661025608e81c901ca061404a80b31b9a037438c83a30e26029c09e83bb07320d3c195818d00524c240b0818304aa13b426f811a830707241dd834f06560d540c6801b049a01fc03d803115921234990921f11d1058604a871907461c4c0538399069e0d54059802908a61b2434e85a30a2a3e9a09ec355069e04f409686c90bca095206ec0e5030a063404a87130e320e640598dcd039200a400d841501ba05842cf8755032a51cc0c14195933a23720b0c7130e32029c1d1801b036e02243bb84c300fe180c018816104a6070410686c90c6213b446c41618e261c641298183066a1b1c46c84c10a1503760728185031a025405985611b9a072401480dd036e1ddc26193d102c2131421f844482c30ac412940dd81ba039607280950166436a0a2c14d020903962b0930b246a02540598dcd039210540ca89552476059c0b281610a5e48f41aa80e5257a4c8490f916f06aa31ec8f140e58ac207240ca8095261602cc6e680290036051410180af124203947d34145839215844aa923b0a5e065404a80b31b9a00a400d8c35015e2e4c490411d8166065a072c20f00f6095204ad5790129035e4848bb0812b00a404a80d71f4d025604a80d701c902560e48561012a) (ReplayFast.packedGroup 6 0x12348548029097a2a3c184829f21ad12f62038fd511464d5425e850509fe31244e390fd07da445225ec02908f2342c894448d8052001c2468ab51f4e191c2f69355225230a4989448d832e42a400393b726b622cc23f423da66209ac11e4407891a10a4894840725c602ac248c00711ed101e2468423223a10b489785bf080e011c04182250036052c1ec822f0062055407390a903c6339430888490f4605d40bb853122da02d486b8ce3053a40f2246c40713e2089402090fd03ca23e4014814b02aa006c1ec822f215200c40f18611092210ac1fb9128880f018c88a83f1225210a41f690fc8727114435983930ef10fe60f183f886b70f841f185a506b50c3e07a84d703160482138c271002a2c4217cd1d7261106765b1819d29390b7616e84bd061e0be21dfc22b17110cc60c5894a833f17ec5e3819f10e5076600d81d886370244046839e8623091411d8e6485130c6c866427f8056193213cc9392acd07361df869a831702cc0bdc02d05bd038e9b088b2806b1a8c0e6833121a900b60a6814b0226096a007c0e305be065c02592e30036027c016800f00620a2413c400f93ae1934215802b0316003c016935b01c6027c68c846b011a0b7c003804b25c6107c03b8639004245546e6817b0b32166c1f2827f196245240e684a509c21234080948b12e211fc54a803520d253542fc84071a410a26018820f1255062e0718d190c9a10ac20f956f255602341884035806a03a2016c0e30c9a10ac20f956f255634640468311000e038c326802b08d60a240b2956f06ea062c02591550b3200b40468dcd0e9610ac971841f13ae01dc8a481cd09c213ec3e8428981c6193421592e3083e55bc955808d13ae01dc1cf82888623001c18883dc851334640468007247625541ee828906230c442958ab88513023416f852f032622b2071c0070c9a275c02592e30c3602d44a9842b08e20224144956f07ba4d3c1d289ed06ea038c2ba88ac851355bc32687672612542ca06828889a71b347e442038952080a206c01517810d9e2e28584837300540dc435f86be0d9a115c40d10f5021625f8084807f00fc1154019804e0062239c0330bd632120efc1dd102505c60ef847280f305c403c44cf98f6096a1b3c34f06cd0a4e01482928993350c3f04311800e2ac20e2c1df03890be617c83111db9130e11f8ee6897b08bc3ee82f705b9123e28285090d450f2e9aa879c81e303c423181168793006c22889b9081e0f2c1e4842e8797103c572848f13860f2c21744b381660b7a202cadf08090e761cf808d073912be2e6874489570d040f28307064d128e39787a6893b0c441878eec891319bc36d448788c22e421a2cae915c60d1458044838eda23aa240d35b144911f601492e6884f1d04418866b067506760ce8b6285a754e400d82d286f703241f3411b871a0e940194059884e0162088c45112f600cc4da403585be271c4648475178a065c15c8255036206a423e9163006a19341bd811b18a500d616f847504aa458c23e8197056a271c46480070c722f141d28dc7152a05d408d8eb31456142c252855d015e47d420f8dcd185a26242db886f01ce0c14088803d006a3a12088c1110f161e348cc88071116234223ecda908e911de04683a888eb00a416f847506aa4c4a23ac0072b190f760038ab2817f1d9499780bf0cde44ca1d4c00715710b5e46d8031128e0f742a9844e839b1b4c562416d88a2256a019c1550066135c9e884290c9a388c0b68931164905b69e8803309ae00a41e481cd085219341d480b31c46108c04984cf0e4e12fc023929d11460a6c23a933109261a1416b89b902da41ca23ac0930e4e3284547838517120c4409190d51fe2434486390210a1e0a9458343a98852193401983c90052135c9e894170751073621484231202011c01981cd010618d42838132839b00cc21181cc82db00cc25282251c46045c86a8fed219e0c44366816c88b724c44cc428d805203ba0e6c44709f60324673416d8cae176443840338052055402391570b3200cc9b1816d217a0fc433c416d885a052c0498c4927aa24c40198817008e455c2cd85990e421b2c0e6828d20ea05b47d0428d8e0212dc59941cda1ae41e47d2816da7ce231a019cc4902964f544988093008e455c2cd85b7164e10a4211842d07b228dc22d937912aa48ec23b90d71f4a11d41469021243e00cc1df81cd02d911de62493d5008e455c2db814b012624c4211842d07022c9c2148a3708b6001c33d445b964e0a0c23a845b0bda11dc43e87ad10c246147c44477a346234c8614475a1ae3e94863863f00761b1222dd18520ed05f60be88b6864f024c193830d05ee3dea091cae5024508262e682088893173c3f544458256185a066c025019a52a221fc65d0f86282a21cc6a327be08ba213c341033a1542206c30b061208ba0b5c16b1299101e01e800a8087010c09044038a1226e2162c2c510be2d92200c64f08f1008e011916e878300fc64743bb807a00eca6443b9805202ccac343a99262561a1d3d405116d0e8e99c94dd1f0a1904894820322410e6e36c877087330a7416f43938c52560a1c8cf4b2132447c7658403224d0e0e0a68a60840f081c89684b71ea50d6e010921c8697271ca07431586260c54117433980760a5c1898cfa834f0cb40d3419d861e0672198c3830f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x141c2168509047a0fa21c1c521275a19b4344436b9e96449c7e2911f02fb17240be43618a0e12bc33293d5088a055a11ec72706d63cea0f9c1f303ea083411e41b7a58209a40d881b703ee4b42194c029077e2a3a157c9670125064e1d08545012501f61cb807c82cb0e340b2819284c31bcc9f941eb8a1a4b543f8852d13cd073e32090a4810b1c046494037806e013c9ed81cf010a10b40794085809e099401b842d04c2135c8928c4922d64f6c89481cf07061abc2db800703d61ea443f87ff2242021488383f502963b32130c4d727b6073c62483830d5e16dc1308fc9000e108c7dd8fc522ee21e443f82af1f8612a494742af810a3ecc1fa814b1cc1098614b86410bbd073e26b93db18920e0c0198ea91f3a432c68287a72332108caa890c0831b001c320859081e723541574037809e0994079835b00a2135c3268c49029a4f6c0c6842d084637440ce814b04b629b44a28f852a7e00dc0e783f5220e4414130910285eb193412a953f14d90b462dc8fc681e7013c079814d28da4f6c89482530732101a079c14d01e5025e7108443012e0e54194426189522272079c04f00a20c3c339804f04ca06341ad8261033a135c898842d084600a40a580f30a3e322412b8a4b149e276429884b084c30e041304265809e51a413242a58986002a132d4a9044a03840274243805222420dfc0491211043e34984970b11013e32681bf001a14f4877920b0b72013c12182a5053609a414e8fa9215e0b4413280e7044a0524798952f0626043a168c53d054a0a6c7d481bf2416090c11290ef0b720a8c75a803706c10a9600681f7037d093630e8366848700343498a6d048a3ad2027c53d241641fc121829f215e013c5924243a0fe090c0df920b05463ea41268f31118e1e9c3e782d0849b041483f82430a9906fe01482a51f5206fc857824d0aa241fa126c2a5037e42bc7d48029049a3cc41898a8e849b0a9429e81bf1bfe42bc2a78029151e3ea4006802900360bec82b893701ea1bf412a41bf854a43bc2a7800d037e0bd412684ce85eb14f414e9025033e3fd20dfd0ef0a7a0a7481285fb054a3ea4905854f044a0034003907f04b6018c6518041061a0bd479881bf20ad0c2e58b89fb168205e459e42a58a7a0a9414f90ae854b153c0148a8f2416013c83f82491fea0c2c798831721e21a8481282a515fd0c2e027814d20fd013e185830921e2013c7984551860e2a3a2a7c00d092e00942a6d20b14d914fe01495868a7b43bc32682d48a5f141c62443818c9a00a42e8916328fe02cc01988a327a2014c1c0831e8a5742947f2819f202512c67fe9125033e40ca18fc54509621e5a13dc27b063d121e24389ac8a4f2bb44b18b6082e71464155801702e50f265d285c30fba0c5c78140f1879203c2292c5090a2911ceaac92290f322be2162c2c5001507a6049847303d211bc7c443bb87763b8a28dc9dd058625b228ac0ab08f1140e0c5922a89df3ef4775953b1fa113b607283a0899708449aa435b8316132a0edc4bf09d60d6a0eac1d503b63e0226fc029019910e637d843889b300a44cc433d867a42a225ec1510cc21bf2227c3fb19550ece2e78a52871f108c21484468643113420f844e84c717b45bd42198d6e19c20b5c015003e086448e410f82ea043a006ceb3001a27fc326802502d50036006813882d704e40148eb3008202cc006851913fe1e745f08269053a05aa09cceb3029604e4131954a827304e432680291d660f6402080b5000e1054077413985be08943548f511d6600a40a583d9008202d40ba801b00f600c407381391d6600a400d83d900820b7c03d803101ce3d443268007156a482c1d994230641098e1fb8262829f27fc0a74263aa960fc4796400d8c9a089475981551ea2052c00686fb2752098c36e838f053a12f43a3813d03c512f60148a8f13320a8c51a878f15750e3e95286dd0c9a08941418029129a0a841838933030626545928b23126a1e9c194920b0ec628d48cc8b1b284a18ec4114263801a3acc0aa80b300f601fc3268f51029600a445181f5082e0a7c3cd894d2a5e0e3c18494dc801b02cc759807f0c9a003445181f5053e253413184b10a89003636e864d044a3acc0aa8f5102960a0c01484bd254a4e0c006832103c607ac4c3954b146a0a2c4f993e6897b00a400d8eb300fe01ec0508031016619340aa8263053e1b7412982631d6605547a8814b02a200a454783a1061a1d1c0f194dd05c21be436a92be84c700a43cb894c801b02cc759807f001a228c0fa829f0962330a006d38301423acc03d807f0c9a052c0aa8029297600348f886a3085e130496f801b0062106451e868511b1003636e9383054602cc75981551ea2052c14180290a12141c00689b90542552c51a8abb0742231c2fd835904c50e3e00d8a8f132a4e0c11e81310f6104e636e838f2a960c3409c448da706140a004c00926f1101e800819f206d0b56320800715690a9e0aa84071faa228c24684bd054e0a6c8e742a782aa101c7ea88a3097a4d6c4598943215201ac25e82a70a4e0be40aa84071faa228c9ad88b31286123485481890e6218bc29c80b306390a9e0aa84071faa228c25e935b11661934228894300e242a40149005225e0b5402a90fd07da445465c864b00be0d143988757054e1d6a25ec4071faa228c0aa814b045e) (q (ReplayFast.packedGroup 6 0xed410390d280ef1a4c03b84eb005d01de349802f00ee4c2c09693d104a6179c055959903de10ba055c693005e01dc985825309f614040968067023a08940af857500a60814aa6816f04de2c9c99084bd108e039c14181e90bda54ba03bc693005e13ec349820b005d014e0a8807f0052057c07c86fd02e237fc3ea402fa65e094a00ec01d005e10a4751402f80a6396411d80071d5e007401787a72332107caa88ea680a73abc003864100a639dc14d800f1569014e01480771d5e19040038093003a10ac2148ead1d4612d45a88c4680a300a4614401da1123aa400e8e5900a617448b1864d0156312402a86812aee3ab4059938501e10076028823b1d5244040f282f505063abc31f8975085a26fc4418ead1d623aac00e83bc80a3193416a8eae80871934536401d80660c64181809300a23a0a00ac5cd09aa1a92004c3c305f2075c97180150a32002412b824713fe005c020801b11ba038c0468da9039e01ac9848adf1182010c0058bb5021a254200ad5a30e264b8c00e80091b52075c3b380dd01d2058c5778015003e4d6c5d840dda5c6006c0268429080a4bb2004c00913ae0372004c1cf011a075c9718519001227fc1238e110901091e1cb86ed16a503760eb81cf06ae1d9c8bf8da904ce166434e85cf063648d45a98b0b0dda4b8c06e83e5048e11b206ec50b0282054c47284a101b90c6e3b3917f25c600741ab846d0baa07740a68231060228aa133c1cf0ece45fc6d481d725c6006cad1801d0c9a11c428e882706ae4d6c331846d23c5095e97184b3002e4de20ebc1d726110776227905507ea3a120ebce09039f00ac00993251e7502f6401842e811300a4025829f23ea167404491f729ae319c20b80bd09c9022614f9163005201dc007940d0112002c0038ab529fa10ac20f81cf04ce095c16a9085212600f40eb880122d20c6c0ee901486370a7c0148477082d099e16a90a884af00a414f8089001e001c55a94fd0856458c025841f039e01dc0058701210a424c01e81d7100245a40ee9015071e561c182904683bb001c44082a31f4d022614f802900960774046808883bb077412b829f032e001c8fb824b001e012c0148d171f4e11fc1c7936b1255095e14f860483bb0a7c014804b00ee077412b83a5013e31aa12bc029053e02340258089816a022420b800f0fa90766436813d08b106de2148f9d00662522068c63909de3eb2033c0672a221bca033c64d08d646ac0ec88f30bc616946a194951cf201fc03d803925c6006c984956f04a6505c06881b70a8a1e24329826706e603d403341b7a92a41dc7ee819f036e40320ecc46b299a39e403f807b000e4b14038847f0e624c24ab7862f03b206de0a58067aade525473c88f30bc6350c096807f00ce13348bd81b70362273ca5c406780fe01ec9718067236e15d20ecd2e300be006c21581f7083e0d142c180b90d69034600d83a105321e240db917301a215d201cc039096601ec971801b00fe248400381c903165444059864d18a60c6c23f812b0e9e076201cc64d0316002c259807b25c6006c03f8921000e08940e48175085211ac62980b3013e0e0c00780311b52095c95280e726b6094ca4a89d300764d9c01c87ab094a32b201cc4b300f64b8c00d807f124215d4962839f07222f34048870b007241448f1439185be003c129438f978645521c1c1c925c6006c47d84c486d728a4a1f82c486c34d0425684b91e910a26349800c81e703cc1444227844e21ca168c5bf05a109c61248270861f17e49a4405180a20c3a193d32f07ce178c45942e58ed211a495742578c9a55bc20f950483ab144c1fd90dc833b067474a40cd88a2096c06686b2833b10cc74b416f864e1374005831305fa3de2062c14700b301640a6802900b20d54284816f08f20314936841b15220f2a0b7c05906aa47fc062926d00521e745f1840325ce1b5ca01405988520134062926d085a14241e280290d9605bc283915718924bb42cc85b70b3a016449c850104ae00841f3819d080609940ea9099224e3f14882803720ca3d2c89288b7076e175c32c803b0f46210c432860b0d0d06760148efd081e126c4cc819c84af140449c842d0a120f14014801b0d960b940ce8403197a157c673872304ae1aca0cec265006e0daa0b7c507018a10b4284915725da16642ce81151272205c280816f033a3bf4207849b0e1e0fa20ced1570b3a4bb462480c5085a14240148403033a14a4211949682df14048ab859d0b324bb4624842d0a120f1401482e502de100c01b819d03962c720b7c0290036251c2098cbd196a04a4673850307d1031606280510316141c6e840c5885a1424214850718920d84062835302aa1b640a0868502de08f41f48091039a1fb49e582ea847b1c7c596872682df0d54216850900524b9c9bb8c930d6503161b085010a0e127c6248429085a142401486cb018a011c1e781150b3224e440b8ce7047a05bc1558521044a0fa41cc838f1a1505be49c8c49085a14241e2802900361b2c0d880fd089a100c132839902160fa40b786fc847b141c06283610a02127c2148507085a14041e7859919ce24e4014838f0166100c0e58f70818b00a400d815711f610b42808507093e1ddc920855907060d8462484290a1200a411e84070722031435944078a0e312412d4399973e0daa11ec0f906c2) (ReplayFast.packedGroup 6 0x271c07ac7b30019035e13f847d12720b7c07a86bd02d6120c4e080d7038a086449883a104d24b0493281a90511086613f80f512721af40b582df01ae120c8ff85070a0249b411f932f0431071607a8245002e0712122c2df04fe24e435e816b01ae120c23e82dd0a0207242838059138e08fc10cc1ad001903d6156818b05be205c49c82ad009203d4152827f08fa454c10c824504da0ba451d83a1022a0cf421685d285d309fc16f82990c0e052c2a2818d82520632122c7b522de1d943ca83a10b32477c4f740f5968a09a41228b8f06c203d41bb42ad9272205c13f82df055a09a496092650f6a06a43b682898eee01643d98288855b451c13f847d1272205c16f82a5077e0b748ff8299001a49943da876d0f650a9617482eb0042322a13bc2ad1489091628391ac847f233c3c941478316051c17c41ab83ba0c14515418d94da19044a78e2282fb0fec00e4129848a0072056c07113ba062c9158129024e001c0568a2e800b005c0028401080a06aa002c017173e00140be8fc51f923f0c2dd8a1f110e22243ba91991f8e1c040c6814f802e08940a7417d802e001401d8b9f0b7e05f411f909715d642720bec5bf002e00140e58b9f080600ec42a87a910fe05f41979120800b072c5cf800b045e3d2c7a48ee7054a16ec13b8885111e20ac3d688550b260014027872b0846143c7a244058396005c5cf85bf08061b3484b82032131100eab09122835706ac005440189a63e3a1e0c1030061035e024890d004e035a1ddc10d01250e4691a8390807f0f0401f83ba805300a4060420585f63c0a05ad265040a0372014c02901690c96014898683e70c940f940cd805203320b9c02902e5043e014810e87cb00a428d43d58052149a18fc029063d0f4e19284bc879f0c9437e43cb80521fba1c9c029072505b6014816c85af0c9416b43bd8052116a1dbc029087d0ed601494fe835b00a40d6439f805210020c2c0290309060e014818280cb00a40324399864a24f2056c32501590aa601482a8838700a40e14391864a1f5a1c7c02907a50e0e014894087030c94429437b864a16b21b9c0290fd10d861928788831f00a40c7434580522f9219ec325123d0cce014867686530c9447f431d80522b220e3c029038d0c6e1928582861700a438543038052328217cc02907a90606014818085eb00a43cb42e7805224d216cc0290a910ab60148976855700a419942878052105a075c02901d509f6192846684cf00a4155425780523dc209bc029026d091e0148af8845700a4aac420b805248a2104c3251221081601494a283f700a49bc41b5864a06d20f7c32511c107ae19288dc83d300a44ca4031864a00c20ebc02912f1073e19285b4833700a44b54199805226420b8c0291379058e01489a282bf00a44b641598052275209dc029132504e601489aa826300a44d740f180522742077c0291361038e01489a881bb07dc00640ab8cb20ab433a409783d62a043f88a7c80ab0cf47ca40459f160c64843401b8e4e4c2c10484f4802f025c00d8055002e01ec0a58045005210ac055808d00ba105c14f855b0f36023400681f7151e02d60c781990a4e043436140ab80520f6404b801b085601540aa814b008a228c05580b5082a157409c800704722ad468b8f7101de271c905827d09d60d82055c01b08560154006829b002e07dc00d842b00f602cc21280ab0a020372055c01700f602ac27f80dd86f6350a055c8a302aa218c04b80292ab22a3c650818f245216c4a5640978786006a03bc89709f9006e003801700f605540a58045114600a41ec80e300be006c03b8ab501e2537203bc1f5053e0a6c08e8093063e1e6c91a952f0f7e0ad4ab280dd2ab9017e21483808037038c01483d9002e01ec0aa814b008a228c00d805f00ee3e9c05a81971a2e03c415c89c7023a4dc421787e3012d01de451815510c6038c014801b002e0f6437e807b02a2052c14f829b023a02ac0fb845100ee10f40c78a8f08d203e43e1810d0652066433984fb0a0e16c4239405f81c600a41ec8017008a228c00680f103ea017a078cfa7016a4d5436f405f81c600a400b815502960114451829f0536047402f8bd7026214aa02fc0290036228c0aa829b001a005c0a5829f023a107c09d80e300be1494078935519820c24547413b850e22ca098c31f02ee48d415a818e81e31424283852526aa06640c785372ab1017e01480450536228c95f805f0b624d54098831d0f621454086850504c5038e014801b002e0f6437e807b02aa01144518039258a003cab7864d26b6019c00481f5053e10a420f8ba305ce160c2a28a2d1981017601483d90169005e4518025008a07fc2ce93c703f6054401482ab02b2020c02e8519002e05540a588a301c60bb40788039258a55bc8bd8943148e29ac4a88a6f00d608aca56926314e22ed43b3929081e34b9c3ce819b077d038e2bb840d0f3903761be85268157014c4518063005201144318693023a193420b81f71a2e04dc0c781f5151e02acaac80dd0e4e1e6c039852706fa0b647118487209903760c78d17063e328429c8fed21a6067c80e40ab8a0a4ea42848b3f063e1a8c2d8907880ef0f8c27f847880a71a4c0178029023a019c27f807712621c9c22d8253292a2a3cac381f7019e18d4960813b06162ca41c28641110613ec28084f100a6))) (q (ReplayFast.packedGroup 6 0x4c5574095811a0edc02880130eca001c4f58397012a057c50084610a0e14045028a071bae0b245044095811a282a040c0a5002602041aa8114810302042d480510e2a15f41f586bb0172030499781ad085a0032040c01306aa24e2028c0a506aa0204009c01300a2235c0524013a81a05c43b287250dda503434b86910dae044c02581ff22aa004c0288699011a1ddc483802880a30024028809509b61bac9e8817101ea02f2028c05101eb005c0a5809509b61ba437686970da206d430186d702e21d942f080f500a60e4207ac017054227fc265940e812b1a5c3488209012a4f4407a4171885a1a4434b8171012a082407ac509157a03d20b8c71109b504e65b58b91285204e20b5c3d1138e04dc1ea82470ee64b32065c0e50195009e013881e81570c140554167894a10e20b2c13f07a501ce09e8072823b1cdc08e41638aaa0b920aec0210371056e0528b9682670a9c76d413182660002097c22509bd04763a1842682370c641d340c5895209ca05fc28f03e102be0528372813f07841da85fe813310b44df872680ff1f4c1ed83172111019631b817d079101760598035800e0b7c0cb805d069e0d5405f818926121934032807f013205ec04f8331001e059c0b28255006a10a427d8a95265e2d3a04fc2df0c9a065c9848007071a007404983f5013e22b485d91632a42095204fc01d07f627a41c38685001e10a408f4099878602fa032c05d02aa017416f80bf0c9a11ac1ce819726120e9431c834f044a003c04f8429015e09541cc9495013201944c485d513060a8c12640bf88ea017203fc15500bb0b7c02e807f017208443068197023602343b284890e8202fc1bc812f0e4209d41e640bf80fe065c16f80b900ba084408d84890e82083c05f93b70a7e001c55a8509051a047409894fd001a03148b181d8826306b43d9837b08221ca208ed30b035a388a08dc07f032e4edc29f8007156a18141d4811b13d60e340e186470c82142400383dd0a721b9491690d30d062ac42a38256823701fc16f8605032e4edc29f8007156a062c04881c9023a0e240c38c531c4501fe0ad82df0262056c00382df00ba1d3c23f8da9071a0e9403f806702362f5a03fc07f05bd056e0038ed280bb0b7c328805d026300e403fc00f04b5017616f813104b601fc02e4131801e1942091c4fb0345043e06083030cfa082a077c0ef02b2115c5d940ef88c611540b840eba57e28ac0ee82f7279d015e02b83f281af0b7426c40b984a6005c12c40ad836e3e5a03cc00105be01e412e8269053a02b4536827713b6388c215841f0c8202d486940ad80f2097416f800104d219342288a4505360a7421480a5015a23d4708942f004220e414a8b4e815b01e412e82df000209a43268451148a0e2c14d829d085218ac8dc80ad014a02e41ab937d037e10ac15784e114c902e649889ef00921034484407980f21934000807924e606a421481b105be02c4215841f03ee099c0ea80b58216025c6078122804723c417181f9004502b600082df018e09ac939807994da029415b400180f217cc3dc800914e2056c118800105be035c05989dc80f302940ca8130800301e405a82c7058629b43268429017201e405a82c300020b1c536800914e2043c05681fc817301e405a82c3058e29b40528a6f017201c49628a5f055102b603c80b5058600041638a6d015a002453880a5021e03a44c4877f043a1c1c34f84d103a902b603c80b505860b1c5368009000201e405a82c3058e29b4523864d014a29bc05c80ad08e20aa2056c64d26b6297c03880ad116629dc21484970efd02d6052813103ae090c05a86fb000208c41a480eb0ef64e4c01c82d881d7009424b91ff118a188205ac1d704860024077407983321ee43268079147e02940ca846b15ea02ec03a8a5e80f3056c154400184620b7c059807900020b0c0528b010be601e2000c19905be000405a839701dd02d63dc800907410006052813102ba02d43ac867d00f20d241d587b901d61ac49c5889b1126210441294ad05520afc3b781630c46068400084510dc24abc2a080e2816b01e40ae834909fe02d20aec3e5033501e603c84b313b901e63dc807902b60aac15484fb14ce02945378761147e0f5c326846b14c5056e96287b880f31ee40ba83b1021a01e415f92b107620294538843903a2012417c4079876204340528a6f0cfe1ee41bc82a90ec2498c29b924f02ba056c42d8a5d14d220dc25d847b00f2193206bc0a514de0d0405ad4ad0551029613f87b901ae05ac36b81c504fe0b7c0aa847d014a13e405a89c704d20a640c6886f12260bfc5d481dc814b035c0b5827f08fa055436b81c505be1e4c052808d068a1a0c485886f03ee09a414c818d06fe2972052c27f0f26035c0b5847d02aa1b5c0e2814d014a29b44ee810d0c820b32052c025014a242c1388883035505ae10c80d70dae09fc23e8353028214040b58153138e0734a61421981ae09fc10c89dd08fa053406b8155038a09fc28385010f26271c37b421981ae055410c81c5192209fc11f85110f26053425c8b30847f0d4c06b42198dae2f620e2c0d704fe0712042cbd9010a0c420e2c15300b1035e06b863526aa033c280932f0641035e06b827f0a1214044e387b3137e00320b5c1a9019e05aa06bc93904fe035c9aa82b9035205ae284850100b2) (q (ReplayFast.packedGroup 6 0x1a8c235842b292a1b8c3bf406f80ba193420f8429085611c4032802b001255bc03a8017001e0a7c14d804b02260924351806f115a10d402b8b1d160a14ea03ac1550c9a10a4215806500560024112863904aa54844c481d50baa001c0a286a3007e22bc437406580ca044c0de806502260524082406580ca010403884a50c9a55bc1128007002e10a403d8155006a00e4033842b083e0c6c03a8081017b01240bf89d2810319340158189001228b400380d101020c3479a40758c9a00ac0c4807481771c1c38282a680cb1934214864d08d61934004842b00ca096412d9495001e0a7c310898903aa28ac05980bb0efd0196326802b0312001c01a80b30162107c21584a5001255bc1128639069e02f427d815300ca26240ea8a2b018a00fc2ea88af27d621bc1a181dc818b0a7c14d824900de1dfa032c3e309920f84010829f0b4a23d4176806500e902f6326802b031200d4059841f08560024ab781b10352148c27d87f7145a075205dc30911c501be2a2837106ea20840d781b106c21b8c0d2806e812b525473882ba8103001c465405b985a0002024c05b009202047c5823b210a190404a864d14da094c00385bf001a052c441802f0016138c9b387a723321e8c415800b210203b484286411f16001c5e3858d27ce165437d86cb090a1294351898e812b42147c5823b000e16fc0a5800b26ce1e9c8cc9551083e41f2041c4310bf208ec0038669178d020600b804880b7012400b8049010210a40024055810624046854047844a0382002c42327a2001484e804707e2423a023d3d11f2a052c0059095213a10b4853833900660f6401d80471432018c452822500ce054409f809505260a0c02a844b063a0d8c13d40058296002c00280bb04ca3e3c848805b116d02ee25f91e90b3a22940a593d1008e10b405d864d1a160b4c08080d681774abc27f873701bd0016216814b27a202ec1328004817702ec27d85050c9a052c0058d0b0192339c26c8319058102ee9e8814b0176011c05e8225029e0d1c41c8903075e0b4c3918d0b0e0200241e540bda7a2011c002863f16f24b1413c8c970726142c09f806709e902ee4e2800a81530c640054081809210a484d93d10266052c040834707e24232040cf9300160c6401d8225116e1eac8fc83f1211a2294a3d90a08093020474c804908523a4a040c4511d3e18fc0408042812b16e425181ec810301247498081125e0252040c0811d3e114431f8042810339d40248e930102108c74b4081812a02a4040940d1d41020674f808104823a72054c3ff01023a740248e9310e645b4a008ce30862067428781db1d3502560408e9d00923a4c74f801d0e0e025474b80bb1d4217040628113017a002c73a84b709320a3c08380a91d02143474d84bf20a1031605d8ea100923a4c74f80951d2e020474e801d1cae0ce414b800b018a0d6c74d40bd8092064474940bb9d3e025474b80811d3a007422880bb00160ce472b80bd1cea0a6c3268490817b3a7c0408e9d003a025474b85b90e0e24fc147861901523a041ac8e9b0202384205dc4511d3e18fc089804384b64e4c02140958092108c7494081809210b474940499d3e02ec0898e570102007414b80d50176012404a8e9d078a129425380bd1d3603dc0598120810302ec0898e57012a3a741e285970c1e020407a817f094e18844418e9a81eb044c9c940bb878a03d40058e9301763a8425c918b100e201443f9199024a007414f800f05a9049618b80070d1902ee07a8e93184e002c05d940d1d3a007425a80070c821c1c63740f5800e395c749800b01763a7425a80d5a72605fa05ece93017a02ec74e40bd896a05ec00540bb9d26025621583f71d310206074802504b2335a03ec641188d006e040807d0a12006a040c07d279e2c9203ed2c50c9a001c54a807588a22c8c0f480b3085610a44fc8095164a0024015846b16522c6c0bc853925ee01f4589885700e201d440e8a47010238240ea864b07a24bd47298ae2812b18e400d408180ba0204326801a81032c8c00d837913f2002401583a1164e3234590841f254101f60f4802b08d62c9c58d80bb14bd006e5928b2305ce07a429f80c1003607dc1348b13077227e40bc80bc8037006c02e89f8803707a4591847d0a7e030404088c900fa0b9c0e3858110ae20740388b250036060c9968b1b0f6648e41f7804f009a0d849d28b290a7210b4567401b964a07a4591847d0182020406a8b1f0a0204b4464807d05ce071c2c088592396215c422881d162605e4594809516361ecc22e923907fe0fbc027804d00362c8413e86ac80372c8c6ef8379085a006a04ac095164503560f48b2308fa14fc060808100fa03545928dbf16362dc499683b927062c3c17789f9073e04948c18b208103030429f808116364cb4932825d01ea0ee44fc40f596262c941738b2303d21fd405ecb2900ee4f3a04ad3830e520e7c1ff8b210a5a21a2040cb2300fa0b9c0e3858110ba1e14a5381e880fb07a43b0875d164e2ca403bc509002601f42808b81014a0d5403b8115045642fc4e38b4b035a4e0c09c407d88c2025404683b70102004c05e85370af621648e591ef02e201f401a40bd814a02542d480bd0a0e2de205ec175017a03d20bac76300a20de494c417180a20de400987650a0e2d643f982c916b903d62838b74817b) (ReplayFast.packedGroup 6 0x12c089842300de005c2ad9577278a096498592350bd2168c15a808d00ce286c1ef879b00120d041a7816b0181019e00484190b5e019a037c55b2aee1a542e7808d03de073c0b084110012019e0c78009002e342c84483db02ee2e12018c6950b9e00c4211800d0bce073c208949480631a5400ac015086d00a60048023053e00442ad9235009655dc9e286950b9e0144046829b083e00a40188217042a0924108879b00e60f54060818f0b6204dc1be8b18806355dc2e786950ab648d401493c500a20ad4004820b08a219cc0468031048e019c234822b076e02e41a0879880cf141401ec0090f6500c60048a1b09ee1eca014c1ef0c12073a011c29b00960a7c01180a1016600f4033800903ea057418f8545006208440144067807a02cc032c00905e900f60328067007a008c14d829f050602e4125801d0dfe19042dc83fb009e406420f8dd3215a21cc043916922da51f4a0083f5054610c413090aa80cb00f4011829b053e0924127806f003a01941fd9019033e3fa2037c0090096008c0fa80b304920c7a033c009016600f401181f500960a7c0378249063e019a037c017001202cc050803d004607d4008829b00960a7c091831f05ea1514108815d005200c2033c451049e4222032c3fb01a500a61b08028807b004426a803d004607d40259384807b10b401e8011053e02cc283805f80120c0c115810f031e0bd49b7403d853e0a6c011926503ea00440258113007a124c12483bf085a00242148b29064a03ca01ec00900460a6c0ae829f00be07d40258429014202cc01881f701fa25d418f8545042200a696186f5039d008e8ff80010892004414d804b053e044c01487eb00ba166401184e10226005c215807e804704048dc91bb17c222ac39e802280530024014829b08920044252829f02260a0c23e87dd045e0f2417e803d21ae01f4810402980ba0024014405d801211f2014c15b0cfa0d12008c0b3001200442e7829b00960a7c08980a100ce014402e806f0d4a198c332806519c2255c0144065801200a40ae81eb00c901be224801080cf004402593c5001200441d9829f0226028414d804b0dde1a8c5098663005205740f5835500cb005c92083c080bb01442e7805c8023004405981130012056c3c9847d0cfe08bc086802793ba002450682cf02bd0046004806701660a6c025829f022607d4008824900ae0ad4ab9831f00ca01bc5bc80270856388a037d3df173619fc5944065a1ae40840cf8ff080af00240c783ad04161d3406040118012005c14f806701660a6c08992410eee00441d68029274a015a008c0b300220a6c14f811322de1d0cab9837503261514037842908560192037d0cd230a41ca033c00901660a6c14f8113014a0144033821b06aa005c2168d2d0eee10ac28080290a8a0acc997833e80230024037829f02260044046805100ea03040c7874d041501d6004829b24ca02046854011802201bc14d804b053e044c059805703ea11448ab80dc80af002406082f50776063a008c0b30012044c14f829b00de000403a8081015e0a8c0258283014200440c090d7204219148ff8057216e10943dd90c6802313a48ff800900020dbc93280a500220ad413888f10c8e4afc4c7401180021144319801081030a7c2f8407580120a6c00092651a1501be004829b00ea0eb2032c06500dd01d6932838e80df0024033829f0e4e0eb401381f308de0e145be402780120a6c1d6926516f207d4025829f022609242d0809b056a2f844588535036225543a180270a46190439a90d280cf312414f87270536044c00b80b30dc60d5428081a280cb0a7c0898057053e1c9c14d811301661b8a02ed2070d490016228842f000a0944211800507e226fc889823b029643fc06c8f3e800b00244df8645047629b40f283fd0846001412a8ec701065252002c00908a20f140a58155000a00bc0a184ff09b1016e02d8fd10c820554004804714da4f447e98f91020a05440a186cd00b22c9a02dce6307fa10a47e240438226016c7c2804280b7016c01b811307f654fc021405b8012044c11d8647028a29b2021c14d008501060f1849d1fa900e60a68b4e80572bec11a400f83a2055a004c009001e01044ff883900b5002601c8009001e01940a6864d005610a41ab832300ba10ac238841f08d6019c03a83a1074a0a74058956f00dd01d60078093003a1dfc37f8435115a0feca4a80ab15a602d48254067871617cc5d54065801209fc3518039001e0d5c224816917fe141427d84c100ba55bc0328067074a0a741d080b100df22a452a800080cf1dfc4e3800080cb0e2c2a28b9519264eb45c6403984fe00e403289d701d217d43104065806a00e4004800f0c9a10a40748505016602c420f846b08565254ab781d5000218ac0328777248245bc29182872726025a032c00f023229540354039801e00043158af326b60b7c3268009016602c42358429085603a4a4a81d523c6142c1f4810b092a4e4c14d8b8e801f01bc032803904b602cc007406580ea019414f800e80cb01bc12d80670172018402092c500ea1934032802b00124d6cab7842b083e0c6c01a80a1053a478c1e7905101fe395203ac06f01721934032802b26b601d412d92c500ce11ac01a82a102a2478c0b2830b01f501d603780b90c9a0194214802b0012003c14d8113002e)))) (q (q (ReplayFast.packedGroup 6 0x161c27f84c70052503c058801106960084266948b028a039c01180b916ae05bc58e82c5002a037a011c145044a4a940aa877f145607542ea80390f4100860b98022802b098c91184ab279d003e16f800900a214149d48769082a1c9c3929235260e26ec0ef80c30dce0e042e6809b08d2487c04a82b522de083406382eb03f6027400a40098042003c28287690df6055428484ff029a4cbc0b18751000e009c112834f049200fc2ea81d5131228ac00487db10de17ec22980971305009e282800f00421d4427f932f029a055420a805d015e1bdc01340218a121da40078505029a1054010871f23ae197c15a805680434ea42348769001e13fc0e88505029a4ea420a867302aa0d0422880250042039422986ab1a1a29bc074875f0d9e226c420882514c6187c0d08a66804304f40aa8749144a022412a400f8a0a4ea43b4800f0a1213fc3a8802108d200c438982f1017200940358a650c42052c41c836a806310543b48751001e00849d48469047a1c7c8eb84ff0a0a197c03380b100220ad40a3803b05ba2c72010d255116604f4925400fa75210540078021022a1d442348067008608442828415150e051c02b40218ea200dc007804b0ed21c4c0e0802100c2083c0e8810880431da400780370e260704111801300960084112850503a213fc9978031056208a400382c50c4201c400b80bc80971da438981c10026141420a91ad0446074427f814b00620ac435f825a80431da438981c1002604f401b85052752012c010822308de11a4a4a81d109fe049c0ab8031002e0ac407d92230e8e006a025c7690e260704009813d001e00dc28293a90096088c234949503a213fc0758369027e0f3c045834c809701a403093a90b0e055a007c0370a0a1da420a804b0e2607042b181bb29e246b4007404b806e1da438f86ed0a86451c3a8804b00d627fc310404ba7521da420a92750b0e088201bc12b006d010e3b48415065249f406d4037806e0cec09e87690e3e04743b4871f0dce1ba40e88157002e27fc1af87510ba500de35e8335008600dc023c5f300c5010e02587490d8e08341098043249617342e78047066a0744193804d0e8e020a026c50527521da4046922308d2027a025c0432496173c0824047a496010c2e7820d0a0a1054082800b011a020c08680d08087492c35e86c1116900ee38f893b0ccd00de055807f041a139a018c71908a50026380803b023616543ed400588520f140028265084610b4003804b0012129426a84d7097e0b441d18031006e3f149bb91252aaa445a01bc3c504ca108c01b8f451dce3d347a48701115e143c11b4037878a0994211803722d63eec7e1822711a500de01d8203115e4482018d1191f9244a4100822e801301348ab804b000a10b421483c50b9a00dc0048f8526725374a718319096e2c72004c3c5000a10a401b804b084610b407681cb0d1e500c07a4005809600140048423085a10a4026803101661c2404c816d0896010c0a5815501b9010e000805500ea190c02f4031800e034a002c9bf0a0a10a43a8842319e600c42cc804701aa00140a58042800b10b41f883fd000a076c4798516800b0024216842900ea00cc05d80052221011e6798599085210b421180a680130134214842d0846012c4df80470012035c0b680cd008602d412a805b091a0d441b6405b84aa069c65982e680130f14038814b02da0024323844b019205540a8804900b204c42468efd114a13ec07683f905cd011e4df803501660a74025800708461d44042814b008e191c02d862d000a00c4380822f124a1854439887d22d245b43d693671f8250847bb82a319c614cc06840318062122c05f405b937e02140a5804b085a0a9c043805b018a3bb2043c9bf010a0a9c211814b085a1d4401a80b3053a001c1f880f101ee021c062903a81ef031488d40f19e823d5c4528207075d021e04385fd10c21d4c14287a3054645b405f80d10816102429984312222525480140c5896e0eba042c0c50ea226fc214842d017e021402584cf00e90316214804b010a09542168423137e1d44225949500ea00c2002c423085a001402d4085885a012c4df8751018a191c04280e8814f13fc957873b1df901d650881e70e020942033c76901b5015602a846108c6019a02ac07508be03c200fc013003e112c285813100a9018e15b80e880ab007c22384f1014d007e2ad80132642030c2a5805501ee029c00f84f107cd007e38b87110a96156c009932100aa007c2aa806300da04d4285401f8832007c2b740f788823644a1c405588421074006400980120152075c00901d501660048058819b002406640f580122c92079c00907a903be004852481db00245bc40e9801229b2070c0090471037e00492be81bb00241de40d980120e6a06bc009025d0356004838e81a7002414640d18012063a062c009068903060048116817f002418140b58012087a057c0090f2502ae004815a81370024328409780122b72046c0090759020e00480c081030024115407f8012082a03ec00915fd01d6004815880e7002409d406f801227da033c00917bd012e008916280630024077402980220a82011c009030a063200ac5d50efe28ac0ea8983131207740bb80be80230a7c0118051002255dc34a8029002a008c14f80110ab648d414d8051014255dc0148031056a) (q (ReplayFast.packedGroup 5 0x2d3a012c00303ca0c540be83368017000c0f2825b00010026016800b004a0b6c004813d01b21b5c47a8c3d0cca054c0a084fb00821e9400181e504aa34343c38d130df100960058665027a000c0f2825b2726009c222850300f1002e00380250016006c01981a700660fec00181e5006e05fc015822d051638e201bc4a517723ada012c00b0036009401983fd009e000c0f2804104aa0cb4a4a8f67011d00ce00181b2804b000c72183191d79002e00181e500360af40f1800b07f60112001c02d00064f44012400382aa006c001803703ca002c189811117ae41cc2158052804b00b4001801b062a07940128007006601341198cf901260c641fb842b2199000e01681550006006c03883c500924f440f1400382aa00b4001801b004a00d402a80630172015c1f6829d04de00ea02bc01b00e21cfc024405583ca000c00d82dd0026029401a80b9053a015c13783ed00771d1c00583012081000e0168007004a015409e8035053a016c35184a50a0a05fc01d80010172006c0388049061a3bec79b8641000e00941b3887310fa17d48b687ad001a516c20f803d00060c3c797405b80aa04f401a829d00ae029405c8007004a07940bf80a1016612941e783a1142a0b849828cb724ca03bc00640578d9600d400d807100920c3479b8efb0bf61904003802527ce0d9c059945b10e6064c00187c880ab001c00d802500e2079447c81e30062002c024803504660c649b390a70f4e466414e842b202e2e7c322836680970794025404d83ca213a01bc307006d00ee93281f70075012e0258313023d012e1028092804b08944ff8024808f01f492f850900aa066402380771605011e57e804d00961bec023839513ea006c02b86fb009a012c57e8047072a006c0cc807d08ca1f1c4fa404b95fa016c0cc807d08ca1bec023804b003602444fa87c700af043402b405b80fa2c0c028925e80ab2c042f6807c808f2c0c0798055008e01cc037846102f1011e079805b008e27d202dc0f30336117c0bc40578a0e2bda02ac0b306662c0c025c04b033101360038a8c80970384025956500dd012e00d807f00fa119432094ce808f11940bc402d805a0102004c009004e142420a83a1074a0d9405080b1029a07440f580a3008e033c2828056808f07440f580a3016e001428284ff093e199c023832d05c20d3c1c140478aca03b2021c52d01c5010605586cb008d00ee01e800c807328ac31082f703b900de1868092806301047c980a92151009e004848e80470b7400d402192ca28aa00ac635019e0c82007c269005100262aa800f0012014428293a90ed210543a893a30b5e1c9491a930b0dd2) (ReplayFast.packedGroup 4 0x19c26d400784b6011c027859905e6013c35c825b00f602e402480cb0b4a16643be801b028a141c00386a70f99011e12d804702a20162023d26d000f05142838501093e00bc006804d08560092001c00307da001a00ac015008d019e15192fc80cb0a8c068406385460a02030c2a300c900060008c1480bf00045e7405d8002274a02dc2a3126d015e00085d480ab0a8c098404f85464c12026c2a30119012e151808080930a8c1ae4045854601fa01dc00103a500de0009398806700047c2402b80023faa012c001244500760008e5e801f00047da400b84d2011a004c0011f59001e0008f98800702b4000c0410006079412d8007000a00b400d800100960fec0044007806a0894002801b000e00b400782db0dae0794001803f28b61e9c8cc87ab101216fc14e801d060200941fd83c7001638ec0b38c42804b0004148890f1df500760f28003007e16fc000802507f60072012c0010522243c804401d9c7a3a2c25a83c6801f000400181e512dd002e0008003059500260008003003a0c4c17d8e3c8003001402080090002002c0f2800318760cac00780348017002400d800b005a000c0f283150252540432080e880170004004800303ca30ec12a820f00164d7c39e81be8017009400d4001800200b40f280030036002c0048255126e))) (q (ReplayFast.packedGroup 3 0x554003c42904b601c400d800307b210ac1e78007004e00f4059841f002600dc00a8055064202dc0d88009001e4a4c02280650096297c021400f8d462b9432080c08013003c1f680088027000c0178bdd00a613c427d80e50d45001e018802302020004270864101d9000e05283550a02141c00180b9265e001c624878300b1001e02e80170c41000e003800304b614242808151005e016400680150079000e00180078a5e006c05c8017005a141c280932f004200e400983b2800702e412d807b000e01446ff802900321df403180030122018200cc25b003602e403d80071bfe0f3c0148a870d7a097c00c8a3b0bee) (q (ReplayFast.packedGroup 2 0xcc001800d005e525444184fb09fe03b40008025003e1a8a003c429000e006c141800904aa00fc02b802b085601b49979495110610ec64e84f309e210f401280b10166028416b800f0016040c1b08013053a017c32083fb1a4e0072009c4ed0051002e332832d00b6313c0058cb6801f25bc0a980f88013) (ReplayFast.packedGroup 0 0x6a01040168011000a000400381550075000600280b9000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38020 : (runProg 6 (evenMask 217) (s38020,get4 s38020 0) p38020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h52 h70 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,Z7382,(R u1 Z3 1)⟩,⟨(R Z915 u90 90),(R (R Z5127 u32 32) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1885,Z5971,Z1885,Z1885⟩,⟨(R u113 Z2739 113),Z6631,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3830,Z7646,(R u76 Z184 76)⟩,⟨Z1075,Z5306,Z1075,Z1075⟩,⟨Z2104,Z6166,Z2104,Z2104⟩,⟨Z2983,Z6806,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4378 u32 32) u90 90) u96 96),(R Z7774 u118 118),(R u65 Z452 65)⟩,⟨Z1296,(R (R Z5462 u32 32) u96 96),Z1296,Z1296⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6290,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3194,Z7096,Z3194,Z3194⟩⟩,⟨⟨(R Z697 u6 6),Z4784,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1508,(R (R Z5739 u32 32) u96 96),Z1508,Z1508⟩,⟨(R Z2479 u44 44),Z6492,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3328,Z7220,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3683,Z7443,(R u65 Z25 65)⟩,⟨Z967,Z5187,Z967,Z967⟩,⟨(R u102 Z1955 102),Z5996,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2815 63),Z6670,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3873,(R Z7676 u118 118),(R u102 (R u70 Z283 70) 102)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5339 u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2134,Z6196,Z2134,Z2134⟩,⟨(R Z3013 u90 90),Z6828,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),Z4502,(R Z7821 u118 118),(R Z510 u90 90)⟩,⟨Z1314,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1314,Z1314⟩,⟨Z2344,Z6334,Z2344,Z2344⟩,⟨(R Z3225 u118 118),Z7120,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z735 15),Z4846,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5820,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),Z6532,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3467,Z7244,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3722,Z7569,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u52 Z986 52),Z5218,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2015,Z6028,Z2015,Z2015⟩,⟨(R u52 (R u24 Z2872 24) 52),Z6737,(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4006 u32 32) u96 96),Z7705,(R u79 Z331 79)⟩,⟨(R u24 Z1186 24),Z5399,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 Z2165 108),(R Z6228 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3057 127),Z6852,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4550 u32 32) u96 96),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1394,(R Z5585 u90 90),Z1394,Z1394⟩,⟨(R u102 Z2376 102),Z6416,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3253 127),(R Z7143 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4885,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5848,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6562 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3524,Z7271,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,Z7604,(R u65 Z117 65)⟩,⟨Z1026,Z5257,Z1026,Z1026⟩,⟨(R u36 Z2048 36),Z6131,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2943 113),Z6757,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u70 Z392 70),Z4170,Z7740,(R u70 Z392 70)⟩,⟨Z1273,(R Z5419 u90 90),Z1273,Z1273⟩,⟨Z2187,Z6256,Z2187,Z2187⟩,⟨(R u63 Z3127 63),Z7042,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4694,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,(R (R Z5660 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u102 Z2394 102),Z6456,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3270 63),Z7177,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5068,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1812 u100 100),Z5871,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2633 113),(R Z6594 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3572,Z7334,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3639,Z7413,(R u1 Z7 1)⟩,⟨Z940,(R (R Z5143 u32 32) u96 96),Z940,Z940⟩,⟨(R Z1894 u38 38),Z5980,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2750 u118 118),Z6640,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3845,Z7653,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u24 Z1080 24),Z5311,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2109,Z6172,Z2109,Z2109⟩,⟨Z2988,Z6811,Z2988,Z2988⟩⟩,⟨⟨Z476,(R (R Z4426 u32 32) u96 96),Z7781,Z476⟩,⟨Z1300,Z5502,Z1300,Z1300⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6304,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3198,Z7106,Z3198,Z3198⟩⟩,⟨⟨(R u70 Z708 70),Z4794,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1518,(R (R Z5743 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2504,Z6500,Z2504,Z2504⟩,⟨Z3413,Z7227,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,(R Z7451 u118 118),(R u65 Z29 65)⟩,⟨Z972,Z5192,Z972,Z972⟩,⟨(R u102 (R u70 Z1963 70) 102),Z6002,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R u127 Z2840 127),(R Z6695 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3879,(R Z7687 u118 118),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1155,Z5360,Z1155,Z1155⟩,⟨Z2142,Z6203,Z2142,Z2142⟩,⟨(R Z3017 u90 90),Z6832,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4526 u32 32) u96 96),(R Z7832 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1364,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1364,Z1364⟩,⟨Z2349,(R Z6343 u118 118),Z2349,Z2349⟩,⟨(R Z3229 u118 118),(R Z7126 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4854 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5828,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z6538,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,Z7250,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3739,Z7577,(R u70 (R u65 Z66 65) 70)⟩,⟨Z998,(R Z5227 u90 90),Z998,Z998⟩,⟨Z2025,Z6106,Z2025,Z2025⟩,⟨(R (R Z2906 u116 116) u118 118),Z6742,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4026,Z7714,(R u79 Z341 79)⟩,⟨(R u24 Z1194 24),Z5404,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2170,Z6234,Z2170,Z2170⟩,⟨Z3068,Z6863,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z605 76),Z4630,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1409,(R (R Z5602 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2381,Z6426,Z2381,Z2381⟩,⟨(R u127 Z3257 127),Z7152,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4894,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1755 102),Z5853,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2550 49),Z6567,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3542,Z7277,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R Z7628 u118 118),(R u65 Z128 65)⟩,⟨Z1051,(R (R Z5263 u32 32) u96 96),Z1051,Z1051⟩,⟨(R u102 Z2058 102),Z6139,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2953 113),Z6764,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4210 u32 32) u96 96),Z7747,(R u1 Z408 1)⟩,⟨(R Z1282 u90 90),(R (R Z5432 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2214 u44 44),Z6263,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),Z7047,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4726,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1481,(R (R Z5727 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6463,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z7187,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z885,(R Z5074 u90 90),Z885,Z885⟩,⟨Z1817,Z5915,Z1817,Z1817⟩,⟨(R Z2645 u116 116),Z6600,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3582,Z7343,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,Z7426,(R u1 Z15 1)⟩,⟨Z950,(R (R Z5147 u32 32) u96 96),Z950,Z950⟩,⟨(R u102 Z1900 102),Z5986,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2774 u38 38),Z6650,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,Z7660,(R u65 Z232 65)⟩,⟨(R u24 Z1087 24),Z5326,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2116,Z6186,Z2116,Z2116⟩,⟨Z2992,Z6818,Z2992,Z2992⟩⟩,⟨⟨(R Z481 u12 12),Z4450,(R Z7792 u118 118),(R Z481 u12 12)⟩,⟨Z1304,(R Z5514 u90 90),Z1304,Z1304⟩,⟨Z2304,Z6311,Z2304,Z2304⟩,⟨Z3209,Z7110,Z3209,Z3209⟩⟩,⟨⟨Z716,(R (R Z4802 u32 32) u96 96),Z716,Z716⟩,⟨Z1525,(R (R Z5747 u32 32) u96 96),Z1525,Z1525⟩,⟨(R u49 Z2514 49),Z6510,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,Z7234,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,Z7467,(R u65 Z34 65)⟩,⟨(R u52 (R u24 Z977 24) 52),Z5201,(R u52 (R u24 Z977 24) 52),(R u52 (R u24 Z977 24) 52)⟩,⟨Z1977,Z6008,Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R Z6710 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3885,Z7691,(R u102 (R u70 Z292 70) 102)⟩,⟨Z1174,(R (R Z5368 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2146,Z6208,Z2146,Z2146⟩,⟨(R u63 Z3024 63),Z6838,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4534 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1375,(R Z5568 u90 90),Z1375,Z1375⟩,⟨Z2355,Z6402,Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z7130,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4858 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5835,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6543,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,Z7256,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3746,(R Z7586 u118 118),(R u65 Z70 65)⟩,⟨(R Z1017 u88 88),(R Z5231 u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,⟨(R (R Z2910 u88 88) u116 116),Z6748,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z349,Z4046,Z7722,Z349⟩,⟨(R (R u24 Z1204 24) u32 32),Z5409,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨(R u108 Z2174 108),Z6244,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3100 108),Z6870,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4646,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1429,(R (R Z5607 u32 32) u96 96),Z1429,Z1429⟩,⟨(R u102 Z2385 102),(R Z6442 u118 118),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3261 127),Z7159,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4900,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1765,Z5861,Z1765,Z1765⟩,⟨(R u113 Z2577 113),Z6572,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3553,(R Z7288 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3797,Z7634,Z141⟩,⟨Z1058,(R (R Z5267 u32 32) u96 96),Z1058,Z1058⟩,⟨(R u102 Z2070 102),Z6146,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2961,(R Z6777 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4272 u32 32) u96 96),Z7753,(R u65 Z434 65)⟩,⟨Z1287,Z5450,Z1287,Z1287⟩,⟨(R u108 Z2223 108),Z6268,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3163 127),Z7056,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4764,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,(R (R Z5731 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6468,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3316 u96 96),Z7193,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z889,Z5085,Z889,Z889⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5959,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 (R u36 Z2666 36) 52),Z6608,(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩,⟨Z3593,Z7352,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,Z7434,(R u65 Z21 65)⟩,⟨Z960,Z5177,Z960,Z960⟩,⟨Z1923,Z5991,Z1923,Z1923⟩,⟨(R Z2778 u38 38),Z6660,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u70 Z275 70),Z3861,Z7669,(R u70 Z275 70)⟩,⟨Z1107,(R Z5333 u90 90),Z1107,Z1107⟩,⟨Z2128,Z6191,Z2128,Z2128⟩,⟨Z3003,Z6822,Z3003,Z3003⟩⟩,⟨⟨(R u76 Z489 76),Z4482,Z7802,(R u76 Z489 76)⟩,⟨Z1308,(R Z5531 u90 90),Z1308,Z1308⟩,⟨Z2339,Z6318,Z2339,Z2339⟩,⟨Z3216,(R Z7116 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z727 15),(R Z4822 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1536,(R (R Z5751 u32 32) u96 96),Z1536,Z1536⟩,⟨(R u113 Z2525 113),(R Z6526 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,Z7239,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R Z7477 u118 118),(R u1 Z39 1)⟩,⟨(R u24 Z982 24),Z5206,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2004,(R Z6023 u118 118),Z2004,Z2004⟩,⟨Z2859,Z6732,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z3951,Z7698,(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R (R Z5372 u32 32) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2156,Z6218,Z2156,Z2156⟩,⟨(R u127 Z3049 127),Z6844,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4542 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1389,(R Z5578 u90 90),Z1389,Z1389⟩,⟨Z2364,Z6410,Z2364,Z2364⟩,⟨(R u127 Z3249 127),Z7136,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4879,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5842,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6548,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3506,Z7264,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,Z7593,(R u1 Z92 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5241,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2038,Z6124,Z2038,Z2038⟩,⟨(R u49 Z2921 49),Z6753,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z375 u6 6),(R (R Z4148 u32 32) u96 96),Z7734,(R Z375 u6 6)⟩,⟨Z1236,Z5415,Z1236,Z1236⟩,⟨(R u108 Z2178 108),Z6251,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3116 108),Z6880,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z618,Z4669,Z618,Z618⟩,⟨Z1447,(R (R Z5656 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2390,Z6450,Z2390,Z2390⟩,⟨(R u63 Z3265 63),Z7169,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5059 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1791,Z5866,Z1791,Z1791⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6579,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3561,Z7320,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z173,Z3814,Z7642,Z173⟩,⟨Z1070,Z5297,Z1070,Z1070⟩,⟨(R Z2081 u100 100),Z6156,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2972,Z6783,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z446 65),Z4310,(R Z7764 u118 118),(R u65 Z446 65)⟩,⟨Z1292,(R (R Z5458 u32 32) u96 96),Z1292,Z1292⟩,⟨(R u108 Z2271 108),Z6280,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3175,Z7071,Z3175,Z3175⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4773 u32 32) u96 96),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1500,(R (R Z5735 u32 32) u96 96),Z1500,Z1500⟩,⟨(R Z2475 u44 44),(R Z6486 u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3324,Z7215,Z3324,Z3324⟩⟩,⟨⟨Z909,(R (R (R Z5104 u32 32) u90 90) u96 96),Z909,Z909⟩,⟨(R u36 Z1831 36),Z5964,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2706 49),Z6626,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3602,(R Z7360 u118 118),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z7393 u118 118),(R u1 Z4 1)⟩,⟨Z917,(R (R Z5140 u32 32) u96 96),Z917,Z917⟩,⟨Z1886,Z5972,Z1886,Z1886⟩,⟨(R u113 Z2743 113),Z6632,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3837,Z7648,(R Z190 u100 100)⟩,⟨Z1076,Z5307,Z1076,Z1076⟩,⟨Z2105,Z6167,Z2105,Z2105⟩,⟨Z2984,Z6807,Z2984,Z2984⟩⟩,⟨⟨Z455,(R (R (R Z4380 u32 32) u90 90) u96 96),Z7776,Z455⟩,⟨Z1297,(R (R Z5463 u32 32) u96 96),Z1297,Z1297⟩,⟨(R u108 Z2280 108),Z6292,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3195,Z7097,Z3195,Z3195⟩⟩,⟨⟨(R u70 Z702 70),(R Z4785 u90 90),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1509,(R (R Z5740 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u108 Z2491 108),Z6494,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3393,Z7223,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3684,Z7444,(R u65 Z26 65)⟩,⟨Z969,Z5188,Z969,Z969⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5998,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u63 Z2826 63),Z6671,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z284 70),Z3874,Z7677,(R u70 Z284 70)⟩,⟨Z1129,(R (R Z5341 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2135,Z6198,Z2135,Z2135⟩,⟨(R Z3014 u90 90),Z6829,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z512,Z4510,Z7822,Z512⟩,⟨Z1341,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1341,Z1341⟩,⟨Z2345,Z6335,Z2345,Z2345⟩,⟨Z3226,Z7121,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4851 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1550 u96 96),Z5822,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2530 113),Z6534,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,(R Z7246 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,Z7571,(R u65 Z63 65)⟩,⟨(R u52 (R u24 Z988 24) 52),(R Z5222 u90 90),(R u52 (R u24 Z988 24) 52),(R u52 (R u24 Z988 24) 52)⟩,⟨Z2016,Z6102,Z2016,Z2016⟩,⟨(R u24 Z2874 24),Z6738,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4008 u32 32) u96 96),Z7708,(R u79 Z334 79)⟩,⟨(R u24 Z1188 24),Z5400,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 Z2166 108),Z6230,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3061 127),(R Z6854 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4552 u32 32) u96 96),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1396,(R (R Z5587 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2377,Z6418,Z2377,Z2377⟩,⟨(R u127 Z3254 127),Z7144,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4886,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5849,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6563 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3525,Z7272,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,Z7611,(R u65 Z118 65)⟩,⟨Z1045,(R (R Z5260 u32 32) u96 96),Z1045,Z1045⟩,⟨(R u36 Z2049 36),Z6132,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2946 113),Z6760,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u70 Z394 70),Z4186,Z7741,(R u70 Z394 70)⟩,⟨Z1274,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1274,Z1274⟩,⟨Z2189,Z6258,Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z7043,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4698,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1478,(R (R Z5661 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2397,Z6459,Z2397,Z2397⟩,⟨(R u63 Z3272 63),Z7181,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5069,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1813 u100 100),Z5883,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2634 113),(R Z6595 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,Z7336,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3641,Z7422,(R u1 Z8 1)⟩,⟨Z941,(R (R Z5144 u32 32) u96 96),Z941,Z941⟩,⟨(R Z1896 u38 38),Z5982,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2755,(R Z6646 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3847,Z7656,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1081,(R Z5313 u90 90),Z1081,Z1081⟩,⟨Z2110,Z6174,Z2110,Z2110⟩,⟨Z2989,Z6814,Z2989,Z2989⟩⟩,⟨⟨Z477,(R (R Z4428 u32 32) u96 96),Z7783,Z477⟩,⟨Z1301,Z5503,Z1301,Z1301⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6306,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3200,Z7107,Z3200,Z3200⟩⟩,⟨⟨(R u70 Z711 70),Z4795,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1519,(R (R Z5744 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u49 Z2509 49),Z6502,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3415,Z7228,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,Z7454,(R u65 Z30 65)⟩,⟨Z973,(R Z5194 u90 90),Z973,Z973⟩,⟨(R u102 (R u70 Z1965 70) 102),Z6003,(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R u127 Z2841 127),(R Z6696 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3880,Z7688,(R u102 (R u70 Z289 70) 102)⟩,⟨Z1167,(R (R Z5365 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2143,Z6204,Z2143,Z2143⟩,⟨Z3018,Z6833,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4528 u32 32) u96 96),Z7839,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1366,(R Z5562 u90 90),Z1366,Z1366⟩,⟨Z2351,(R Z6344 u118 118),Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z7127,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4855 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5831,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z6539,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,Z7251,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3741,Z7578,(R u70 (R u65 Z67 65) 70)⟩,⟨Z999,(R Z5228 u90 90),Z999,Z999⟩,⟨Z2027,Z6108,Z2027,Z2027⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6744,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),Z4030,(R Z7716 u118 118),(R u79 Z343 79)⟩,⟨(R u24 Z1195 24),Z5405,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2171,Z6235,Z2171,Z2171⟩,⟨Z3071,Z6865,Z3071,Z3071⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4634,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R Z5604 u32 32) u96 96),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R u102 Z2382 102),Z6428,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3258 127),Z7154,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4895,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1756 102),Z5855,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2551 49),Z6568,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3545,Z7279,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,Z7629,(R u65 Z129 65)⟩,⟨Z1052,(R (R Z5264 u32 32) u96 96),Z1052,Z1052⟩,⟨(R u102 Z2059 102),Z6140,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2955 113),Z6767,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4212 u32 32) u96 96),Z7748,(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),Z5440,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2217 108),Z6264,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3153 127),Z7049,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4753,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1482,(R (R Z5728 u32 32) u96 96),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6464,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),Z7190,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z886,(R (R Z5077 u32 32) u96 96),Z886,Z886⟩,⟨(R u36 Z1819 36),Z5931,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 (R u36 Z2657 36) 52),Z6602,(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩,⟨Z3585,Z7346,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,Z7430,(R u1 Z18 1)⟩,⟨Z951,Z5173,Z951,Z951⟩,⟨(R u102 Z1901 102),Z5987,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2775,Z6651,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R Z7665 u118 118),(R u65 Z237 65)⟩,⟨(R u24 Z1089 24),(R Z5327 u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2119,Z6188,Z2119,Z2119⟩,⟨Z2994,Z6819,Z2994,Z2994⟩⟩,⟨⟨(R Z483 u12 12),Z4466,Z7793,(R Z483 u12 12)⟩,⟨Z1305,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1305,Z1305⟩,⟨Z2312,Z6312,Z2312,Z2312⟩,⟨Z3210,Z7111,Z3210,Z3210⟩⟩,⟨⟨(R u70 Z717 70),Z4810,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1526 u32 32),(R (R Z5748 u32 32) u96 96),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2515 49),Z6512,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3451,(R Z7236 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3704,Z7470,Z35⟩,⟨(R u52 Z979 52),Z5203,(R u52 Z979 52),(R u52 Z979 52)⟩,⟨Z1978,Z6015,Z1978,Z1978⟩,⟨(R u127 Z2850 127),(R Z6711 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3886,Z7693,(R u102 (R u70 Z293 70) 102)⟩,⟨(R Z1176 u88 88),(R (R Z5369 u32 32) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2153,Z6210,Z2153,Z2153⟩,⟨(R u63 Z3025 63),Z6839,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4536 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1376,(R Z5571 u90 90),Z1376,Z1376⟩,⟨Z2358,Z6404,Z2358,Z2358⟩,⟨(R u63 Z3239 63),Z7131,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4876,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1659,Z5836,Z1659,Z1659⟩,⟨(R u113 Z2538 113),Z6544,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3501,Z7258,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3747,Z7587,(R u65 Z71 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5232 u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u36 Z2035 36),Z6120,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6749,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z353,Z4138,(R Z7728 u118 118),Z353⟩,⟨(R u24 Z1205 24),Z5411,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u108 Z2175 108),Z6246,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3107 108),(R Z6872 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4650,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u76 Z1430 76),Z5643,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2386,(R Z6444 u118 118),Z2386,Z2386⟩,⟨(R u127 Z3262 127),(R Z7161 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4901,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1770 36),Z5863,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2593 u116 116) u118 118),Z6574,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3555,Z7289,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3810,Z7636,(R u36 Z154 36)⟩,⟨Z1063,Z5288,Z1063,Z1063⟩,⟨(R u102 Z2071 102),Z6147,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2965,Z6778,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),Z4301,Z7755,(R u65 Z437 65)⟩,⟨Z1289,Z5451,Z1289,Z1289⟩,⟨(R u108 Z2224 108),Z6270,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3164 127),Z7057,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z669,Z4765,Z669,Z669⟩,⟨Z1496,(R (R Z5732 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6471,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,Z7195,Z3317,Z3317⟩⟩,⟨⟨Z902,Z5087,Z902,Z902⟩,⟨(R u36 Z1825 36),Z5960,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 (R u36 Z2667 36) 52),Z6615,(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,⟨Z3595,Z7353,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,Z7437,(R u65 Z22 65)⟩,⟨Z964,Z5183,Z964,Z964⟩,⟨(R u102 Z1951 102),Z5992,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2779 u38 38),(R Z6666 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3863,(R Z7671 u118 118),(R u102 (R u70 Z277 70) 102)⟩,⟨(R u70 Z1108 70),(R Z5334 u90 90),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2130,Z6192,Z2130,Z2130⟩,⟨Z3005,Z6823,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z496 76),Z4486,(R Z7813 u118 118),(R u76 Z496 76)⟩,⟨Z1310,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1310,Z1310⟩,⟨Z2340,Z6319,Z2340,Z2340⟩,⟨Z3219,Z7117,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z730 15),(R Z4823 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1546,(R (R Z5752 u32 32) u96 96),Z1546,Z1546⟩,⟨(R u113 Z2526 113),(R Z6527 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,Z7240,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R Z7484 u118 118),(R u1 Z43 1)⟩,⟨(R u52 (R u24 Z983 24) 52),Z5207,(R u52 (R u24 Z983 24) 52),(R u52 (R u24 Z983 24) 52)⟩,⟨Z2009,(R Z6024 u118 118),Z2009,Z2009⟩,⟨(R u24 Z2863 24),Z6733,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u15 Z309 15),Z3955,Z7701,(R u15 Z309 15)⟩,⟨Z1181,Z5393,Z1181,Z1181⟩,⟨(R Z2159 u44 44),Z6219,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3050 127),(R Z6846 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4544 u32 32) u96 96),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1390,(R Z5580 u90 90),Z1390,Z1390⟩,⟨Z2367,Z6411,Z2367,Z2367⟩,⟨(R u127 Z3250 127),Z7138,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4880,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5843,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6554,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3517,Z7265,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R Z7595 u118 118),(R u1 Z104 1)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5243,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2039,Z6126,Z2039,Z2039⟩,⟨(R u49 Z2932 49),Z6754,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z380 70),Z4158,Z7735,(R u70 Z380 70)⟩,⟨Z1248,Z5416,Z1248,Z1248⟩,⟨Z2180,Z6252,Z2180,Z2180⟩,⟨(R Z3119 u116 116),(R Z6883 u118 118),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4670,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,(R (R Z5657 u32 32) u96 96),Z1452,Z1452⟩,⟨(R u102 Z2391 102),Z6452,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3266 63),(R Z7172 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5061,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,Z5867,Z1808,Z1808⟩,⟨(R u49 Z2608 49),Z6580,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3563,Z7331,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3816,Z7643,(R u76 Z175 76)⟩,⟨Z1071,Z5299,Z1071,Z1071⟩,⟨Z2083,(R Z6162 u118 118),Z2083,Z2083⟩,⟨Z2977,Z6784,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z447 65),Z4312,Z7765,(R u65 Z447 65)⟩,⟨Z1293,(R (R Z5459 u32 32) u96 96),Z1293,Z1293⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6286 u118 118),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3177,Z7072,Z3177,Z3177⟩⟩,⟨⟨(R Z693 u6 6),Z4776,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1505,(R (R Z5736 u32 32) u96 96),Z1505,Z1505⟩,⟨(R Z2476 u44 44),(R Z6487 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3325,Z7216,Z3325,Z3325⟩⟩,⟨⟨(R Z911 u90 90),(R Z5112 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5966,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u49 Z2707 49),Z6627,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3604,(R Z7368 u118 118),Z3604,Z3604⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7397 u118 118),(R u1 Z5 1)⟩,⟨Z935,(R (R Z5141 u32 32) u96 96),Z935,Z935⟩,⟨(R Z1892 u38 38),Z5978,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),Z6638,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3842,(R Z7650 u118 118),Z194⟩,⟨(R u24 Z1077 24),Z5309,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2107,Z6168,Z2107,Z2107⟩,⟨Z2986,Z6808,Z2986,Z2986⟩⟩,⟨⟨Z459,(R Z4418 u90 90),Z7778,Z459⟩,⟨Z1298,Z5486,Z1298,Z1298⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6298,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3196,Z7098,Z3196,Z3196⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z4788 u32 32) u96 96),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1510,(R (R Z5741 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u108 Z2497 108),Z6495,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3395,(R Z7225 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3686,Z7446,(R u65 Z27 65)⟩,⟨Z970,Z5189,Z970,Z970⟩,⟨(R u102 (R u70 Z1959 70) 102),Z5999,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u127 Z2834 127),Z6672,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3875,(R Z7683 u118 118),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u24 Z1130 24),Z5351,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2136,Z6199,Z2136,Z2136⟩,⟨(R Z3015 u90 90),Z6830,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4522 u32 32) u96 96),(R Z7828 u118 118),(R u15 Z531 15)⟩,⟨Z1343,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1343,Z1343⟩,⟨Z2347,Z6336,Z2347,Z2347⟩,⟨(R Z3227 u118 118),Z7122,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4852 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5824,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),Z6535,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,Z7247,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,Z7574,(R u65 Z64 65)⟩,⟨(R u52 (R u24 Z989 24) 52),(R Z5223 u90 90),(R u52 (R u24 Z989 24) 52),(R u52 (R u24 Z989 24) 52)⟩,⟨Z2019,Z6103,Z2019,Z2019⟩,⟨(R u24 Z2875 24),Z6739,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z335 79),Z4018,(R Z7710 u118 118),(R u79 Z335 79)⟩,⟨(R u24 Z1189 24),Z5401,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2168,Z6231,Z2168,Z2168⟩,⟨(R u127 Z3062 127),Z6855,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4622,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1398,(R (R Z5600 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2378,Z6420,Z2378,Z2378⟩,⟨(R u127 Z3255 127),Z7145,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4888,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1712,Z5851,Z1712,Z1712⟩,⟨(R u49 Z2548 49),(R Z6564 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3536,Z7274,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,Z7614,(R u65 Z126 65)⟩,⟨Z1046,(R (R Z5261 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2050,Z6135,Z2050,Z2050⟩,⟨(R u113 Z2947 113),(R Z6762 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4190,Z7744,(R Z404 u88 88)⟩,⟨Z1277,(R Z5428 u90 90),Z1277,Z1277⟩,⟨Z2209,Z6260,Z2209,Z2209⟩,⟨(R u63 Z3140 63),Z7044,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4706,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1479,(R (R Z5662 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2401,Z6460,Z2401,Z2401⟩,⟨(R u127 Z3291 127),Z7184,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z864,Z5070,Z864,Z864⟩,⟨(R Z1814 u100 100),Z5903,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2635 113),(R Z6596 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3578,Z7339,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,Z7423,(R u1 Z9 1)⟩,⟨Z948,(R (R Z5145 u32 32) u96 96),Z948,Z948⟩,⟨Z1897,Z5983,Z1897,Z1897⟩,⟨Z2764,(R Z6647 u118 118),Z2764,Z2764⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3848,(R Z7658 u118 118),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1083,(R (R Z5316 u32 32) u96 96),Z1083,Z1083⟩,⟨Z2113,Z6182,Z2113,Z2113⟩,⟨Z2990,(R Z6816 u118 118),Z2990,Z2990⟩⟩,⟨⟨Z478,Z4438,(R Z7785 u118 118),Z478⟩,⟨Z1302,Z5507,Z1302,Z1302⟩,⟨Z2295,Z6308,Z2295,Z2295⟩,⟨Z3201,Z7108,Z3201,Z3201⟩⟩,⟨⟨(R u70 Z714 70),Z4796,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1520,(R (R Z5745 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u49 Z2510 49),Z6504,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3417,Z7229,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3699,Z7457,(R u65 Z31 65)⟩,⟨(R u52 Z974 52),Z5196,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z6004,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u127 Z2846 127),Z6699,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u70 Z290 70),Z3881,Z7689,(R u70 Z290 70)⟩,⟨Z1168,(R (R Z5366 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2144,Z6206,Z2144,Z2144⟩,⟨(R u63 Z3019 63),Z6835,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4530 u32 32) u96 96),(R Z7842 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1369,(R Z5563 u90 90),Z1369,Z1369⟩,⟨Z2352,Z6346,Z2352,Z2352⟩,⟨(R u63 Z3233 63),Z7128,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4856 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5832,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6540,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,Z7253,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3742,Z7581,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1004,(R Z5229 u90 90),Z1004,Z1004⟩,⟨Z2028,Z6110,Z2028,Z2028⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6746 u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z4034,Z7717,(R u79 Z344 79)⟩,⟨(R u24 Z1198 24),Z5407,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2172,Z6242,Z2172,Z2172⟩,⟨(R u52 Z3086 52),(R Z6867 u118 118),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4636,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R Z1418 u12 12),(R (R Z5605 u32 32) u96 96),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u102 Z2383 102),Z6434,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3259 127),(R Z7156 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4897,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1757 102),Z5856,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2575 113),Z6570,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3546,(R Z7281 u118 118),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R Z7632 u118 118),(R u65 Z130 65)⟩,⟨Z1053,(R (R Z5265 u32 32) u96 96),Z1053,Z1053⟩,⟨(R u102 Z2060 102),Z6143,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2956 113),Z6768,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4269 u32 32) u96 96),Z7750,(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),(R (R Z5443 u32 32) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2218 108),Z6266,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3154 127),(R Z7051 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4757 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1490,(R (R Z5729 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6466,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),Z7191,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z887,Z5083,Z887,Z887⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5939,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 (R u36 Z2664 36) 52),Z6603,(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩,⟨Z3589,Z7349,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R Z7432 u118 118),(R u65 Z19 65)⟩,⟨Z952,Z5174,Z952,Z952⟩,⟨(R u102 Z1905 102),Z5988,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2776 u38 38),Z6652,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3859,Z7666,(R u65 Z238 65)⟩,⟨(R u24 Z1091 24),(R (R (R Z5329 u32 32) u90 90) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2122,Z6189,Z2122,Z2122⟩,⟨Z2997,Z6820,Z2997,Z2997⟩⟩,⟨⟨Z484,(R (R Z4470 u32 32) u96 96),(R Z7796 u118 118),Z484⟩,⟨Z1306,(R Z5525 u90 90),Z1306,Z1306⟩,⟨Z2318,Z6314,Z2318,Z2318⟩,⟨Z3213,Z7112,Z3213,Z3213⟩⟩,⟨⟨Z720,(R (R (R Z4815 u32 32) u90 90) u96 96),Z720,Z720⟩,⟨Z1534,(R (R Z5749 u32 32) u96 96),Z1534,Z1534⟩,⟨(R u49 Z2518 49),Z6518,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,Z7237,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,(R Z7472 u118 118),(R u1 Z37 1)⟩,⟨(R u52 Z980 52),Z5204,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2001,Z6016,Z2001,Z2001⟩,⟨(R u127 Z2852 127),(R Z6712 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 Z294 70),(R (R Z3930 u32 32) u96 96),(R Z7695 u118 118),(R u70 Z294 70)⟩,⟨(R Z1177 u88 88),(R (R Z5370 u32 32) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2154,Z6211,Z2154,Z2154⟩,⟨(R u63 Z3037 63),Z6841,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4538 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1382,(R Z5574 u90 90),Z1382,Z1382⟩,⟨Z2360,Z6406,Z2360,Z2360⟩,⟨(R u63 Z3247 63),Z7133,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4877,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5838,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),Z6546,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3503,Z7261,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z7588,Z88⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5234 u90 90),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u36 Z2036 36),Z6122,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2912,Z6751,Z2912,Z2912⟩⟩,⟨⟨(R u24 Z359 24),Z4142,Z7729,(R u24 Z359 24)⟩,⟨(R (R u24 Z1208 24) u32 32),Z5412,(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨(R u108 Z2176 108),Z6248,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 Z3109 108),Z6873,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4654,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u76 Z1440 76),Z5651,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u102 Z2388 102),Z6446,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3263 127),Z7162,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4902,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1771 36),Z5864,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2594,Z6575,Z2594,Z2594⟩,⟨Z3557,(R Z7292 u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3811,Z7639,(R u36 Z160 36)⟩,⟨Z1064,Z5289,Z1064,Z1064⟩,⟨(R u102 Z2072 102),Z6148,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2969,Z6781,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z440 65),Z4302,(R Z7757 u118 118),(R u65 Z440 65)⟩,⟨Z1290,(R (R Z5456 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2241,Z6272,Z2241,Z2241⟩,⟨(R u127 Z3165 127),Z7067,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,Z4767,Z671,Z671⟩,⟨Z1497,(R (R Z5733 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6472,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R Z7200 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z903,(R (R Z5091 u32 32) u96 96),Z903,Z903⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5962,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 Z2669 52),(R Z6623 u118 118),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3596,Z7355,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z7440,(R u65 Z23 65)⟩,⟨Z965,Z5184,Z965,Z965⟩,⟨(R u102 Z1952 102),Z5994,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2806,(R Z6667 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u70 Z281 70),Z3866,Z7672,(R u70 Z281 70)⟩,⟨(R u70 Z1110 70),(R Z5336 u90 90),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2131,Z6194,Z2131,Z2131⟩,⟨Z3008,Z6825,Z3008,Z3008⟩⟩,⟨⟨(R u76 Z498 76),Z4490,(R Z7817 u118 118),(R u76 Z498 76)⟩,⟨Z1311,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1311,Z1311⟩,⟨Z2342,Z6323,Z2342,Z2342⟩,⟨Z3222,Z7118,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4827 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5818,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),(R Z6528 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,Z7241,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7488 u118 118),(R u1 Z44 1)⟩,⟨Z984,(R Z5208 u90 90),Z984,Z984⟩,⟨Z2010,Z6026,Z2010,Z2010⟩,⟨(R u52 (R u24 Z2866 24) 52),Z6735,(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩⟩,⟨⟨(R u15 Z320 15),Z3998,(R Z7703 u118 118),(R u15 Z320 15)⟩,⟨(R u24 Z1183 24),Z5396,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u108 Z2163 108),(R Z6226 u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3051 127),Z6847,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4546 u32 32) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1392,(R Z5581 u90 90),Z1392,Z1392⟩,⟨(R Z2369 u38 38),Z6412,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3251 127),Z7139,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4882,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5846,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6555,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3519,Z7268,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,Z7596,(R u65 Z115 65)⟩,⟨Z1023,(R (R Z5247 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2040,Z6128,Z2040,Z2040⟩,⟨Z2935,Z6755,Z2935,Z2935⟩⟩,⟨⟨(R u70 Z383 70),Z4162,Z7737,(R u70 Z383 70)⟩,⟨Z1259,Z5417,Z1259,Z1259⟩,⟨Z2181,Z6254,Z2181,Z2181⟩,⟨Z3124,Z7040,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),Z4682,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1468,(R (R Z5658 u32 32) u96 96),Z1468,Z1468⟩,⟨(R u102 Z2392 102),Z6454,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3267 63),Z7175,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5062 u32 32) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1809,Z5869,Z1809,Z1809⟩,⟨(R u49 Z2610 49),Z6587,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3566,Z7332,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3817,Z7644,(R u76 Z178 76)⟩,⟨Z1072,Z5303,Z1072,Z1072⟩,⟨Z2084,(R Z6163 u118 118),Z2084,Z2084⟩,⟨Z2978,Z6786,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4326 u32 32) u96 96),(R Z7768 u118 118),(R u65 Z449 65)⟩,⟨Z1294,(R (R Z5460 u32 32) u96 96),Z1294,Z1294⟩,⟨(R u108 Z2274 108),(R Z6287 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3185,Z7073,Z3185,Z3185⟩⟩,⟨⟨Z694,Z4780,Z694,Z694⟩,⟨Z1506,(R (R Z5737 u32 32) u96 96),Z1506,Z1506⟩,⟨(R Z2477 u44 44),(R Z6488 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3326,Z7217,Z3326,Z3326⟩⟩,⟨⟨Z913,(R Z5114 u90 90),Z913,Z913⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5967,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u49 Z2719 49),Z6628,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,Z7379,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,Z7411,(R u1 Z6 1)⟩,⟨Z939,(R (R Z5142 u32 32) u96 96),Z939,Z939⟩,⟨(R Z1893 u38 38),Z5979,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),Z6639,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3843,Z7651,(R u1 Z213 1)⟩,⟨(R u24 Z1078 24),Z5310,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2108,Z6170,Z2108,Z2108⟩,⟨Z2987,Z6809,Z2987,Z2987⟩⟩,⟨⟨Z465,Z4422,(R Z7780 u118 118),Z465⟩,⟨Z1299,Z5500,Z1299,Z1299⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6302,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3197,Z7100,Z3197,Z3197⟩⟩,⟨⟨(R u70 Z706 70),Z4791,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1517,(R (R Z5742 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u108 Z2498 108),Z6496,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3412,Z7226,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,Z7449,(R u65 Z28 65)⟩,⟨(R u24 Z971 24),Z5191,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1961 102),Z6000,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2837 127),(R Z6694 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u70 Z287 70),Z3878,Z7684,(R u70 Z287 70)⟩,⟨(R u24 Z1135 24),(R (R Z5352 u32 32) u96 96),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2141,Z6200,Z2141,Z2141⟩,⟨(R Z3016 u90 90),Z6831,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4524 u32 32) u96 96),Z7829,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1363,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1363,Z1363⟩,⟨Z2348,(R Z6342 u118 118),Z2348,Z2348⟩,⟨(R Z3228 u118 118),Z7124,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4853 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5825,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z6536,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3491,Z7248,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R Z7576 u118 118),(R u65 Z65 65)⟩,⟨(R u52 Z990 52),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u52 Z990 52),(R u52 Z990 52)⟩,⟨Z2024,Z6104,Z2024,Z2024⟩,⟨(R u52 (R u24 Z2878 24) 52),Z6741,(R u52 (R u24 Z2878 24) 52),(R u52 (R u24 Z2878 24) 52)⟩⟩,⟨⟨(R u79 Z340 79),Z4022,Z7711,(R u79 Z340 79)⟩,⟨(R u24 Z1192 24),Z5402,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2169,Z6232,Z2169,Z2169⟩,⟨(R u127 Z3063 127),Z6859,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4626,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1403,(R (R Z5601 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u102 Z2379 102),Z6422,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3256 127),Z7151,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4891,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1737 u38 38),Z5852,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2549 49),Z6566,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3538,(R Z7276 u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,Z7617,(R u65 Z127 65)⟩,⟨Z1048,(R (R Z5262 u32 32) u96 96),Z1048,Z1048⟩,⟨(R Z2054 u38 38),Z6136,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2952 113),Z6763,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4202,(R Z7746 u118 118),Z406⟩,⟨Z1280,(R Z5430 u90 90),Z1280,Z1280⟩,⟨(R Z2212 u44 44),Z6262,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),Z7046,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4710,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1480,(R (R Z5725 u32 32) u96 96),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6462,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7186 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z875,Z5072,Z875,Z875⟩,⟨(R Z1815 u100 100),Z5907,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2636 113),Z6599,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3579,Z7342,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,Z7424,(R u1 Z12 1)⟩,⟨Z949,(R (R Z5146 u32 32) u96 96),Z949,Z949⟩,⟨(R u102 Z1899 102),Z5984,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2768,(R Z6648 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3849,Z7659,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1085,Z5323,Z1085,Z1085⟩,⟨Z2115,Z6184,Z2115,Z2115⟩,⟨Z2991,Z6817,Z2991,Z2991⟩⟩,⟨⟨(R Z480 u12 12),Z4442,Z7786,(R Z480 u12 12)⟩,⟨Z1303,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1303,Z1303⟩,⟨Z2300,Z6310,Z2300,Z2300⟩,⟨Z3203,Z7109,Z3203,Z3203⟩⟩,⟨⟨(R u70 Z715 70),Z4798,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1522 u32 32),(R (R Z5746 u32 32) u96 96),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2511 49),Z6508,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3418,Z7231,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,(R Z7459 u118 118),(R u65 Z32 65)⟩,⟨(R u24 Z975 24),(R (R Z5197 u32 32) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R u102 Z1971 102) u118 118),Z6007,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u127 Z2847 127),Z6700,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3882,Z7690,(R u102 (R u70 Z291 70) 102)⟩,⟨Z1171,(R (R Z5367 u32 32) u96 96),Z1171,Z1171⟩,⟨Z2145,Z6207,Z2145,Z2145⟩,⟨(R u63 Z3023 63),(R Z6837 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4532 u32 32) u96 96),(R Z7851 u118 118),(R u79 Z550 79)⟩,⟨Z1371,(R Z5567 u90 90),Z1371,Z1371⟩,⟨Z2354,Z6348,Z2354,Z2354⟩,⟨(R u63 Z3234 63),Z7129,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4857 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5834,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6542,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,(R Z7255 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3745,Z7584,(R u65 Z69 65)⟩,⟨Z1010,(R Z5230 u90 90),Z1010,Z1010⟩,⟨Z2029,Z6112,Z2029,Z2029⟩,⟨(R (R Z2909 u88 88) u118 118),Z6747,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z4038,Z7719,(R u79 Z346 79)⟩,⟨(R u24 Z1201 24),Z5408,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u108 Z2173 108),Z6243,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3094 u44 44),Z6868,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u76 Z608 76),Z4638,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u76 Z1428 76),(R (R Z5606 u32 32) u96 96),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2384,Z6436,Z2384,Z2384⟩,⟨(R u127 Z3260 127),Z7157,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4898,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1762 u100 100),Z5859,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2576 113),Z6571,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3547,Z7282,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,Z3794,Z7633,Z139⟩,⟨Z1057,(R (R Z5266 u32 32) u96 96),Z1057,Z1057⟩,⟨Z2064,Z6144,Z2064,Z2064⟩,⟨(R u113 Z2958 113),Z6769,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4270 u32 32) u96 96),(R Z7752 u118 118),(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),Z5449,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2219 108),Z6267,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3162 127),Z7052,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4763,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1494,(R (R Z5730 u32 32) u96 96),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6467,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),Z7192,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z888,Z5084,Z888,Z888⟩,⟨(R u36 Z1822 36),Z5958,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 Z2665 52),Z6607,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3591,(R Z7351 u118 118),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,Z7433,(R u65 Z20 65)⟩,⟨Z953,Z5176,Z953,Z953⟩,⟨(R u102 Z1906 102),Z5990,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2777 u38 38),Z6659,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,Z7667,(R u65 Z239 65)⟩,⟨Z1094,(R Z5332 u90 90),Z1094,Z1094⟩,⟨Z2125,Z6190,Z2125,Z2125⟩,⟨Z3002,Z6821,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4472 u32 32) u96 96),Z7799,(R u76 Z486 76)⟩,⟨Z1307,(R Z5529 u90 90),Z1307,Z1307⟩,⟨Z2319,Z6316,Z2319,Z2319⟩,⟨Z3215,Z7114,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z726 15),(R Z4818 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1535,(R (R Z5750 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u49 Z2524 49),Z6520,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,Z7238,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,Z7473,(R u1 Z38 1)⟩,⟨(R u24 Z981 24),Z5205,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2002,(R Z6022 u118 118),Z2002,Z2002⟩,⟨Z2855,Z6731,Z2855,Z2855⟩⟩,⟨⟨Z300,(R (R Z3931 u32 32) u96 96),Z7696,Z300⟩,⟨(R Z1179 u88 88),(R (R Z5371 u32 32) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2155,Z6212,Z2155,Z2155⟩,⟨(R u127 Z3045 127),Z6842,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4540 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1388,(R Z5577 u90 90),Z1388,Z1388⟩,⟨Z2361,Z6408,Z2361,Z2361⟩,⟨(R u127 Z3248 127),(R Z7135 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4878,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5839,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,Z6547,Z2541,Z2541⟩,⟨Z3505,(R Z7263 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,Z7590,(R u1 Z91 1)⟩,⟨(R Z1020 u116 116),(R (R Z5236 u32 32) u96 96),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨(R u36 Z2037 36),Z6123,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2920 49),Z6752,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4146 u32 32) u96 96),(R Z7732 u118 118),(R u24 Z372 24)⟩,⟨Z1235,Z5414,Z1235,Z1235⟩,⟨(R u108 Z2177 108),Z6250,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3113 108),(R Z6879 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u76 Z612 76),Z4662,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5655 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u102 Z2389 102),Z6448,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3264,(R Z7168 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5057,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1772 36),Z5865,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6576,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3560,Z7296,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3813,(R Z7641 u118 118),(R u76 Z172 76)⟩,⟨Z1065,Z5294,Z1065,Z1065⟩,⟨Z2076,Z6155,Z2076,Z2076⟩,⟨Z2971,Z6782,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z441 65),Z4303,Z7758,(R u65 Z441 65)⟩,⟨Z1291,(R (R Z5457 u32 32) u96 96),Z1291,Z1291⟩,⟨(R u108 Z2269 108),Z6278,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3166 127),Z7070,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,(R Z4770 u90 90),Z690,Z690⟩,⟨Z1499,(R (R Z5734 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2454,Z6479,Z2454,Z2454⟩,⟨Z3322,Z7201,Z3322,Z3322⟩⟩,⟨⟨Z906,Z5099,Z906,Z906⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5963,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2700,(R Z6624 u118 118),Z2700,Z2700⟩,⟨Z3598,Z7358,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R Z7442 u118 118),(R u65 Z24 65)⟩,⟨Z966,Z5186,Z966,Z966⟩,⟨(R u102 (R u70 Z1954 70) 102),Z5995,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u63 Z2814 63),(R Z6668 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3868,Z7674,(R u102 (R u70 Z282 70) 102)⟩,⟨(R u70 Z1119 70),(R Z5337 u90 90),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2133,Z6195,Z2133,Z2133⟩,⟨Z3012,(R Z6827 u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u76 Z500 76),Z4494,Z7819,(R u76 Z500 76)⟩,⟨Z1313,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1313,Z1313⟩,⟨Z2343,Z6328,Z2343,Z2343⟩,⟨(R Z3224 u118 118),Z7119,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4838 u32 32) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5819,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2528 113),Z6530,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,Z7242,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,Z7567,(R u1 Z45 1)⟩,⟨(R u52 Z985 52),(R (R Z5211 u32 32) u96 96),(R u52 Z985 52),(R u52 Z985 52)⟩,⟨Z2013,Z6027,Z2013,Z2013⟩,⟨(R u52 Z2871 52),Z6736,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u79 Z328 79),Z4002,Z7704,(R u79 Z328 79)⟩,⟨(R u24 Z1185 24),Z5398,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 Z2164 108),(R Z6227 u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3056 127),Z6849,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4548 u32 32) u96 96),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1393,(R Z5583 u90 90),Z1393,Z1393⟩,⟨(R Z2370 u38 38),Z6414,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3252 127),Z7141,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4884,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5847,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6556,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3521,(R Z7270 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,Z7598,(R u65 Z116 65)⟩,⟨Z1025,Z5255,Z1025,Z1025⟩,⟨(R u36 Z2047 36),Z6130,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2940 113),Z6756,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u70 Z390 70),Z4166,(R Z7739 u118 118),(R u70 Z390 70)⟩,⟨Z1260,(R Z5418 u90 90),Z1260,Z1260⟩,⟨Z2182,Z6255,Z2182,Z2182⟩,⟨(R u63 Z3125 63),Z7041,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4690,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,(R (R Z5659 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2393,Z6455,Z2393,Z2393⟩,⟨(R u63 Z3269 63),Z7176,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5066,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1810,Z5870,Z1810,Z1810⟩,⟨(R u113 Z2632 113),Z6588,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3569,Z7333,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3823,Z7645,(R u76 Z181 76)⟩,⟨Z1074,Z5304,Z1074,Z1074⟩,⟨Z2095,(R Z6164 u118 118),Z2095,Z2095⟩,⟨Z2981,(R Z6791 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4328 u32 32) u96 96),Z7772,(R u65 Z450 65)⟩,⟨Z1295,(R (R Z5461 u32 32) u96 96),Z1295,Z1295⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6288 u118 118),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3191,Z7095,Z3191,Z3191⟩⟩,⟨⟨(R Z695 u6 6),Z4781,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1507,(R (R Z5738 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2478,Z6490,Z2478,Z2478⟩,⟨Z3327,Z7218,Z3327,Z3327⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5116 u32 32) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1871,Z5968,Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6630,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,(R Z7381 u118 118),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38020 ok38020)
