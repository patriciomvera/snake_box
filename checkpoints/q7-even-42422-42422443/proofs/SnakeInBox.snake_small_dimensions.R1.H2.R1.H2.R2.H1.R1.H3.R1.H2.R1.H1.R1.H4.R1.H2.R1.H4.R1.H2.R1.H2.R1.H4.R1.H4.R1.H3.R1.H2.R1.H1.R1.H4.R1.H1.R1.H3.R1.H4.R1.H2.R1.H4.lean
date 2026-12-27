import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s30867 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878304193461829676) (lf 57349) (lf 57349)) (node (lf 100066833784966) (lf 810742498980167724) (lf 100066833784966) (lf 100066833784966)) (node (lf 53331750412305) (lf 936846585403932722) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980599027) (lf 7231889370199221420052) (lf 16980599027) (lf 16980599027))) (node (node (lf 11342585993) (lf 8855139796094808195088) (lf 11342585993) (lf 11342585993)) (node (lf 925737) (lf 9297996781644673400884) (lf 925737) (lf 925737)) (node (lf 1810525) (lf 1099000917913403462) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 101166210678822) (lf 3293449) (lf 3293449))) (node (node (lf 936828446616682632) (lf 774704900767711256) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416614568) (lf 1004423672310235144) (lf 12416614568) (lf 12416614568)) (node (lf 7047274567) (lf 7674476113383164837896) (lf 7047274567) (lf 7047274567)) (node (lf 3457357) (lf 9002902918560800620594) (lf 3457357) (lf 3457357))) (node (node (lf 1286173) (lf 837755300651417628) (lf 1286173) (lf 1286173)) (node (lf 114362498449544) (lf 945837291984273428) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040911055) (lf 9003074032256896827400) (lf 16040911055) (lf 16040911055)) (node (lf 3506553) (lf 1062957271447568452) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1204359) (lf 13087211566) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 8855364991469339918380) (lf 1400875) (lf 1400875)) (node (lf 12470512453668972421186) (lf 122609103994954) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139105067245805) (lf 8707664924895688933396) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13624500363) (lf 6862963493724590800912) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 9298239979323086733370) (lf 133602945163411) (lf 133602945163411)) (node (lf 138553297944732) (lf 945870283775557712) (lf 138553297944732) (lf 138553297944732)) (node (lf 3359007) (lf 8707800042780114944038) (lf 3359007) (lf 3359007))) (node (node (lf 12013756563) (lf 98959536537624) (lf 12013756563) (lf 12013756563)) (node (lf 1024059) (lf 801717705861644300) (lf 1024059) (lf 1024059)) (node (lf 13282196222757368004648) (lf 7305658325498614562824) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359063) (lf 891820490707484740) (lf 3359063) (lf 3359063))) (node (node (lf 990879889489084564) (lf 774711502937882664) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1053955576127045770) (lf 1004400584578973734) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679251) (lf 828755799320117260) (lf 7852679251) (lf 7852679251)) (node (lf 119859854393379) (lf 990902975675990090) (lf 119859854393379) (lf 119859854393379)))) (node (node (node (lf 1155205) (lf 113262784593998) (lf 1155205) (lf 1155205)) (node (lf 368683) (lf 837768490630152238) (lf 368683) (lf 368683)) (node (lf 16443400341) (lf 909834889686761540) (lf 16443400341) (lf 16443400341)) (node (lf 974943) (lf 9002893894868871446548) (lf 974943) (lf 974943))) (node (node (lf 774698310208405636) (lf 6715425569931664982032) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170901) (lf 105012756471820) (lf 12148170901) (lf 12148170901)) (node (lf 942183) (lf 115461539561554) (lf 942183) (lf 942183)) (node (lf 3326251) (lf 1062950678538584106) (lf 3326251) (lf 3326251))) (node (node (lf 10537312389) (lf 6641584557038233780252) (lf 10537312389) (lf 10537312389)) (node (lf 1597507) (lf 945832893937762316) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 7748434226463977652232) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 1098989372101787722) (lf 3514795) (lf 3514795))) (node (node (lf 1564827) (lf 837761895439482920) (lf 1564827) (lf 1564827)) (node (lf 7315628113) (lf 122606687420454) (lf 7315628113) (lf 7315628113)) (node (lf 68727597867123) (lf 1098979473544347660) (lf 68727597867123) (lf 68727597867123)) (node (lf 107213926793240) (lf 9003074072938827055186) (lf 107213926793240) (lf 107213926793240)))) (node (node (node (lf 13355835527) (lf 131954482544752) (lf 13355835527) (lf 13355835527)) (node (lf 3154436111) (lf 131948912230446) (lf 3154436111) (lf 3154436111)) (node (lf 51133398278219) (lf 1098986069003329604) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050865) (lf 1062930883168501780) (lf 17249050865) (lf 17249050865))) (node (node (lf 1187857) (lf 9298086833846011674640) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 105015709597704) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876069) (lf 129755190755432) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 990885383489945642) (lf 3547567) (lf 3547567))) (node (node (lf 3959660571) (lf 774704905868115996) (lf 3959660571) (lf 3959660571)) (node (lf 12027736546106338197510) (lf 860280997248581652) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1080994218402152620) (lf 882780300735184904) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3244397) (lf 9002902928456405270596) (lf 3244397) (lf 3244397))) (node (node (lf 15369412777) (lf 819749693805674540) (lf 15369412777) (lf 15369412777)) (node (lf 100949364644900102929465358) (lf 990896932791222314) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147479) (lf 8117504218126684389388) (lf 8121147479) (lf 8121147479)) (lf 878304192388087836)))) (node (node (node (node (lf 548869) (lf 107213927219244) (lf 548869) (lf 548869)) (node (lf 126456052375686) (lf 819749695953223724) (lf 126456052375686) (lf 126456052375686)) (node (lf 7583965201) (lf 1004423675128807474) (lf 7583965201) (lf 7583965201)) (node (lf 16846315739) (lf 7748398204264028389396) (lf 16846315739) (lf 16846315739))) (node (node (lf 5033271307) (lf 756683905322778640) (lf 5033271307) (lf 5033271307)) (node (lf 63225878437907) (lf 981883681256456244) (lf 63225878437907) (lf 63225878437907)) (node (lf 8389369947) (lf 945866978798223434) (lf 8389369947) (lf 8389369947)) (node (lf 3244301) (lf 7453367402570055188518) (lf 3244301) (lf 3244301))) (node (node (lf 1204243) (lf 92362064068632) (lf 1204243) (lf 1204243)) (node (lf 3959775259) (lf 1062954524547579912) (lf 3959775259) (lf 3959775259)) (node (lf 16040911015) (lf 8707493781512778776584) (lf 16040911015) (lf 16040911015)) (node (lf 3490127) (lf 8117504239017405317170) (lf 3490127) (lf 3490127))) (node (node (lf 6241361941) (lf 981870487116922908) (lf 6241361941) (lf 6241361941)) (node (lf 5302214667) (lf 105013293416468) (lf 5302214667) (lf 5302214667)) (node (lf 7584194665) (lf 7231790286609372577804) (lf 7584194665) (lf 7584194665)) (node (lf 3416479) (lf 8117477228414757322822) (lf 3416479) (lf 3416479)))) (node (node (node (lf 873778601320824964) (lf 981891933230809140) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 90068884478223274941366282) (lf 1080958476085805100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16309248211) (lf 122609640865874) (lf 16309248211) (lf 16309248211)) (node (lf 141304224719069) (lf 909828289731313684) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3020038157) (lf 774698307187736592) (lf 3020038157) (lf 3020038157)) (node (lf 1089971177462849682) (lf 1080977167783559246) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 778327) (lf 990906273606893648) (lf 778327) (lf 778327)) (node (lf 3490079) (lf 1062940778773151782) (lf 3490079) (lf 3490079))) (node (node (lf 1220629) (lf 138546786975768) (lf 1220629) (lf 1220629)) (node (lf 8389091373) (lf 122607895674892) (lf 8389091373) (lf 8389091373)) (node (lf 7181262891) (lf 6567806576947399835656) (lf 7181262891) (lf 7181262891)) (node (lf 3490135) (lf 990899682509815876) (lf 3490135) (lf 3490135))) (node (node (lf 221207) (lf 837761893560336424) (lf 221207) (lf 221207)) (node (lf 6241787979) (lf 882796792805621798) (lf 6241787979) (lf 6241787979)) (node (lf 7718199347) (lf 9002776796880513089548) (lf 7718199347) (lf 7718199347)) (node (lf 107212047761424) (lf 9003074068540780544074) (lf 107212047761424) (lf 107212047761424)))) (node (node (node (lf 1105927) (lf 1135020368882270286) (lf 1105927) (lf 1105927)) (node (lf 7315234859) (lf 98962489376814) (lf 7315234859) (lf 7315234859)) (node (lf 2007237) (lf 1004417079266902084) (lf 2007237) (lf 2007237)) (node (lf 2105583) (lf 8117477200926966628372) (lf 2105583) (lf 2105583))) (node (node (lf 1171471) (lf 8043591143241168617488) (lf 1171471) (lf 1171471)) (node (lf 16443187381) (lf 630578720997998600) (lf 16443187381) (lf 16443187381)) (node (lf 106994141370981130044981282) (lf 1062972121699680338) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162419) (lf 8117450191423830261802) (lf 3162419) (lf 3162419))) (node (node (lf 1677910035) (lf 756690505747988508) (lf 1677910035) (lf 1677910035)) (node (lf 680003) (lf 1004423672578670604) (lf 680003) (lf 680003)) (node (lf 7584194605) (lf 9002812823478508863496) (lf 7584194605) (lf 7584194605)) (node (lf 3260771) (lf 1062963873617641552) (lf 3260771) (lf 3260771))) (node (node (lf 1564815) (lf 927833887987056680) (lf 1564815) (lf 1564815)) (node (lf 6241689613) (lf 1099000915765919782) (lf 6241689613) (lf 6241689613)) (node (lf 13724918087124272316468) (lf 7748515293456293724172) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 13086933016) (lf 1099008059235991656) (lf 13086933016) (lf 13086933016)))) (node (node (node (lf 7305658333200028598407) (lf 774698303697911824) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 385069) (lf 131948912312366) (lf 385069) (lf 385069)) (node (lf 104575551798932480008470554) (lf 936857580520210502) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3195139) (lf 7674611237864660615206) (lf 3195139) (lf 3195139))) (node (node (lf 5435957261) (lf 1134986279256768528) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 1004410478170505224) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852630117) (lf 134148204068959) (lf 7852630117) (lf 7852630117)) (node (lf 3260741) (lf 882806693980307506) (lf 3260741) (lf 3260741))) (node (node (lf 3959644171) (lf 85768349794332) (lf 3959644171) (lf 3959644171)) (node (lf 15503777927) (lf 105015709696020) (lf 15503777927) (lf 15503777927)) (node (lf 1957999) (lf 8117477194329896861704) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 8707773037675025088580) (lf 3457393) (lf 3457393))) (node (node (lf 98967590600836) (lf 981879282806931500) (lf 98967590600836) (lf 98967590600836)) (node (lf 114912858300559) (lf 1062972119015325738) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577781943) (lf 945832894541742092) (lf 16577781943) (lf 16577781943)) (lf 107212853477404)))) (node (node (node (node (lf 548875) (lf 1135014320024813612) (lf 548875) (lf 548875)) (node (lf 57727112241161) (lf 9297978762848117375020) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448465) (lf 1099000916571226162) (lf 14027448465) (lf 14027448465)) (node (lf 16846119099) (lf 9002776801278559600660) (lf 16846119099) (lf 16846119099))) (node (node (lf 9597722763) (lf 756683908007133200) (lf 9597722763) (lf 9597722763)) (node (lf 102816619602099) (lf 1135006070466150452) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510321693) (lf 1004423676739420234) (lf 6510321693) (lf 6510321693)) (node (lf 3195157) (lf 9002893904764476096550) (lf 3195157) (lf 3195157))) (node (node (lf 5570207763) (lf 94561087356952) (lf 5570207763) (lf 5570207763)) (node (lf 855786745484361882) (lf 1098953083654496264) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1108016365720617126) (lf 7231790284410349322248) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244369) (lf 945853785262669874) (lf 3244369) (lf 3244369))) (node (node (lf 121506572230805) (lf 1134992876326617116) (lf 121506572230805) (lf 121506572230805)) (node (lf 58829174300683) (lf 1062930883168428052) (lf 58829174300683) (lf 58829174300683)) (node (lf 132507192107217) (lf 9002677717688710758412) (lf 132507192107217) (lf 132507192107217)) (node (lf 3441023) (lf 9002947965552190685254) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630585349) (lf 981891933365026870) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498123) (lf 9298140892434703007788) (lf 129204227498123) (lf 129204227498123)) (node (lf 1728709) (lf 12348883039) (lf 1728709) (lf 1728709)) (node (lf 1153060609606975724) (lf 1062950677062189076) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 95117487743115) (lf 810727101253926928) (lf 95117487743115) (lf 95117487743115)) (node (lf 3557187605) (lf 131948912312406) (lf 3557187605) (lf 3557187605)) (node (lf 1585320401457348688) (lf 122609505992784) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227943) (lf 8707664936990316838954) (lf 3227943) (lf 3227943))) (node (node (lf 29139004497941) (lf 6443155480) (lf 29139004497941) (lf 29139004497941)) (node (lf 1024053) (lf 891789698409218060) (lf 1024053) (lf 1024053)) (node (lf 15906726091) (lf 7674611221371986198536) (lf 15906726091) (lf 15906726091)) (node (lf 3178845) (lf 936857586492899398) (lf 3178845) (lf 3178845))) (node (node (lf 1288081172219478030) (lf 1080956277062221864) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 7315480645) (lf 1004413778718703654) (lf 7315480645) (lf 7315480645)) (node (lf 16443662515) (lf 8707664920497642422284) (lf 16443662515) (lf 16443662515)) (node (lf 981891930814890000) (lf 990906274210873424) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 4764803079) (lf 13087211606) (lf 4764803079) (lf 4764803079)) (node (lf 7315234829) (lf 1080963973643681838) (lf 7315234829) (lf 7315234829)) (node (lf 14832672917) (lf 1004423676336767044) (lf 14832672917) (lf 14832672917)) (node (lf 2056431) (lf 7748569341049868779540) (lf 2056431) (lf 2056431))) (node (node (lf 5301723143) (lf 9297969740255699828752) (lf 5301723143) (lf 5301723143)) (node (lf 1396146124410372118) (lf 1004384089891045384) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1876163) (lf 120959097700444) (lf 1876163) (lf 1876163)) (node (lf 3424565) (lf 8117459198623085019178) (lf 3424565) (lf 3424565))) (node (node (lf 12282159251) (lf 6641602571436743295004) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 1062926485121916940) (lf 1728707) (lf 1728707)) (node (lf 132507057873069) (lf 936849886690279432) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211625) (lf 1062970470687408220) (lf 3211625) (lf 3211625))) (node (node (lf 10805805200) (lf 981877084186689576) (lf 10805805200) (lf 10805805200)) (node (lf 12249124497688330010636) (lf 882798991828877354) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 16443662517) (lf 9002893890470824935436) (lf 16443662517) (lf 16443662517)) (lf 13087211544))) (node (node (node (lf 79790579942186610048679940) (lf 1134986279256260624) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 385041) (lf 1135039055815114798) (lf 385041) (lf 385041)) (node (lf 138003542139083) (lf 990900776048754758) (lf 138003542139083) (lf 138003542139083)) (node (lf 3285391) (lf 7231925408891845099558) (lf 3285391) (lf 3285391))) (node (node (lf 114908697059469) (lf 9298140877041540218896) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651826838) (lf 1004413776705437704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906676933) (lf 1099008066416705644) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 7453367409167124955186) (lf 3211591) (lf 3211591))) (node (node (lf 12550643867) (lf 810733700605444124) (lf 12550643867) (lf 12550643867)) (node (lf 1630405) (lf 1004410478975811604) (lf 1630405) (lf 1630405)) (node (lf 7584210991) (lf 936823496263729160) (lf 7584210991) (lf 7584210991)) (node (lf 3228021) (lf 936856481612562500) (lf 3228021) (lf 3228021))) (node (node (lf 125356406571140) (lf 1135001672419229740) (lf 125356406571140) (lf 125356406571140)) (node (lf 8191291231262545068174) (lf 122607895986226) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 206716307161192) (lf 1062926485121990668) (lf 206716307161192) (lf 206716307161192)) (lf 107213658783784)))) (node (node (node (node (lf 1138821) (lf 119852807602211) (lf 1138821) (lf 1138821)) (node (lf 11342766217) (lf 8855274919476792344620) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 108864470450246) (lf 1728595) (lf 1728595)) (node (lf 8389566573) (lf 7674647256766074994708) (lf 8389566573) (lf 8389566573))) (node (node (lf 11476787339) (lf 9297915697060171284496) (lf 11476787339) (lf 11476787339)) (node (lf 133603213615283) (lf 927843784262795322) (lf 133603213615283) (lf 133603213615283)) (node (lf 16980353243) (lf 1062960569982378058) (lf 16980353243) (lf 16980353243)) (node (lf 3375385) (lf 8117477210822571278374) (lf 3375385) (lf 3375385))) (node (node (lf 12013707411) (lf 981879282806915096) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 860278797688422412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642341) (lf 9002677715489687502856) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227987) (lf 9003001997752602951730) (lf 3227987) (lf 3227987))) (node (node (lf 121506840682637) (lf 6862963506918730334248) (lf 121506840682637) (lf 121506840682637)) (node (lf 129206509461643) (lf 1099000914557960212) (lf 129206509461643) (lf 129206509461643)) (node (lf 132507124990160) (lf 7305658327697637818380) (lf 132507124990160) (lf 132507124990160)) (node (lf 107212852977692) (lf 936859780147445834) (lf 107212852977692) (lf 107212852977692)))) (node (node (node (lf 9463472261) (lf 981891933633462330) (lf 9463472261) (lf 9463472261)) (node (lf 128654404575370) (lf 1080958476622889004) (lf 128654404575370) (lf 128654404575370)) (node (lf 16443482323) (lf 134155385372788) (lf 16443482323) (lf 16443482323)) (node (lf 1153060609204256988) (lf 7674728321559367811092) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 95118293082253) (lf 79171280027664) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387172460461703188) (lf 9298239996915272777818) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 843877) (lf 1098992666073096272) (lf 843877) (lf 843877)) (node (lf 3162411) (lf 909828291207708714) (lf 3162411) (lf 3162411))) (node (node (lf 99516339626131) (lf 8053850136) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389042205) (lf 1004413776973873164) (lf 8389042205) (lf 8389042205)) (node (lf 16846250187) (lf 9002776794681489833992) (lf 16846250187) (lf 16846250187)) (node (lf 3408225) (lf 936859785516154954) (lf 3408225) (lf 3408225))) (node (node (lf 1564833) (lf 810740298346299432) (lf 1564833) (lf 1564833)) (node (lf 7315480589) (lf 1004418176765280294) (lf 7315480589) (lf 7315480589)) (node (lf 16846315699) (lf 936849886958714892) (lf 16846315699) (lf 16846315699)) (node (lf 1080971122617221136) (lf 1098992666073170000) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 10134560903) (lf 1135026965952036954) (lf 10134560903) (lf 10134560903)) (node (lf 15906218125) (lf 113256140750894) (lf 15906218125) (lf 15906218125)) (node (lf 47834326425623) (lf 1062957277017636932) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023647) (lf 9002947938064399990804) (lf 2023647) (lf 2023647))) (node (node (lf 13892722831) (lf 9297996761853464100880) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 860280996443275272) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990891) (lf 1062972122370768988) (lf 1990891) (lf 1990891)) (node (lf 3522871) (lf 936842187961401386) (lf 3522871) (lf 3522871))) (node (node (lf 153933305790484) (lf 774704903586414620) (lf 153933305790484) (lf 153933305790484)) (node (lf 56630687948871) (lf 1099000914021089292) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104396091565) (lf 1098979473275912200) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342697) (lf 1099008063799459948) (lf 3342697) (lf 3342697))) (node (node (lf 12148121769) (lf 1134999473396383784) (lf 12148121769) (lf 12148121769)) (node (lf 61028331806791) (lf 1004413778987139114) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135041812513980596) (lf 8117477196528920117260) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 878296495806578716))) (node (node (node (lf 9731907719) (lf 6641530507245635469328) (lf 9731907719) (lf 9731907719)) (node (lf 368657) (lf 9297978767246163886132) (lf 368657) (lf 368657)) (node (lf 8191345281055680184474) (lf 1062958370959122502) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178761) (lf 882806693175001126) (lf 3178761) (lf 3178761))) (node (node (lf 114909770817677) (lf 1080943083460100112) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717040857256) (lf 945830694914506760) (lf 101717040857256) (lf 101717040857256)) (node (lf 1876165) (lf 828739306377019400) (lf 1876165) (lf 1876165)) (node (lf 3342663) (lf 882803390479368242) (lf 3342663) (lf 3342663))) (node (node (lf 12550627467) (lf 810733702887145500) (lf 12550627467) (lf 12550627467)) (node (lf 1712325) (lf 1004413777510744084) (lf 1712325) (lf 1712325)) (node (lf 16175194347) (lf 990866691792273416) (lf 16175194347) (lf 16175194347)) (node (lf 3252619) (lf 8707809066472044118084) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120682653817520134) (lf 810742496698466348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 1004411580500721714) (lf 1712209) (lf 1712209)) (node (lf 8389615675) (lf 6567788569145960087572) (lf 8389615675) (lf 8389615675)) (lf 810742494416699427))))) (node (node (node (node (node (lf 90117) (lf 927848737165393964) (lf 90117) (lf 90117)) (node (lf 126456052383911) (lf 9297969755648862617644) (lf 126456052383911) (lf 126456052383911)) (node (lf 62127843434513) (lf 1004417078058942514) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980599019) (lf 7305676346494193844244) (lf 16980599019) (lf 16980599019))) (node (node (lf 756683911430455428) (lf 702640714760290320) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 925713) (lf 927840485056823348) (lf 925713) (lf 925713)) (node (lf 6510321755) (lf 936859785985917002) (lf 6510321755) (lf 6510321755)) (node (lf 3326217) (lf 1062950678270148646) (lf 3326217) (lf 3326217))) (node (node (lf 936836693155233932) (lf 981870486713761816) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1531963) (lf 105012488110088) (lf 1531963) (lf 1531963)) (node (lf 7047274535) (lf 7748263089678137262088) (lf 7047274535) (lf 7047274535)) (node (lf 3359055) (lf 8707773027779420438578) (lf 3359055) (lf 3359055))) (node (node (lf 1946378261) (lf 9297996768450533867548) (lf 1946378261) (lf 1946378261)) (node (lf 1663051) (lf 1004418175557320724) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796814) (lf 6272559594774731063308) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3187075) (lf 1098986069003403332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 138551552344110) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 927836089292013612) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470404365078690807826) (lf 114362028589136) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139105067245789) (lf 9002812830075578630164) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7453250302387237781643) (lf 7600833256674315042832) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 113256140816462) (lf 133603213598867) (lf 133603213598867)) (node (lf 1826911) (lf 945870277333106768) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 9002947947960004640806) (lf 3408159) (lf 3408159))) (node (node (lf 14161240211) (lf 6442827800) (lf 14161240211) (lf 14161240211)) (node (lf 3959857181) (lf 1004400582834143244) (lf 3959857181) (lf 3959857181)) (node (lf 1925227) (lf 8117315064743311228936) (lf 1925227) (lf 1925227)) (node (lf 3408215) (lf 909834889216999492) (lf 3408215) (lf 3408215))) (node (node (lf 990879889489084556) (lf 9297933724652820332584) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1053962173196812426) (lf 105015709843494) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679219) (lf 7231889365801174908940) (lf 7852679219) (lf 7852679219)) (node (lf 107212047581200) (lf 8707854105766852788298) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 13221601413) (lf 981897981551394894) (lf 13221601413) (lf 13221601413)) (node (lf 3020251149) (lf 927840484519739438) (lf 3020251149) (lf 3020251149)) (node (lf 1810629) (lf 909834883244310596) (lf 1810629) (lf 1810629)) (node (lf 1720442135784570974) (lf 8707754996888236507156) (lf 1720442135784570974) (lf 1720442135784570974))) (node (node (lf 774704907479523466) (lf 6862999522521609830416) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16443154611) (lf 111063492976714) (lf 16443154611) (lf 16443154611)) (node (lf 843843) (lf 115455701016658) (lf 843843) (lf 843843)) (node (lf 3359023) (lf 7453367404769078444074) (lf 3359023) (lf 3359023))) (node (node (lf 12147990677) (lf 6862945485923151052828) (lf 12147990677) (lf 12147990677)) (node (lf 565315) (lf 1004418175020449804) (lf 565315) (lf 565315)) (node (lf 7584194667) (lf 8117369107938839773192) (lf 7584194667) (lf 7584194667)) (node (lf 3539297) (lf 945870283305795664) (lf 3539297) (lf 3539297))) (node (node (lf 1826971) (lf 837761896110571560) (lf 1826971) (lf 1826971)) (node (lf 6241787917) (lf 1062954526560845862) (lf 6241787917) (lf 6241787917)) (node (lf 68727597867109) (lf 7305793435686459179020) (lf 68727597867109) (lf 68727597867109)) (node (lf 13086605336) (lf 1062970465587101788) (lf 13086605336) (lf 13086605336)))) (node (node (node (lf 11208417415) (lf 138551552344184) (lf 11208417415) (lf 11208417415)) (node (lf 7449468943) (lf 138546787303470) (lf 7449468943) (lf 7449468943)) (node (lf 67626206978131) (lf 1099000917779185732) (lf 67626206978131) (lf 67626206978131)) (node (lf 17249042672) (lf 1098959680724336660) (lf 17249042672) (lf 17249042672))) (node (node (lf 1140973577) (lf 79171280355344) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669463) (lf 122607895642120) (lf 135802102669463) (lf 135802102669463)) (node (lf 7315726437) (lf 129749620686943) (lf 7315726437) (lf 7315726437)) (node (lf 3178821) (lf 9003001993354556440618) (lf 3178821) (lf 3178821))) (node (node (lf 6107144219) (lf 9297933718055750565916) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504384708614) (lf 765693306889125908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135039063399415980) (lf 8707745983091911983112) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3260781) (lf 7674755369545411149892) (lf 3260781) (lf 3260781))) (node (node (lf 15369314437) (lf 837764092583591980) (lf 15369314437) (lf 15369314437)) (node (lf 100949364644900102929432590) (lf 1004423674591936554) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 936825695286984716) (lf 8121147447) (lf 8121147447)) (lf 927848736091652124)))) (node (node (node (node (lf 90119) (lf 1080971124496269356) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 8043600165833586163756) (lf 1384489) (lf 1384489)) (node (lf 62128917192721) (lf 105015306682418) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315707) (lf 8117333085738890510356) (lf 16846315707) (lf 16846315707))) (node (node (lf 2885804043) (lf 6641584550441164013584) (lf 2885804043) (lf 2885804043)) (node (lf 92487031319406406334308386) (lf 8855419039062914973748) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6241869853) (lf 1004418179181199434) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 7674728331454972461094) (lf 3293453) (lf 3293453))) (node (node (lf 1543675923) (lf 837761893560287256) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 1062924286098661384) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781959) (lf 9002641686692668473352) (lf 16577781959) (lf 16577781959)) (node (lf 3539279) (lf 936846586007912498) (lf 3539279) (lf 3539279))) (node (node (lf 6241361933) (lf 8855419025868775440412) (lf 6241361933) (lf 6241361933)) (node (lf 7181393995) (lf 81370840555540) (lf 7181393995) (lf 7181393995)) (node (lf 7584194641) (lf 7453151215494289850380) (lf 7584194641) (lf 7584194641)) (node (lf 3359103) (lf 9002920943954426413126) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1089541) (lf 107214464090164) (lf 1089541) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 1135001672419557420) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14698569875) (lf 120959098355804) (lf 14698569875) (lf 14698569875)) (node (lf 141304224653533) (lf 936849887495585812) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3020136461) (lf 8855211853688846254096) (lf 3020136461) (lf 3020136461)) (node (lf 1089973376486105234) (lf 113257751511118) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 778319) (lf 1004423677142073424) (lf 778319) (lf 778319)) (node (lf 3522847) (lf 9003074048749571244070) (lf 3522847) (lf 3522847))) (node (node (lf 15944596496403) (lf 837768490630152216) (lf 15944596496403) (lf 15944596496403)) (node (lf 8389091357) (lf 882810539720867852) (lf 8389091357) (lf 8389091357)) (node (lf 109412288176133265261412394) (lf 828755799051681800) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539287) (lf 107764488405060) (lf 3539287) (lf 3539287))) (node (node (lf 221199) (lf 927833887449923624) (lf 221199) (lf 221199)) (node (lf 7315529803) (lf 1004410480183771174) (lf 7315529803) (lf 7315529803)) (node (lf 16577896691) (lf 828760197366693900) (lf 16577896691) (lf 16577896691)) (node (lf 878300893047848976) (lf 945870277937086544) (lf 878300893047848976) (lf 878300893047848976)))) (node (node (node (lf 1006706695) (lf 119859854393430) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964941) (lf 1080962874132037678) (lf 59926403964941) (lf 59926403964941)) (node (lf 1613973) (lf 945863680263340100) (lf 1613973) (lf 1613973)) (node (lf 2105567) (lf 909808495569223700) (lf 2105567) (lf 2105567))) (node (node (lf 3154255887) (lf 810727104206766096) (lf 3154255887) (lf 3154255887)) (node (lf 16443154581) (lf 1004379691844468744) (lf 16443154581) (lf 16443154581)) (node (lf 1892581) (lf 1098993770618060882) (lf 1892581) (lf 1892581)) (node (lf 3227955) (lf 882798992432857130) (lf 3227955) (lf 3227955))) (node (node (lf 3691192343) (lf 8855193845887406506012) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 105012756545548) (lf 1614019) (lf 1614019)) (node (lf 8389500973) (lf 882806691161735176) (lf 8389500973) (lf 8389500973)) (node (lf 3309923) (lf 1098992670636671056) (lf 3309923) (lf 3309923))) (node (node (lf 1826959) (lf 927833888658145320) (lf 1826959) (lf 1826959)) (node (lf 7315431437) (lf 860285396771553322) (lf 7315431437) (lf 7315431437)) (node (lf 13724936101522781798452) (lf 8117450174931155845132) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 119859854393368))) (node (node (node (lf 1122313) (lf 79167924404240) (lf 1122313) (lf 1122313)) (node (lf 3154485265) (lf 8053850158) (lf 3154485265) (lf 3154485265)) (node (lf 104576584825608357357961242) (lf 1004417079401119814) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3219847) (lf 765703203097755686) (lf 3219847) (lf 3219847))) (node (node (lf 5435957257) (lf 981863890047156240) (lf 5435957257) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 891787499385962504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315693637) (lf 134155384815720) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 1062950679075455026) (lf 3293509) (lf 3293509))) (node (node (lf 6107389979) (lf 1080949679992455196) (lf 6107389979) (lf 6107389979)) (node (lf 127007486173319) (lf 122607895740436) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211051) (lf 8707773004689676255240) (lf 7584211051) (lf 7584211051)) (node (lf 3482023) (lf 9002920942854914785348) (lf 3482023) (lf 3482023))) (node (node (lf 125356406571176) (lf 94564442816556) (lf 125356406571176) (lf 125356406571176)) (node (lf 131405532717255) (lf 1098983323848310826) (lf 131405532717255) (lf 131405532717255)) (node (lf 135805928259766) (lf 990868890815528972) (lf 135805928259766) (lf 135805928259766)) (lf 1080971123422527516)))) (node (node (node (node (lf 286739) (lf 107214463729710) (lf 286739) (lf 286739)) (node (lf 7046766601) (lf 7600896322462261133356) (lf 7046766601) (lf 7046766601)) (node (lf 132505178595473) (lf 107764958822468) (lf 132505178595473) (lf 132505178595473)) (node (lf 2072701) (lf 828760197903564820) (lf 2072701) (lf 2072701))) (node (node (lf 10403029131) (lf 756683908678221840) (lf 10403029131) (lf 10403029131)) (node (lf 100617462112403) (lf 1080962874669400116) (lf 100617462112403) (lf 100617462112403)) (node (lf 68725987057693) (lf 111063493050442) (lf 68725987057693) (lf 68725987057693)) (node (lf 3277077) (lf 8707755006783841157158) (lf 3277077) (lf 3277077))) (node (node (lf 5570453523) (lf 810742494416699416) (lf 5570453523) (lf 5570453523)) (node (lf 1126004372998078634) (lf 1099000913752653832) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66528037642343) (lf 7674512142180183867400) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342673) (lf 8707809056576439468082) (lf 3342673) (lf 3342673))) (node (node (lf 121506572230797) (lf 9298239962830412316700) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829979607051) (lf 1062972117538930708) (lf 58829979607051) (lf 58829979607051)) (node (lf 141303419347153) (lf 6272640659568023879692) (lf 141303419347153) (lf 141303419347153)) (node (lf 3506559) (lf 8707854103567829532742) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1409392645) (lf 107214598504502) (lf 1409392645) (lf 1409392645)) (node (lf 129205167022219) (lf 1080958476085887020) (lf 129205167022219) (lf 129205167022219)) (node (lf 2007251) (lf 129755191378028) (lf 2007251) (lf 2007251)) (node (lf 1153060609606975708) (lf 1098979474081218580) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 95118293049483) (lf 819734300642885648) (lf 95118293049483) (lf 95118293049483)) (node (lf 7852171315) (lf 8053850198) (lf 7852171315) (lf 7852171315)) (node (lf 193520556818524) (lf 1062963868517261392) (lf 193520556818524) (lf 193520556818524)) (node (lf 3309863) (lf 9002812842170206535722) (lf 3309863) (lf 3309863))) (node (node (lf 10182728842672787832836) (lf 119853210615832) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 368669) (lf 1004411577950584844) (lf 368669) (lf 368669)) (node (lf 15906726059) (lf 8117333079141820743688) (lf 15906726059) (lf 15906726059)) (node (lf 3244381) (lf 990900782021443654) (lf 3244381) (lf 3244381))) (node (node (lf 1319067) (lf 92367030173736) (lf 1319067) (lf 1319067)) (node (lf 5033730061) (lf 936839988334166054) (lf 5033730061) (lf 5033730061)) (node (lf 16577880275) (lf 9002812825677532119052) (lf 16577880275) (lf 16577880275)) (node (lf 107212048171024) (lf 8707854109065387671632) (lf 107212048171024) (lf 107212048171024)))) (node (node (node (lf 4764852231) (lf 138551552344150) (lf 4764852231) (lf 4764852231)) (node (lf 11611234445) (lf 1135007169977434158) (lf 11611234445) (lf 11611234445)) (node (lf 16443482261) (lf 107764958167108) (lf 16443482261) (lf 16443482261)) (node (lf 2056415) (lf 8117504222524730900500) (lf 2056415) (lf 2056415))) (node (node (lf 5301985295) (lf 8855256889685120040976) (lf 5301985295) (lf 5301985295)) (node (lf 1396180759362289702) (lf 860278797419986952) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1925351) (lf 120953259155548) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 909820590197129258) (lf 3359031) (lf 3359031))) (node (node (lf 12282159239) (lf 6715389547731715719196) (lf 12282159239) (lf 12282159239)) (node (lf 1613893) (lf 1062972117002059788) (lf 1613893) (lf 1613893)) (node (lf 139104127639725) (lf 990893082218823688) (lf 139104127639725) (lf 139104127639725)) (node (lf 3228009) (lf 1098999267706437724) (lf 3228009) (lf 3228009))) (node (node (lf 319523) (lf 8855419032465845207080) (lf 319523) (lf 319523)) (node (lf 12249124504285802479628) (lf 1004410480452206634) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16980549861) (lf 8117459182130410602508) (lf 16980549861) (lf 16980549861)) (lf 138551552344088))) (node (node (node (lf 9740061023700435124228) (lf 6198808649475800924176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 925743) (lf 138546787581998) (lf 925743) (lf 925743)) (node (lf 121510733373595) (lf 1004423676470984774) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 7748434242956652068902) (lf 3293443) (lf 3293443))) (node (node (lf 114908697059465) (lf 1080943082923098128) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653868811560468630) (lf 936853734980976648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1941733) (lf 5460866824533992112136) (lf 1941733) (lf 1941733)) (node (lf 3227975) (lf 7674728338052042227762) (lf 3227975) (lf 3227975))) (node (node (lf 14698127515) (lf 8043591149838238384156) (lf 14698127515) (lf 14698127515)) (node (lf 1712327) (lf 891794096455729172) (lf 1712327) (lf 1712327)) (node (lf 7449960527) (lf 8707800026287440527368) (lf 7449960527) (lf 7449960527)) (node (lf 3277173) (lf 8707800059272789360708) (lf 3277173) (lf 3277173))) (node (node (lf 1368103) (lf 6715425585324827770924) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 882810542271004722) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 206716307144808) (lf 1098955282677825548) (lf 206716307144808) (lf 206716307144808)) (lf 107213658980392)))) (node (node (node (node (lf 1204357) (lf 119859854393390) (lf 1204357) (lf 1204357)) (node (lf 101716168335497) (lf 837764096744439852) (lf 101716168335497) (lf 101716168335497)) (node (lf 63228026216531) (lf 108863999959110) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389566557) (lf 7748434233061047418900) (lf 8389566557) (lf 8389566557))) (node (node (lf 13624270987) (lf 774698303832293392) (lf 13624270987) (lf 13624270987)) (node (lf 133602810945683) (lf 102261024538682) (lf 133602810945683) (lf 133602810945683)) (node (lf 14832853149) (lf 1062972121162809418) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 8707773021182350671910) (lf 3424537) (lf 3424537))) (node (node (lf 14161191059) (lf 94564442800152) (lf 14161191059) (lf 14161191059)) (node (lf 483381) (lf 1004393985764278284) (lf 483381) (lf 483381)) (node (lf 66528037642281) (lf 6272640657369000624136) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277139) (lf 1062947375842918450) (lf 3277139) (lf 3277139))) (node (node (lf 121506572181645) (lf 7600833269868454576168) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314768011) (lf 860280998456541222) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753663541456) (lf 7674593209172499939340) (lf 140753663541456) (lf 140753663541456)) (node (lf 107214463729699) (lf 8707800062571324244042) (lf 107214463729699) (lf 107214463729699)))) (node (node (node (lf 10000343173) (lf 1080971125435793466) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578930204810) (lf 9298239971626505338924) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14832787605) (lf 891820491177246788) (lf 14832787605) (lf 14832787605)) (node (lf 1007735) (lf 8117450179329202356244) (lf 1007735) (lf 1007735))) (node (node (lf 95118293049477) (lf 1080943082922688528) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416622771) (lf 1135026961187274842) (lf 12416622771) (lf 12416622771)) (node (lf 942181) (lf 1099000918584492112) (lf 942181) (lf 942181)) (node (lf 3195179) (lf 936849888971980842) (lf 3195179) (lf 3195179))) (node (node (lf 10537312403) (lf 138546787385368) (lf 10537312403) (lf 10537312403)) (node (lf 11658900732827557789724) (lf 936853735249412108) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 16846250155) (lf 7231925392399170682888) (lf 16846250155) (lf 16846250155)) (node (lf 3440993) (lf 990902981044699210) (lf 3440993) (lf 3440993))) (node (node (lf 1826977) (lf 8855247895680004816936) (lf 1826977) (lf 1826977)) (node (lf 6241787973) (lf 1004423674323501094) (lf 6241787973) (lf 6241787973)) (node (lf 16309182643) (lf 990893082487259148) (lf 16309182643) (lf 16309182643)) (node (lf 107212048367632) (lf 9003074071839315427408) (lf 107212048367632) (lf 107212048367632)))) (node (node (node (lf 11208302727) (lf 131954482479200) (lf 11208302727) (lf 11208302727)) (node (lf 129753983303820) (lf 1080977167783411758) (lf 129753983303820) (lf 129753983303820)) (node (lf 12618104422856248672278) (lf 1062957271447494724) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1958111) (lf 8117513229723985657876) (lf 1958111) (lf 1958111))) (node (node (lf 13892706443) (lf 927820694518611984) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 765686709819359240) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925315) (lf 1098999268176199772) (lf 1925315) (lf 1925315)) (node (lf 3178813) (lf 8707800044979138199594) (lf 3178813) (lf 3178813))) (node (node (lf 153933305790472) (lf 8043555121041219354652) (lf 153933305790472) (lf 153933305790472)) (node (lf 47834057990151) (lf 860278798225293332) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104127590573) (lf 7453367386077380771848) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391851) (lf 7453376426261984362564) (lf 3391851) (lf 3391851))) (node (node (lf 11611218053) (lf 1080956277599633448) (lf 11611218053) (lf 11611218053)) (node (lf 44535523106831) (lf 936842187357421610) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 909804097522712588) (lf 2023543) (lf 2023543)) (lf 107212853067804))) (node (node (node (lf 11342520455) (lf 6715317483540607893520) (lf 11342520455) (lf 11342520455)) (node (lf 925741) (lf 837768492509249588) (lf 925741) (lf 925741)) (node (lf 9224371956933029675162) (lf 1062972120894373958) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 891813892429758502) (lf 3211529) (lf 3211529))) (node (node (lf 114909770817673) (lf 9298239956233342550032) (lf 114909770817673) (lf 114909770817673)) (node (lf 12416630964) (lf 1004418174752014344) (lf 12416630964) (lf 12416630964)) (node (lf 1892455) (lf 7231754255613330292744) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 8707746006181656166450) (lf 3162443) (lf 3162443))) (node (node (lf 14698111115) (lf 9297969746852769595420) (lf 14698111115) (lf 14698111115)) (node (lf 14027366537) (lf 936853735786283028) (lf 14027366537) (lf 14027366537)) (node (lf 16175194343) (lf 8707854069482969071624) (lf 16175194343) (lf 16175194343)) (node (lf 3375481) (lf 990899677141106756) (lf 3375481) (lf 3375481))) (node (node (lf 100616656707719) (lf 8043591158634331406380) (lf 100616656707719) (lf 100616656707719)) (node (lf 6510223439) (lf 909832140035276850) (lf 6510223439) (lf 6510223439)) (node (lf 8255332443) (lf 8707610881700160389140) (lf 8255332443) (lf 8255332443)) (lf 810742495423397932))))) (node (node (node (node (node (lf 155653) (lf 107213927137324) (lf 155653) (lf 155653)) (node (lf 126455112851590) (lf 6863008545114027376684) (lf 126455112851590) (lf 126455112851590)) (node (lf 7584096337) (lf 945860937054306354) (lf 7584096337) (lf 7584096337)) (node (lf 16980599003) (lf 7453250299084138692628) (lf 16980599003) (lf 16980599003))) (node (node (lf 1138699) (lf 9297861653864642740240) (lf 1138699) (lf 1138699)) (node (lf 11216124825265393434640) (lf 927840485727911988) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 68725987057755) (lf 936859779543466058) (lf 68725987057755) (lf 68725987057755)) (node (lf 3178765) (lf 1098979475289178150) (lf 3178765) (lf 3178765))) (node (node (lf 936836693155233928) (lf 85768349646872) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3959840811) (lf 74773770788872) (lf 3959840811) (lf 3959840811)) (node (lf 6912794663) (lf 8117197971152999383048) (lf 6912794663) (lf 6912794663)) (node (lf 3408207) (lf 9002920932959310135346) (lf 3408207) (lf 3408207))) (node (node (lf 1946329101) (lf 927827291588378652) (lf 1946329101) (lf 1946329101)) (node (lf 6107553867) (lf 990873288258060308) (lf 6107553867) (lf 6107553867)) (node (lf 1974385) (lf 6567707499954620760076) (lf 1974385) (lf 1974385)) (node (lf 3219847) (lf 9003074065242245660740) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 927848737702264884) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 9298086849239174463532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12470512451469747699730) (lf 114361558098000) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139105067180253) (lf 882806691967041556) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1155085) (lf 774698306516647952) (lf 1155085) (lf 1155085)) (node (lf 837769598330101906) (lf 1135020364117229646) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 794719) (lf 1004418179583852624) (lf 794719) (lf 794719)) (node (lf 3440927) (lf 990883184466690086) (lf 3440927) (lf 3440927))) (node (node (lf 14161436819) (lf 131948911902744) (lf 14161436819) (lf 14161436819)) (node (lf 8389091381) (lf 105015709630476) (lf 8389091381) (lf 8389091381)) (node (lf 7315742795) (lf 8707610875103090622472) (lf 7315742795) (lf 7315742795)) (node (lf 3424599) (lf 936856486981271620) (lf 3424599) (lf 3424599))) (node (node (lf 990878240020267148) (lf 810740295393460264) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8634058124478159274122) (lf 122607895887910) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896979) (lf 7674611223571009454092) (lf 7986896979) (lf 7986896979)) (node (lf 878287698908119056) (lf 1062960569982451786) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 1220741) (lf 113262784675918) (lf 1220741) (lf 1220741)) (node (lf 7315234859) (lf 98961818288174) (lf 7315234859) (lf 7315234859)) (node (lf 2007261) (lf 1004413780731969604) (lf 2007261) (lf 2007261)) (node (lf 2105595) (lf 9002902902068126203924) (lf 2105595) (lf 2105595))) (node (node (lf 774704907278172292) (lf 7600869285471334072336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322573461) (lf 129755190755423) (lf 134702322573461) (lf 134702322573461)) (node (lf 843811) (lf 122609640210514) (lf 843811) (lf 843811)) (node (lf 3211569) (lf 7674728333653995716650) (lf 3211569) (lf 3211569))) (node (node (lf 810733704834072708) (lf 756690505076899868) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 581699) (lf 990896930777956364) (lf 581699) (lf 581699)) (node (lf 8389501035) (lf 801715507442368520) (lf 8389501035) (lf 8389501035)) (node (lf 3162467) (lf 990906279579582544) (lf 3162467) (lf 3162467))) (node (node (lf 1237135) (lf 8855274917277769089064) (lf 1237135) (lf 1237135)) (node (lf 7315529741) (lf 1062972118746890278) (lf 7315529741) (lf 7315529741)) (node (lf 68727597867061) (lf 7453367388276404027404) (lf 68727597867061) (lf 68727597867061)) (node (lf 107214463729688) (lf 1098999263142936668) (lf 107214463729688) (lf 107214463729688)))) (node (node (node (lf 13355901063) (lf 702640708586242064) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 119853210615854) (lf 61026049777679) (lf 61026049777679)) (node (lf 51133398278171) (lf 1004413780866187334) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162371) (lf 9003074038853966594068) (lf 3162371) (lf 3162371))) (node (node (lf 1140957193) (lf 1080943082923016208) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 882810539452432392) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852597349) (lf 129757338239080) (lf 7852597349) (lf 7852597349)) (node (lf 3195205) (lf 1062942977796407338) (lf 3195205) (lf 3195205))) (node (node (lf 3959644179) (lf 810733698323693596) (lf 3959644179) (lf 3959644179)) (node (lf 15503843527) (lf 1004396185324437524) (lf 15503843527) (lf 15503843527)) (node (lf 1135037413930598572) (lf 9002893888271801679880) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3309933) (lf 8117477227315245695044) (lf 3309933) (lf 3309933))) (node (node (lf 12148121733) (lf 927836086473179180) (lf 12148121733) (lf 12148121733)) (node (lf 114912858300615) (lf 105014769811498) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986667575) (lf 8707800028486463782924) (lf 7986667575) (lf 7986667575)) (lf 107212853395484)))) (node (node (node (node (lf 155655) (lf 107213927415852) (lf 155655) (lf 155655)) (node (lf 2751782921) (lf 819749696624312364) (lf 2751782921) (lf 2751782921)) (node (lf 12396716473473078771728) (lf 1062972119552196658) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846250203) (lf 765693307493105684) (lf 16846250203) (lf 16846250203))) (node (node (lf 2885902347) (lf 6715371526736136437776) (lf 2885902347) (lf 2885902347)) (node (lf 92487031301390908245950482) (lf 9298140896832749518900) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725718605853) (lf 990902981514461258) (lf 68725718605853) (lf 68725718605853)) (node (lf 3457297) (lf 882796793409601574) (lf 3457297) (lf 3457297))) (node (node (lf 1812111379) (lf 1080956277062172696) (lf 1812111379) (lf 1812111379)) (node (lf 138001260109995) (lf 1062972116733624328) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781927) (lf 6567707497755597504520) (lf 16577781927) (lf 16577781927)) (node (lf 3178833) (lf 8707800049377184710706) (lf 3178833) (lf 3178833))) (node (node (lf 10478164980977407000588) (lf 9298140883638609985564) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 58829979639883) (lf 122605479460884) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584161873) (lf 7674512144379207122956) (lf 7584161873) (lf 7584161873)) (node (lf 3383707) (lf 8117504250012521594950) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 1135014320561684532) (lf 872488965) (lf 872488965)) (node (lf 102815948431499) (lf 981879283209945132) (lf 102815948431499) (lf 102815948431499)) (node (lf 1089990970752647314) (lf 122610311954524) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664527069) (lf 990893083024130068) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 80999653353768227677749252) (lf 774698308798349328) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1089973376620322962) (lf 119853210615894) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1827035) (lf 114362027933776) (lf 1827035) (lf 1827035)) (node (lf 3162407) (lf 7231925411090868355114) (lf 3162407) (lf 3162407))) (node (node (lf 29138736029715) (lf 1135006070465789976) (lf 29138736029715) (lf 29138736029715)) (node (lf 434221) (lf 882782499154460684) (lf 434221) (lf 434221)) (node (lf 16040960235) (lf 7231889363602151653384) (lf 16040960235) (lf 16040960235)) (node (lf 3359067) (lf 1062957276547874884) (lf 3359067) (lf 3359067))) (node (node (lf 188431) (lf 92364748472360) (lf 188431) (lf 188431)) (node (lf 5436432397) (lf 891803992060379174) (lf 5436432397) (lf 5436432397)) (node (lf 16846332147) (lf 7231925394598193938444) (lf 16846332147) (lf 16846332147)) (node (lf 927848735286345744) (lf 8707809073069113884752) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 1543577607) (lf 13087014998) (lf 1543577607) (lf 1543577607)) (node (lf 368653) (lf 98964099989550) (lf 368653) (lf 368653)) (node (lf 2007189) (lf 1004418178778546244) (lf 2007189) (lf 2007189)) (node (lf 2105535) (lf 8707773011286746021908) (lf 2105535) (lf 2105535))) (node (node (lf 5301739535) (lf 8855247882485865283600) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476296319124) (lf 860268901815189512) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1925349) (lf 1098993765584724050) (lf 1925349) (lf 1925349)) (node (lf 3309875) (lf 8707746001783609655338) (lf 3309875) (lf 3309875))) (node (node (lf 5838675991) (lf 9297915703657241051164) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 122604942589964) (lf 1630403) (lf 1630403)) (node (lf 110016824881924623630630956) (lf 891813890416492552) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342691) (lf 115461069799506) (lf 3342691) (lf 3342691))) (node (node (lf 8191210140627507527822) (lf 8855364989270316662824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315628045) (lf 105015709876266) (lf 7315628045) (lf 7315628045)) (node (lf 16980549875) (lf 882782499758440460) (lf 16980549875) (lf 16980549875)) (lf 13087014936))) (node (node (node (lf 13745036271621) (lf 810727101253746704) (lf 13745036271621) (lf 13745036271621)) (node (lf 7583686701) (lf 138546787385390) (lf 7583686701) (lf 7583686701)) (node (lf 104576584825608357357895706) (lf 945864779774967878) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3252619) (lf 8707628905994274553894) (lf 3252619) (lf 3252619))) (node (node (lf 10035389073414974177288) (lf 8855419019271705673744) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925158) (lf 1004411577682149384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564549) (lf 1099008064269221996) (lf 7852564549) (lf 7852564549)) (node (lf 3342661) (lf 1098979476094484530) (lf 3342661) (lf 3342661))) (node (node (lf 10537361555) (lf 1134992876326207516) (lf 10537361555) (lf 10537361555)) (node (lf 1035941177349128326) (lf 882810540257738772) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211047) (lf 9002920909869565952008) (lf 7584211047) (lf 7584211047)) (node (lf 3178869) (lf 7748569367438147846212) (lf 3178869) (lf 3178869))) (node (node (lf 125355869667460) (lf 1080958476085477420) (lf 125355869667460) (lf 125355869667460)) (node (lf 113813078204559) (lf 1099000916034355242) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440393833) (lf 8707854071681992327180) (lf 66528440393833) (lf 66528440393833)) (lf 107212853674012)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214866432046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122667058085896) (lf 8043618180232095678508) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 16174948497) (lf 107764488331332) (lf 16174948497) (lf 16174948497)) (node (lf 8389615733) (lf 7231925398996240449556) (lf 8389615733) (lf 8389615733))) (node (node (lf 11476770955) (lf 8855193839290336739344) (lf 11476770955) (lf 11476770955)) (node (lf 133602945179827) (lf 9298239976024551850036) (lf 133602945179827) (lf 133602945179827)) (node (lf 8389369885) (lf 122609103339594) (lf 8389369885) (lf 8389369885)) (node (lf 3293461) (lf 9002902911963730853926) (lf 3293461) (lf 3293461))) (node (node (lf 10134659219) (lf 837764092583575576) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078618) (lf 666609717040283660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 62129454243881) (lf 8117233999950018412552) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162451) (lf 990889781536456754) (lf 3162451) (lf 3162451))) (node (node (lf 88521223348365) (lf 774711497971826728) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233317385788735498) (lf 1098983322371915796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153054011731837136) (lf 828753600296828940) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3539327) (lf 1062958370959196230) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630618117) (lf 1135014320695902262) (lf 4630618117) (lf 4630618117)) (node (lf 102266125508746) (lf 94566053838892) (lf 102266125508746) (lf 102266125508746)) (node (lf 1728661) (lf 129757338861676) (lf 1728661) (lf 1728661)) (node (lf 1153060609606910172) (lf 7305793440084505690132) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 86321394720901) (lf 837748699420803088) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987412501) (lf 138546787385430) (lf 64324987412501) (lf 64324987412501)) (node (lf 1585320401457348688) (lf 1062972121565462608) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326247) (lf 882806693443436586) (lf 3326247) (lf 3326247))) (node (node (lf 10182836929063844724740) (lf 1135026961187029016) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1024045) (lf 909832137485139980) (lf 1024045) (lf 1024045)) (node (lf 16040943819) (lf 765686710423339016) (lf 16040943819) (lf 16040943819)) (node (lf 3318163) (lf 108864000032838) (lf 3318163) (lf 3318163))) (node (node (lf 1319063) (lf 1134999473395974184) (lf 1319063) (lf 1319063)) (node (lf 7315628107) (lf 1004417077253636134) (lf 7315628107) (lf 7315628107)) (node (lf 16577880243) (lf 882806691430170636) (lf 16577880243) (lf 16577880243)) (node (lf 1080943082922598416) (lf 9003002014245277368400) (lf 1080943082922598416) (lf 1080943082922598416)))) (node (node (node (lf 4765048839) (lf 119859854442586) (lf 4765048839) (lf 4765048839)) (node (lf 15906218155) (lf 1080966172666970158) (lf 15906218155) (lf 15906218155)) (node (lf 16443285653) (lf 107759119622212) (lf 16443285653) (lf 16443285653)) (node (lf 2056383) (lf 936830093333495828) (lf 2056383) (lf 2056383))) (node (node (lf 9731956875) (lf 9297978747454954586128) (lf 9731956875) (lf 9731956875)) (node (lf 1396180759362289686) (lf 747672311309844488) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1990887) (lf 122610311299164) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 9002920928561263624234) (lf 3424567) (lf 3424567))) (node (node (lf 100065692762246) (lf 6862963500321660567580) (lf 100065692762246) (lf 100065692762246)) (node (lf 1459221259480481796) (lf 1098983321835044876) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091621) (lf 101164197412872) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260777) (lf 129754720993384) (lf 3260777) (lf 3260777))) (node (node (lf 352291) (lf 9298140890235679752232) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 1004411579963850794) (lf 1695823) (lf 1695823)) (node (lf 139104664461493) (lf 9002902897670079692812) (lf 139104664461493) (lf 139104664461493)) (lf 756690501989851164))) (node (node (node (lf 9740061028098481635332) (lf 6346382602065745772560) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7583686673) (lf 6863008549512073887796) (lf 7583686673) (lf 7583686673)) (node (lf 120410684874907) (lf 108864469794886) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 8707664934791293583398) (lf 3326211) (lf 3326211))) (node (node (lf 88520417976457) (lf 79172891050000) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107974313) (lf 936823495659749384) (lf 101717107974313) (lf 101717107974313)) (node (lf 16443547845) (lf 6272523563778688778248) (lf 16443547845) (lf 16443547845)) (node (lf 3260743) (lf 7748515314347014651954) (lf 3260743) (lf 3260743))) (node (node (lf 12550627475) (lf 810733701276532764) (lf 12550627475) (lf 12550627475)) (node (lf 14027382921) (lf 1004411578487455764) (lf 14027382921) (lf 14027382921)) (node (lf 7449960495) (lf 9002947931467330224136) (lf 7449960495) (lf 7449960495)) (node (lf 3309941) (lf 9002947964452679057476) (lf 3309941) (lf 3309941))) (node (node (lf 88858040197222780681601030) (lf 6862999537914772619308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092566125265038) (lf 1004410480989077554) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056315) (lf 9003074034455920082956) (lf 2056315) (lf 2056315)) (lf 1135014319756378152)))) (node (node (node (node (lf 1597573) (lf 13087014958) (lf 1597573) (lf 1597573)) (node (lf 12416524425) (lf 9297996777246626889772) (lf 12416524425) (lf 12416524425)) (node (lf 50033618214931) (lf 122608835559494) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389501021) (lf 8117369114535909539860) (lf 8389501021) (lf 8389501021))) (node (node (lf 11476885643) (lf 6641602564839673528336) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 9298140900131284402234) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103053766813) (lf 1098989367538212938) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490073) (lf 8117504232420335550502) (lf 3490073) (lf 3490073))) (node (node (lf 12013723795) (lf 1080958476085461016) (lf 12013723795) (lf 12013723795)) (node (lf 483373) (lf 860280996711710732) (lf 483373) (lf 483373)) (node (lf 108807751488355205487820840) (lf 828753600028393480) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293523) (lf 1098976173398753330) (lf 3293523) (lf 3293523))) (node (node (lf 720662262378037388) (lf 774711501327269928) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1053962173398212802) (lf 1004396186532397094) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 140753663525072) (lf 8707610877302113878028) (lf 140753663525072) (lf 140753663525072)) (node (lf 107214597963811) (lf 9002947967751213940810) (lf 107214597963811) (lf 107214597963811)))) (node (node (node (lf 1122437) (lf 107214866939962) (lf 1122437) (lf 1122437)) (node (lf 128655344099466) (lf 1135001672419835948) (lf 128655344099466) (lf 128655344099466)) (node (lf 16443400389) (lf 891820484734795844) (lf 16443400389) (lf 16443400389)) (node (lf 1007727) (lf 882786897804951572) (lf 1007727) (lf 1007727))) (node (node (lf 6346382602072256233604) (lf 79172890640400) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973740181) (lf 131949449314400) (lf 101716973740181) (lf 101716973740181)) (node (lf 827459) (lf 990907373118521426) (lf 827459) (lf 827459)) (node (lf 3244331) (lf 990893084500525098) (lf 3244331) (lf 3244331))) (node (node (lf 12147925139) (lf 6346436651858344083484) (lf 12147925139) (lf 12147925139)) (node (lf 1564859) (lf 936825694683004940) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 7453286321284087955464) (lf 15772246187) (lf 15772246187)) (node (lf 3473761) (lf 111063023288394) (lf 3473761) (lf 3473761))) (node (node (lf 1269911) (lf 810740299956912168) (lf 1269911) (lf 1269911)) (node (lf 7315529797) (lf 105014501376038) (lf 7315529797) (lf 7315529797)) (node (lf 9224480056519836713138) (lf 101164465848332) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 1135014318145765392) (lf 990907373722501202) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 13355786375) (lf 13087211616) (lf 13355786375) (lf 13355786375)) (node (lf 3154468903) (lf 113257751363630) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248573974) (lf 1062972120760156228) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1958079) (lf 8707854076080038838292) (lf 1958079) (lf 1958079))) (node (node (lf 13892706439) (lf 8855364976076177129488) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 860285394489851912) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990851) (lf 1098999263142862940) (lf 1990851) (lf 1990851)) (node (lf 3309885) (lf 9002947950159027896362) (lf 3309885) (lf 3309885))) (node (node (lf 1269787) (lf 774704904257503260) (lf 1269787) (lf 1269787)) (node (lf 12027736550504854511682) (lf 747678908379611156) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1135039063399416036) (lf 7674728314962298044424) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178861) (lf 891820485338775620) (lf 3178861) (lf 3178861))) (node (node (lf 15369347241) (lf 9298239969427482083368) (lf 15369347241) (lf 15369347241)) (node (lf 43435743043599) (lf 945860936517435434) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147507) (lf 8707773006888699510796) (lf 8121147507) (lf 8121147507)) (lf 878300893853155356))) (node (node (node (lf 92918464454789) (lf 6862891436130552741904) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583670289) (lf 837768493180338228) (lf 7583670289) (lf 7583670289)) (node (lf 9224371956933029609626) (lf 1098987173548294214) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 909828290939273254) (lf 3227913) (lf 3227913))) (node (node (lf 720655664502898824) (lf 1134986279257047056) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717040857256) (lf 990896930509520904) (lf 101717040857256) (lf 101717040857256)) (node (lf 7449944167) (lf 7305541231908302716936) (lf 7449944167) (lf 7449944167)) (node (lf 3195211) (lf 9002893911361545863218) (lf 3195211) (lf 3195211))) (node (node (lf 14698373275) (lf 837755299040804892) (lf 14698373275) (lf 14698373275)) (node (lf 1613961) (lf 936830092729516052) (lf 1613961) (lf 1613961)) (node (lf 16175194319) (lf 9003001974662858768392) (lf 16175194319) (lf 16175194319)) (node (lf 3424633) (lf 8707854102468317904964) (lf 3424633) (lf 3424633))) (node (node (lf 127005875314855) (lf 810742497369554988) (lf 127005875314855) (lf 127005875314855)) (node (lf 7583965263) (lf 909824987639660594) (lf 7583965263) (lf 7583965263)) (node (lf 8255266907) (lf 9002758786880050085908) (lf 8255266907) (lf 8255266907)) (lf 878300894926897196))))) (node (node (node (node (node (lf 286725) (lf 981891932693938220) (lf 286725) (lf 286725)) (node (lf 1035927981128999046) (lf 7600878308063751618604) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6510223377) (lf 990896933328093234) (lf 6510223377) (lf 6510223377)) (node (lf 16980598971) (lf 7674611227969055965204) (lf 16980598971) (lf 16980598971))) (node (node (lf 2885787659) (lf 6346436645261274316816) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 8855364995867386429492) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 1004417079669555274) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195149) (lf 7305793449980110340134) (lf 3195149) (lf 3195149))) (node (node (lf 936836693155217544) (lf 1134992876326060056) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8254873651) (lf 122604674154504) (lf 8254873651) (lf 8254873651)) (node (lf 16040911047) (lf 630578721601978376) (lf 16040911047) (lf 16040911047)) (node (lf 3457359) (lf 7748569357542543196210) (lf 3457359) (lf 3457359))) (node (node (lf 51129237020685) (lf 85768350122012) (lf 51129237020685) (lf 51129237020685)) (node (lf 7181295691) (lf 1004423673115541524) (lf 7181295691) (lf 7181295691)) (node (lf 62129722695761) (lf 828743704692031500) (lf 62129722695761) (lf 62129722695761)) (node (lf 3391869) (lf 7674755370644922777670) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597579) (lf 107214464008244) (lf 1597579) (lf 1597579)) (node (lf 90068884532267570048622626) (lf 94564443144236) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12470512453668770955282) (lf 115461540216914) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141304224719085) (lf 891813891221798932) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946296333) (lf 8043555114444149587984) (lf 1946296333) (lf 1946296333)) (node (lf 1089973376620331187) (lf 981897974907617358) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 778331) (lf 990906280049344592) (lf 778331) (lf 778331)) (node (lf 3473695) (lf 8707854085975643488294) (lf 3473695) (lf 3473695))) (node (node (lf 7748434236364146507923) (lf 8053440536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959791645) (lf 101164465774604) (lf 3959791645) (lf 3959791645)) (node (lf 7315742763) (lf 9002758780282980319240) (lf 7315742763) (lf 7315742763)) (node (lf 3473751) (lf 945863686236028996) (lf 3473751) (lf 3473751))) (node (node (lf 990879889489035404) (lf 819747494782418984) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5436432453) (lf 882810541465698342) (lf 5436432453) (lf 5436432453)) (node (lf 8255332435) (lf 765688909446594572) (lf 8255332435) (lf 8255332435)) (node (lf 878296495001272336) (lf 1098989367538286666) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 1613957) (lf 113262784872526) (lf 1613957) (lf 1613957)) (node (lf 3020251149) (lf 981883680853491758) (lf 3020251149) (lf 3020251149)) (node (lf 1810581) (lf 936856481008582724) (lf 1810581) (lf 1810581)) (node (lf 2105591) (lf 7674755343157132083220) (lf 2105591) (lf 2105591))) (node (node (lf 774704907479523460) (lf 810727103535677456) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416622741) (lf 860264503768612872) (lf 12416622741) (lf 12416622741)) (node (lf 942187) (lf 1062964968028889170) (lf 942187) (lf 942187)) (node (lf 3244337) (lf 7748515309948968140842) (lf 3244337) (lf 3244337))) (node (node (lf 1237015) (lf 8043537106642709839900) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 990868890211549196) (lf 614467) (lf 614467)) (node (lf 8389533805) (lf 8707664918298619166728) (lf 8389533805) (lf 8389533805)) (node (lf 3195235) (lf 114361558171728) (lf 3195235) (lf 3195235))) (node (node (lf 1826967) (lf 9297996775047603634216) (lf 1826967) (lf 1826967)) (node (lf 7315628101) (lf 1098983323579875366) (lf 7315628101) (lf 7315628101)) (node (lf 112434676557187077582389300) (lf 7674728317161321299980) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 113262784528408) (lf 9003074078436385194076) (lf 113262784528408) (lf 113262784528408)))) (node (node (node (lf 13356032135) (lf 756683904919994384) (lf 13356032135) (lf 13356032135)) (node (lf 11142328842320922066958) (lf 1135026961187029038) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 104576584825608357357961290) (lf 936857586962661446) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3187075) (lf 7305676356389798494246) (lf 3187075) (lf 3187075))) (node (node (lf 44531361882121) (lf 79172890968080) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418983) (lf 882780300131205128) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047258181) (lf 134153237332072) (lf 7047258181) (lf 7047258181)) (node (lf 3227973) (lf 9003074050948594499626) (lf 3227973) (lf 3227973))) (node (node (lf 6107127827) (lf 837755296490569756) (lf 6107127827) (lf 6107127827)) (node (lf 13893165191) (lf 1004400583371014164) (lf 13893165191) (lf 13893165191)) (node (lf 1135039063399366828) (lf 7674755336560062316552) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3285391) (lf 909834883848290372) (lf 3285391) (lf 3285391))) (node (node (lf 15369412781) (lf 94563771727916) (lf 15369412781) (lf 15369412781)) (node (lf 131405666967755) (lf 1062954526829281322) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880247) (lf 9002947933666353479692) (lf 16577880247) (lf 16577880247)) (lf 981891931620196380)))) (node (node (node (node (lf 155659) (lf 1135001672419401772) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 8855256905078282829868) (lf 7046766631) (lf 7046766631)) (node (lf 16174948559) (lf 1098983324385181746) (lf 16174948559) (lf 16174948559)) (node (lf 16846250171) (lf 8707628896098669903892) (lf 16846250171) (lf 16846250171))) (node (node (lf 5033517067) (lf 6862945479326081286160) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 1080962874132398132) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8389402717) (lf 990902975072010314) (lf 8389402717) (lf 8389402717)) (node (lf 3178773) (lf 8707745999584586399782) (lf 3178773) (lf 3178773))) (node (node (lf 3422724115) (lf 1134999473395925016) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109979) (lf 1098983321566609416) (lf 138001260109979) (lf 138001260109979)) (node (lf 15503777959) (lf 828743704423596040) (lf 15503777959) (lf 15503777959)) (node (lf 3211601) (lf 9002947954557074407474) (lf 3211601) (lf 3211601))) (node (node (lf 86322065875085) (lf 1080949679992864796) (lf 86322065875085) (lf 86322065875085)) (node (lf 50033081278475) (lf 1062954525352886292) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577312605488510992464) (lf 8707529812508821061644) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3408255) (lf 936857581124190278) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1409359877) (lf 107214598225974) (lf 1409359877) (lf 1409359877)) (node (lf 129205167038635) (lf 981879284820557868) (lf 129205167038635) (lf 129205167038635)) (node (lf 1810643) (lf 12819300456) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 101165002719252) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86321394720907) (lf 9297933711458680799248) (lf 86321394720907) (lf 86321394720907)) (node (lf 1482805) (lf 1135026961187029078) (lf 1482805) (lf 1482805)) (node (lf 1827023) (lf 114356189388880) (lf 1827023) (lf 1827023)) (node (lf 3211559) (lf 801734199140040746) (lf 3211559) (lf 3211559))) (node (node (lf 15944596496389) (lf 1135009369000722456) (lf 15944596496389) (lf 15944596496389)) (node (lf 434205) (lf 1004410478438940684) (lf 434205) (lf 434205)) (node (lf 16846266603) (lf 7453250292487068925960) (lf 16846266603) (lf 16846266603)) (node (lf 3391835) (lf 1098986073566904388) (lf 3391835) (lf 3391835))) (node (node (lf 778263) (lf 92365419561000) (lf 778263) (lf 778263)) (node (lf 6241738821) (lf 1004411579695415334) (lf 6241738821) (lf 6241738821)) (node (lf 16443662547) (lf 801717706465624076) (lf 16443662547) (lf 16443662547)) (node (lf 107212048089104) (lf 9002956978249003581520) (lf 107212048089104) (lf 107212048089104)))) (node (node (node (lf 2617319431) (lf 131954482479190) (lf 2617319431) (lf 2617319431)) (node (lf 892973) (lf 1135006070465789998) (lf 892973) (lf 892973)) (node (lf 16443482309) (lf 990899676537126980) (lf 16443482309) (lf 16443482309)) (node (lf 2056439) (lf 9002920916466635718676) (lf 2056439) (lf 2056439))) (node (node (lf 5301723147) (lf 810727105817378832) (lf 5301723147) (lf 5301723147)) (node (lf 1499191) (lf 666607518017028104) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 1099000918718709842) (lf 1990885) (lf 1990885)) (node (lf 3326259) (lf 9002893906963499352106) (lf 3326259) (lf 3326259))) (node (node (lf 5838921751) (lf 774704900902060060) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 1062954524816015372) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 909828288926007304) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178857) (lf 120958627938396) (lf 3178857) (lf 3178857))) (node (node (lf 10805813393) (lf 1080956277062549544) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285802479684) (lf 882810541734133802) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 139104664576181) (lf 8707745985290935238668) (lf 139104664576181) (lf 139104664576181)) (lf 131954482479128))) (node (node (node (lf 22541666230281) (lf 1080943082922508304) (lf 22541666230281) (lf 22541666230281)) (node (lf 385065) (lf 131949449314350) (lf 385065) (lf 385065)) (node (lf 121510733439179) (lf 1004418178912763974) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260675) (lf 9002776811174164250662) (lf 3260675) (lf 3260675))) (node (node (lf 79724190736521) (lf 981863891657768976) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 909832137216704520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443613413) (lf 1099008059235991647) (lf 16443613413) (lf 16443613413)) (node (lf 3162439) (lf 7305793456577180106802) (lf 3162439) (lf 3162439))) (node (node (lf 10537361547) (lf 6862999529118679597084) (lf 10537361547) (lf 10537361547)) (node (lf 14027382981) (lf 882786897200971796) (lf 14027382981) (lf 14027382981)) (node (lf 7584211023) (lf 8117504215927661133832) (lf 7584211023) (lf 7584211023)) (node (lf 3195253) (lf 8117504248913009967172) (lf 3195253) (lf 3195253))) (node (node (lf 125356406538372) (lf 94566053429292) (lf 125356406538372) (lf 125356406538372)) (node (lf 8781650092566125297862) (lf 105015709941810) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 206716307161204) (lf 9003001976861882023948) (lf 206716307161204) (lf 206716307161204)) (lf 1135014318951071772)))) (node (node (node (node (lf 1106053) (lf 13086933038) (lf 1106053) (lf 1106053)) (node (lf 12416524455) (lf 837764095133827116) (lf 12416524455) (lf 12416524455)) (node (lf 131955422773392) (lf 122608701341764) (lf 131955422773392) (lf 131955422773392)) (node (lf 68727329366109) (lf 7453286327881157722132) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13624254603) (lf 756683910288834576) (lf 13624254603) (lf 13624254603)) (node (lf 102816485367955) (lf 1135006070466347060) (lf 102816485367955) (lf 102816485367955)) (node (lf 12839492374438441861148) (lf 1062960575552520266) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3326229) (lf 7674755353052736733222) (lf 3326229) (lf 3326229))) (node (node (lf 10403094675) (lf 927836086473162776) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998013082) (lf 1004384090159480844) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66527500754985) (lf 8707529810309797806088) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195219) (lf 8707854092572713254962) (lf 3195219) (lf 3195219))) (node (node (lf 121506840682645) (lf 6641602578033813061672) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314800843) (lf 1098959680724262932) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541484) (lf 7231871351402665394188) (lf 140753663541484) (lf 140753663541484)) (node (lf 107212047671312) (lf 8117504252211544850506) (lf 107212047671312) (lf 107212047671312)))) (node (node (node (lf 4630683653) (lf 107214866661434) (lf 4630683653) (lf 4630683653)) (node (lf 128655344107691) (lf 1135001672419639340) (lf 128655344107691) (lf 128655344107691)) (node (lf 14832787653) (lf 134153237889140) (lf 14832787653) (lf 14832787653)) (node (lf 1139548161054703836) (lf 7453367392674450538516) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 95117487743109) (lf 79170608939024) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852171285) (lf 1135026961187078234) (lf 7852171285) (lf 7852171285)) (node (lf 193520556818512) (lf 1098992671106433104) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424553) (lf 891813892698193962) (lf 3424553) (lf 3424553))) (node (node (lf 10182836931262867980292) (lf 131948912312344) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1024029) (lf 909804096918732812) (lf 1024029) (lf 1024029)) (node (lf 16040943787) (lf 8707628889501600137224) (lf 16040943787) (lf 16040943787)) (node (lf 3375457) (lf 1062958376059502662) (lf 3375457) (lf 3375457))) (node (node (lf 1319055) (lf 6715425583125804515368) (lf 1319055) (lf 1319055)) (node (lf 6241738765) (lf 945847187588923430) (lf 6241738765) (lf 6241738765)) (node (lf 16846315731) (lf 909828289194442764) (lf 16846315731) (lf 16846315731)) (node (lf 1080943082922860560) (lf 1062963868517335120) (lf 1080943082922860560) (lf 1080943082922860560)))) (node (node (node (lf 9597689991) (lf 119859854639194) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 1135009369000722478) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098999269451923604) (lf 122608700686404) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023663) (lf 8707800032884510294036) (lf 2023663) (lf 2023663))) (node (node (lf 9731956871) (lf 8855274904083629555728) (lf 9731956871) (lf 9731956871)) (node (lf 1396180759362191382) (lf 1004393985495842824) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1892547) (lf 1062970465587028060) (lf 1892547) (lf 1892547)) (node (lf 3506487) (lf 8117504234619358806058) (lf 3506487) (lf 3506487))) (node (node (lf 13745439023113) (lf 7600833263271384809500) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 1098955282677751820) (lf 1630279) (lf 1630279)) (node (lf 132507057823917) (lf 1062950676256882696) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309929) (lf 134152767570024) (lf 3309929) (lf 3309929))) (node (node (lf 417827) (lf 1080956277062631464) (lf 417827) (lf 417827)) (node (lf 44535523139655) (lf 909820589593149482) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549813) (lf 7674755338759085572108) (lf 16980549813) (lf 16980549813)) (lf 756690503801831452))) (node (node (node (lf 92918464454791) (lf 702640709794234384) (lf 92918464454791) (lf 92918464454791)) (node (lf 368681) (lf 819754093999734836) (lf 368681) (lf 368681)) (node (lf 9224371956933029675210) (lf 108858631249990) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 9002812839971183280166) (lf 3350935) (lf 3350935))) (node (node (lf 114908697043081) (lf 1134986279256850448) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717040857256) (lf 1004417075240370184) (lf 101717040857256) (lf 101717040857256)) (node (lf 2007269) (lf 6567671468958578475016) (lf 2007269) (lf 2007269)) (node (lf 3293511) (lf 8117450195821876772914) (lf 3293511) (lf 3293511))) (node (node (lf 14698111123) (lf 8855247889082935050268) (lf 14698111123) (lf 14698111123)) (node (lf 1630345) (lf 909808494965243924) (lf 1630345) (lf 1630345)) (node (lf 7449731119) (lf 9002956938666584981512) (lf 7449731119) (lf 7449731119)) (node (lf 3342709) (lf 945863680867319876) (lf 3342709) (lf 3342709))) (node (node (lf 88859811084653856798556166) (lf 7600869300864496861228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 891817741525762098) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615707) (lf 6272640663966070390804) (lf 8389615707) (lf 8389615707)) (lf 107213926809644)))) (node (node (node (node (lf 1138823) (lf 131954482479150) (lf 1138823) (lf 1138823)) (node (lf 101166412513416) (lf 927836087681400876) (lf 101166412513416) (lf 101166412513416)) (node (lf 63227757748243) (lf 111063493705802) (lf 63227757748243) (lf 63227757748243)) (node (lf 14020088513050675347548) (lf 801722104512135188) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 13624369291) (lf 6715389541134645952528) (lf 13624369291) (lf 13624369291)) (node (lf 133603213631667) (lf 1135009369001033786) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980353181) (lf 1099000918181838922) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 936839988938145830) (lf 3391773) (lf 3391773))) (node (node (lf 14161207443) (lf 1135001672419213336) (lf 14161207443) (lf 14161207443)) (node (lf 483357) (lf 765688908842614796) (lf 483357) (lf 483357)) (node (lf 13282160193960349040680) (lf 7231871349203642138632) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3342675) (lf 9003074055346641010738) (lf 3342675) (lf 3342675))) (node (node (lf 8117288054694580748428) (lf 8855211866882985787432) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 981897982089117834) (lf 860285396503117862) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990771) (lf 9002758782482003574796) (lf 1990771) (lf 1990771)) (node (lf 13086933027) (lf 945866979402203210) (lf 13086933027) (lf 13086933027)))) (node (node (node (lf 10000375941) (lf 1135014320964337722) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 819754091852234798) (lf 1417261) (lf 1417261)) (node (lf 14161584277) (lf 1004411581708681284) (lf 14161584277) (lf 14161584277)) (node (lf 974959) (lf 8707745989688981749780) (lf 974959) (lf 974959))) (node (node (lf 702640716170477700) (lf 1134986279256440848) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702591025331) (lf 1135039055815114848) (lf 134702591025331) (lf 134702591025331)) (node (lf 876647) (lf 1004423677276291154) (lf 876647) (lf 876647)) (node (lf 3309867) (lf 101166479114282) (lf 3309867) (lf 3309867))) (node (node (lf 99516339626117) (lf 756690502392545308) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564855) (lf 1004417075508805644) (lf 1564855) (lf 1564855)) (node (lf 9224444023324234301610) (lf 7674647250169005228040) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490145) (lf 1062960575082758218) (lf 3490145) (lf 3490145))) (node (node (lf 1269903) (lf 8855256902879259574312) (lf 1269903) (lf 1269903)) (node (lf 5436383245) (lf 91266445205542) (lf 5436383245) (lf 5436383245)) (node (lf 2007157) (lf 1062950676525318156) (lf 2007157) (lf 2007157)) (node (lf 107212852920344) (lf 1062964968028962898) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 11208351879) (lf 138551552344160) (lf 11208351879) (lf 11208351879)) (node (lf 7449468971) (lf 6443155502) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 1098986074036666436) (lf 1794139) (lf 1794139)) (node (lf 9445859000902036996286) (lf 9003001981259928535060) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 927820697673220230) (lf 927820696129224720) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101717107859607) (lf 1004400582565707784) (lf 101717107859607) (lf 101717107859607)) (node (lf 1089999768121016514) (lf 1099000919389798492) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3350935) (lf 8707809052178392956970) (lf 3350935) (lf 3350935))) (node (node (lf 1946378251) (lf 8855211860285916020764) (lf 1946378251) (lf 1946378251)) (node (lf 12027664488512300269574) (lf 1004393986301149204) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9298240007368016167084) (lf 8117450172732132589576) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195245) (lf 8707755023276515573828) (lf 3195245) (lf 3195245))) (node (node (lf 12148088965) (lf 810742494416715820) (lf 12148088965) (lf 12148088965)) (node (lf 61028197523471) (lf 945849386612178986) (lf 61028197523471) (lf 61028197523471)) (node (lf 8121147495) (lf 9002920912068589207564) (lf 8121147495) (lf 8121147495)) (lf 878301993364799516))) (node (node (node (lf 11342520453) (lf 702640713149677584) (lf 11342520453) (lf 11342520453)) (node (lf 335889) (lf 8855274923874838855732) (lf 335889) (lf 335889)) (node (lf 9224371956382669815962) (lf 1098987168514957382) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260681) (lf 990893084232089638) (lf 3260681) (lf 3260681))) (node (node (lf 7674566190327676371080) (lf 756690501989793816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416630952) (lf 990866691188293640) (lf 12416630952) (lf 12416630952)) (node (lf 7986815079) (lf 7453115184498247565320) (lf 7986815079) (lf 7986815079)) (node (lf 3391821) (lf 8117459203021131530290) (lf 3391821) (lf 3391821))) (node (node (lf 8043618171440365453450) (lf 8855274910680699322396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1712265) (lf 1004417076045676564) (lf 1712265) (lf 1712265)) (node (lf 16040943823) (lf 1062924286098735112) (lf 16040943823) (lf 16040943823)) (node (lf 3449251) (lf 9003002007648207601732) (lf 3449251) (lf 3449251))) (node (node (lf 127005875298439) (lf 8855247897879028072492) (lf 127005875298439) (lf 127005875298439)) (node (lf 5436465169) (lf 1004413779524010034) (lf 5436465169) (lf 5436465169)) (node (lf 8255135803) (lf 6567806583544469602324) (lf 8255135803) (lf 8255135803)) (lf 878301994438541356))))))
set_option maxRecDepth 524288 in
private def p30867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0a369c78d0da51d9e3b387728e671de439947118ef21c42363c7790d8d1a263bc86888e1f1e1438746c58f0a1b123a2c7830e8919963c186648e2b1e0c38a46438f2a190a3adc78f0c851d363c986428e971e4432147498f16190a295c75b0a5513263a484c88e8f1d1c26447458e8a1322355c74d09911aa63a584c883631aa40d846a78d4e06c2352c6ab03611a8635281b08ceb1a840d840158cea0052339c673002919be33780148cd319a400a46658cca0052235c4a708d5116e254845a88bb12a422e43e389560f8a213c349084d12c625284b0a11f12b48475087867a421a7fbc4ad1fed41d610c9074a0db0cf483650498a524122813c34f204d40a61a79028a06316ec818501f869e407a810c34f204140461a29010a03712b480d466b867a19aa7f5c49d1fd51bee02286fa87ef12bc1fb4477895a11da1d2c34f07490e7e1a7839e873b0d3c1ce43f1895e0fc21f7c4af07dd0fd625783f485db0cfc17642f1867e0bc2179c33f05e50c6619e831886270cf41894311867a0c42216c35108590bae19f82ea85df0cfc177436d869a0db21d0c34f07410e8e1a783a288ff12b423f447b895a11ea23cc4ad08f111f6256847c9fbb0d3c7ee508d869a423283bc4f320ed40ee27b903aa15f0de408050ad821e0a3481c8136a127424c08250ab82b242a639d869b8efe1a6a351c6a30361429e01b8354a14b04dc81f8354a147044483f46b78efe1ada850c6d70e531d0439446d58efe1b5284fc171033942761008203002e132c0f745c98b92426e1aa90998dd61dd284bc10f20fd425634a8774a127017c10250918a9e155426f508f82f63fda846c0670a1e0db21aac34306a912ce25284b29fa305e47e8508b8c0a12743195089899607b2843c607062512de25284b6a10b15ec2bc84dea1071cec3bec77f0ef9420605c81a499e742040c4818b19e5420668a81851a09377e1d883cb1bbd40f627c903ca0ff0d0c01b8135207e0d5283cd07913020c744b0507d8cc2156431847f38fe61f4403787baa0f70d3c29e84dea0f30ccc18f8a1aa0ef010412c81ec862b0cf418a5075807a016c04146c18dbe1b02011c01d0046020a839c179062d41c602d8206a0df1434284865e851b075c146506d8c0e0c5280ac661202941ae27981ed0aa6137a834c7570d031cd43404317867a0c5a833c33d0c0e0c5a832c1710345418e29e80a1047541860e780b90205417e27b82c303e141760ea80870449415e0ea80870455415682a90571b960ec46f65057a0aa415c1d78dcea0b7139c1aa5059842e0bbc1045057876a41566ee8dd9078e3712829c3c3077e0eb47b2505181d203ac67c504f808a0512692cd25041e35fa826c3b707663df2825c33d0b5a16c4189504983aa023c11546eb8e6a1baa823c4f9008e07ba822c4f70bb11a5639a8694a08701040f45041808207c281fc6ed0d2f1b7c34b503d808e07b27f4c50f1fd118e605c80b30c72017c014503b859640ca81cc5490d1d40de1a684af06d91b2604782288a931e0c36441078a92151c51b4101820e06dc0805035858e40ce02281eea0630494216501d869a12bc80e8bb4a05f00a47f682a105dd40b6129902b808207b2814c097073d409e0b9816f073d1b0e3c686c2896b129425a818d0e721a7e3c4869e818f180c30084de8187030c00c80c6a043025c1d04d679ace3dcc8108f629acf359c1d983b11bc9359e7cd83cb1bad35766ae8d730762359a812c605093a18d2811c16308d940861dc83b11b8d407e04b83a2a03b019c1b6501b8c1210a423d5019a0323dcc1e48de4a0330f1c1e68dc6a02f37847d983cb1edd1cfe3a0873ea02b15e432f41a78b76049415441a5834a06cc0d35013856a043c09b50118a0a01541b1467b8f0a19ea807c6070cbd4036390878d0d31402e33386e2a0131b9c3b0c7790ec1401e30c85ca8ce319c43b985caa00b16e430882aaa007044409b5001836212cc350878d0e6d3ffe1a485a10222109a349c7670d253ff60ad85f10d3b1a743a087809ff7052c2f182d70be21b4c3c6877a9fef181423d466d869e19b22cecfcd028916662cc86490b3919b629e80a1074119ae3078312897f1624271824f0c320a1436286c70cd619b43af87530a9a12fc28f4fcd822e04540e646fb858e085c0f446b58d921e0c3b646ad9fee1ab231cc18f032a02cc0e681150d6918de31b86450c711ad605f8029031e06547e643f3895e0fca33bc6770d691bde39a86f68ddf1e0c37d46678cce1bba7f9c007000a0acc7f94ff98dde3fde3c1874e8e031dac38046b98f061ae2761c5270a4a3b0a38dc6710e35002600480011feb14041b047518cd61d427f9c3050b460a3a378c66b0de11abe3c286ae9fe31abc3c286ba9fdf1e0c35646bd8d961a363bc86bc8acf1cf43b5868c8ac7159c26685629fdb054c0a880289fd718140b9847a9fd3019c1034fe7857a01f608c82a880ef01dc03e80289fcb36ec0728d529fc716342c58f549fc306d40de81a29fbf3f7c79483b31e753f7e1db83c91e453f760b7817307453f6e7ed8f3f07963c8a7edc3b907663cb27ecc1b7037e068a7ebc2d905f53f463268645045a0c5a40fc64d0c8a05c418a47b99fa2207c13887b89fab09cc14188b49fa7162c2c68f1a9fa309cc14187a89f9f017c7e6c06303993f2e13982831179) (ReplayFast.packedGroup 6 0x19b21aec50106b92ef6237901e974f0cdc2e54ba3830a04da5cfc33d067e2e6e09285bb05592d6e298855c96331d842a64ad38006001411586bd051d286e20981048db31b645d14a05867a45da36cd18922de07240dc81c105920aec1638bc7173e2d6c36c8b19033a06145028ba7207a087456980fd049a039443a4a05830a168c087916f055e1b843478549051e0f2c1828bc3231e2e6a36cd16f05762e7c1649189067a07240dc833f232208745de918f173609041828a0513c6245450d8271228a228436c81050e860fe425b8a16a31f0cf486a4bbd977a2f1c32a865d0c9a463a8c8d16f05922f1c8c486550cba193483b8bbd231f165c5e186310b12463630c824f147546268b78655067a19340ec81e7231240b483b8b9b17862e8c16482bb178e18c45cf8619060a271c1378a56a3132e8c8c48b5b163245bc0dc81c105920aec0ce8b9f030a45bc0ec833d231a09545cd8305128609bc4b3518d978e19543268bc30c6218648c5c96d04de25328c4d16f058e2e8a8c3c271149546162d882a6a30713cc12c9040a3030c7c540517f860a149c82b517d860a0a3a8bdc33f05f545e64b7832112f545de04a8234a2eb14048b9c05106c545c62d48113084945be19f82fb174545b619e833f054e0a94267801b03dd4286850845ca2d700f48b4c4f703dd459e19f805b040145962098792a2c717e43a450e18b724382872c0d321c9132638d84c8a2c3191c32b8596a2bf17840a6845ca24f033489384b6a2bb17840a681590d321a6c390873b08ba12dc1ab83f90701456e0be861108f5456606a80d70051455e2f482f2a2ab120c1c283fb1f2d454e2f2814f05ad45460a685e108b5453e39d873d0efa1da42f8863f0b1d453625b914522971b643a151499fda00a414982eea28f0a5c18a5143812a0312083d143020e28ca8a2c14b0bc60b5a8a1c1070a962afa483c485120d45062f085ee9413052c0a68a08a27f052c854513da0aa1dac7b283cb1f45047e091811f039944ee0a690a8931b123c2488483131944e62478491120d2aae00b801f018923d655588f507f6237a555c40707fe2aaa89bc33d02e20732884c0dd0afa442289ac171062d29ae322859a94bb29ac52e511f829e447a865c2c121bd29ae53583f9157a073c86550d38a6608e2535c3f90cc21e3452ed0d314ba28d41348a6a94bb0fec52e8269144544ce11c8099012a040a869c3f9149a0fe48698abd957a23d420288f8a26305c48364abd880e102455e512ba25605dc152512f89de17620fcc04f03f144ae0d3912b054d44b61b983f6a25716e423d512982a20baa893c3e1224b1c1c39e512382320a92321c6d90c8544861a8834f08f1447e2f282d4a23b00840a25113a226056a385c6a50e15446e3c184dea23305dc0e6511788fa44560df83f2a2271a6c3505111837e11f2887c7510e8d43fe34a86bea1fb1d4437250e980d643d207fc081020900ee0d28fd9034600ec07f50e38caa18d201dc03b00f243da80cc0a104712a5e19e90e2952700ec7fa802894033fd404149bd8ab243a24bcc1bf0209233e4678979137a02e450049bda1fe40644de90c3119d25e6500897921fe43f45498a4d8ab21662500ca0104d229324bcc979066e2a5a881c22d2205443601e84f303e1442e392873aa2130d9c1fa51078e5e1ce287fc8cf082a43fa882c7210e6e12da881c29d0051440602d8028a1ff2a4c87ec273149943ee0948158a1f301ac0ad50f782da05bc01450f583e6087a879c14b02b51c163978704a1e305c483350ef8c8e193c31a48cf919e09c452650ed8cc243ae2ac8596a1d3181c31a50e7870a43962bb83e0a1c7182c18a90e18b6a197a86fc04503e143761bf821ea1b714ec11e50d98c1e0c5a86bcff7034e41b286ac533046d434e05c90c2a15312dc854815a8bff17fc1c2846ca1a33fb417850cf81a60f8a866c61108fd432e04090bea193155c26f50c7816e02c401450c5807e02fa861c081020143061fc8598a17f036408250bd80b6081285dc4f303d542e60b9847ca16f15bc1f050b5837e03fa859c163091a42c62fb846ca0b705f4308847ca0b300f40f7504d812e0312817c60508f9408e33286e2a03309bc52650178d2e1aaa80ac71b0dd111ae2fb846aa0271bac35446c18d821aaa800c36d07013fd602b805903991e5633986a88f2715f41fa4791803e020a3c7c4ed0b911e362be859a8f17124c2594789882a16623c3c1250b760aaa31cc03f0c711e1682c82048f070cfc817477f894a40023bcd019202d1dae1dc904c8e8300c482d46038c064052364c5290d911cd625390228e130d147fa46e1806e404a113c1d5044d08ae0ea822a845307541144395868e0e521aec34506b90d8e1a2836283f3074c0fc41f783a607da0fac1d303e908960ea8224851f075c147428b83ae0a2a212c34908490d7e1a2835e86c30d141b0442186921082211c349084511a6253846888db129c23643e189560f82233c4a708cd1a9637086a48db31b8436c41b18e8206c236fc7410e11005636f80148d071b7c34146cf8dbe1b3a339c7350ce51a2e39a868a8e3b1cd438e47698ed61da2383c76b0e0d1b463bf86d08e4b1dfc392452b8f1214aa3b9c7890f0d1cbe3c4872e8dff1e2437f47498f1a1d2233ac78d0ce91cb63c6872c8e431e3439047038f1a)) (q (ReplayFast.packedGroup 6 0x115c190831f13e2127c4a75185a30a13b427491a1965631648c1919d8576304a8c2d16709d645f45aacb5519da460c15d8c36a2fb0cf419f85b105860a9a8b3c287230a0b0c62f509d803e0302844c01b004a02fa81dc33d067e16c415f82a6a00f16848035035893602fa665c33d234932de0398c7503ed31f612e8bce98eb09d428f4c3b8a02014428f807308060d8260fc50115dd306603990690a3d2bbe2c6851e95a70c145694ae18a02147a40cc0e1017d1b6601891cc883f00c407291cc8513206436c919d22ce470c63a9089047e107c105821703b2304c5708c1923520d0c2808bef03ae30ec14485230e8a168c2d48c370866309a144d19d18322b8402881d7182600c41a18aef186e0a2404286650226309c220810f16d10a2660c866706c20f5435c81d7067a08f48e783a1179a1d1460f808f20920a243324aefa33a306457080510cce075c60980310686168c5778b690e8a473c0eb8ae1233a30640288c1300620d0c0428665022610d46134c3b806219e43a791d104b232da577c5a303ae0d0c08783550dc6199c3a28665010a473a20fd08918ea470c8b3919d067e0804101909d15de012400f84cb09a613ec20f8ae515c22b7481a91c7159a2c3c01b91b2883f0cf419f820309a6080400f823d213a0abc27d84cb00922bbc844823f2386467420f8c3b18262fcc5e78345206a471c0eb8b6d18be043c2d183050d820a3c62091a10d99107e19f820309a6080400f84fb09aa00840248aef213a422411f8c7523864674018841f207646cc8be85a918fa30648d88c2698fb0cfc10184d30402007c27d84d5004201248ce91c718fa332c8d8cc050caa07041b083d5074246c28bec1d706860cf419f820309a6080400f823d213a0abc27d8049233a0d5437186670a921d148e791c7172a2fac087917ca39f0cf411e8c19179a0d8429483d50742307a8e0c6f70d5146ce11f903b067e0bfc2df82cca077075c1a1833d047a0b1c81d8c19179a30dc2d183050d82307c1d083d50e1230163338bfb8dc60d525fbc6710de91b0629486c12091107e018919d06860cf419f820309a6080400f823d09f61354010804915de470c32a81c117ee2f2c0ea83550dc6199c1b0836307aa0e845fd8529011e1d14332841f180a46c6216842f08f9464e01691b0a11331d48e190892382422410b820b2326467419e833f2366473c01891d318322f348e8850100a201cc07080c1010a007c01280970412307c26584d309aa14a41568bef076230cc2b085850a3e0904182874f0d7208aa8e9c031233a422410b820b0082474660c8b2500a246c2844c33f0402005c84451cfa2ce2b828e5c89d238b09c44ef5189a3121d5a844c33f2112080a8d9d167239600c401b8acd0df62b828cbc4f7059607c265bcc33183214046504c7598ea0cfc65b84cb040607848d94cb7a32e32da660c4d30ac932de19f8201002e07b263ad1c318a632dc5f2919d18ea459c5818051006207240dc8cc119c213cc12c8b4b01fa03948e291cd80e6472e34186ed06a947165a591671606039419e81b90382082c5778c2f18162dec1828b89033a061443e4cc1a386314c65b8be503aa467463a9167160601441a1833f0a4e472c8e2820b0402080c577801f09a613ec60583b119260e841d183d506c21bc43a385a9078e33042378cd0a397314c8ce8c7522ce2c0c028833f0cf2199c1e583b11696324c8d19197040547168b38b0300620d5411f919d18ea459c5818051006201cc3738761050632dc5f285270a9a186467391c7185d32de65b8c9323920ec46705193867a0cfc11b91930469470e8e18c5309da339c8e391c4a39309548c751c7867e085c164909ca38b30bc8e1c33f09ce139462f91c1213a0b2460951678432459a8e0c217182546fe1388994a36f197432691b68e4f134c2ae47078e0e1c9a8dec14d228246ee34e8158a37314c481051b786fe166a8dac05100e946ce8bd8c2ea363039403951af89b21762342c0e50cca1a1405651ad867e0be28d0c6f723420e828d5c5450e892bbe19e833f0402080c0108aee994f00dc1aa8ca70dc946a619e833f054e0a9426a91a7804208228c2c33d067e317c8c28bf2a34b025411e51a389a613ec81091a187aa0d828ccc3d50e1146263758354996f0cf4656c53d014208f2653c7511943162428f4c838a4e1d12633c695026d2dee10b903495df135415648198db22bbc8c4837d06f2206259dc7510e2d2bce38d86f490330cfc40c82ff184520668ce8c6715e601441a281c90cba0fd459d820b0862112c2218449233232b46508b7b194e32dc81485010222168401784e519061184213871f0e2e1a0c378875100e61c2428f8389002a09d440c51898db22bbc8c45197842e30ba0d8c4ab01a606c28c4d19d0cba07241bc844323320fd46539197076e320a577c3f923122bbc8cb91998caa0704218844308f52bbe1fc9189088646641d4837d15de324c1fc865d039219340dc859b020a03ac2c6919f91e60fec46e519d867e466e28780670411466619f919905fe30aa8ccc3f9039206e407f83f9231246641be8afca33333440e0865508fa19341fc865d0b3603ac2c688dd11e645544765197867e46561ce839f2327134c8c8c01f0411462632e81c9067e0fd41b28367041145be298901e978f007c05f4bc387ca) (ReplayFast.packedGroup 6 0x460c0208b870ca606ec0e181a1018a02545b2831724822a745b3445588aa2d248c182c71859115661083af247e1154910523f98420ebc91f9183165e2cfe1bc8b3ea47f194c3258633058e2ca412c8563247e10540a180c2984347d459c9183058e3082916cb750ca6192c1fc91f52486491459c9183059618cc916524587f2194c32583a9074e2d24628922d08aa18ca921cb8707522de2920c2bb16d52a76329864b0376070c256861b060a06843198a9ca47f194c32582cb058e18cc594922d8cb6192c12c859b0ac548865979183058e305a5bacb7523ea48849169241088648fa920d221245a0f345c3523f87962dc2916d221088e48b291bc0e1082d2e765ea908d173948b6225922ca4432c1c5c9922109ce112c62e5221960e2dd45c99221199248745f4923b095a12bc1ce8523099a112c62e803517f60d240ea92370e8a08fc2d490cb181948f612e86c6a47712bc2818501213548e60128144a46f0d2435c874520ae16a42d08303181a0b14678522d87960f346284cb1823205125bacb75088e32c228ac5150e89485e281804f042207da84dcc7b211a2f12658cb7919620ecc5b84cb186f20eb45bf4b75a13632c25afc4af0a0614045af908d16e9426e225909b0792485a911c4af0a0614045d8908d18c91c2e38583e097e30b041638bf0a42f0edc622520f858e437a905c4af0a061404904cbab211a30fa640c4af1792423464051ff895a47fa902c1190555426e648844b07663142675c4af0db2147c0708585082d339625785030a0233565dd908d18e53316257908d17760dd40278b008abf14cc2af4cb1970e0edc5bc4c9588c24612162c5b102320b141554c57843a41625cfc4ad095e40a25c6c1a101852c1e583844519aa482462b83af24152d362d0893320052c1e9048c57240a32541d98b4d075e33549078ce519d613b42568cb1160e00c490b8b8d244610bc66285a10222426c2e58613173e128284dd20918ae32c45838ceb006213b484d5217a412315c9028c95075e48b2658d20918ae481464a83a706fe32c2904d209246e2d341d683c5242d48de25684af205232541d4844319a948d62599233a10617c290ac4ad2006172c0c09214a42f485c64a52318b461a5c27682b50dc2043c2e5832b051d48be39286a0a45b111c66a522b829a48a685584b2a44f017481b5225809e1992338c6710dd133062658cc0a4470abc8c15221895a12bc1cf839d004a1364216521f84e6299a90ec4ad095e486e050853d074948662d882aaa42f47d467252158c261282909c0490cc948462228630a41f48141d88c9481a3033c0688664a41b13dc8205095895a47ea49dc2f305f524d609a8933a12a172a481c903127624cc24989349277121c246893aa417481464a5197808a465a904c3791961481e20a859aa40b12b4257902923ea2d341e58ce4a4031a2433e51ff823610b28fec4f320652c8e5a684e723fa47fc5918b17006e0d543718fef16520c0417d8217043a0b3c58d91d115952c8e8ff8b4d09ce06ec0e18447089a10d45a481a316b22d0c30d85a124020d5437487670b960acc59192038232413a900d1ff00622b2c8fc821d165147fe5a68b2909ce47fa8fec4e7165247f48ffc2af058e0b2415d8b1716b22c8c01b85a3021e46961aa86e30dda1ba42a48697234947f6105821323f22b2a8fdc351206147e6279905896672ccc8468b1aa3ef13cc86f51f5895a12bc8f9c531073947c6308817d062d241e20783f4920b420c2f749039206241c482500f8cc2403a81cd039051d32861098ca0a16b06cc85a51ef860608ea8f6c05503ed47ae38e86cca3d32bcc21051e7856e061480151e58c0a11da8f1c5330ac1478629883a0a3bf0de42cc51dd8a7a0e8a8edc17308fd476632182d6a3af14040288360a3ab0adc80381850eea1a5480151d385b2081a8e8c50303f1473e2808520a39b1abc33451c785b20aa28e1c64f0c8e17562ea8630a367027c0508316a36308b40bc83108d8f07dc14286c70d6146a601280c4a34b1d9c14786e10656172a8d0c02501812d3e1d88b4ea30b044c2d48426a2db097436441b183621d328b3c00f051d319e2988564953b2a7454f848713051d8e3b38762984f0a3c36786aa97bb152436d4b9f830242925aac461084d2c263748354958f19943474a81a30a0a240e9833d067e45f45638b09054a0a9c8b680250b3e136411e8a8122ce2fac1a18527186e08745878b5519cd2a0619e833f16120a9415384d9004a08f4563854122fa448c14486550cba19345408b610c622e242cb861904ba16245384a81867a0cfc58482a5054e1364012823d02122b1c2a0917d230a2e7c14486550c9a2a045e78631184d2a062a082890caa19343188a8117ba309e12e82b70c32293a540c5410caa19343188a8096ab1d042819012950300dc19e82b70c32401c5408775063e319a584cac7224646145cf82af05762c246098b69184e00dc84d900696130aec8be8c36958f45f45aa91a1158e2d3c5848c329997094c5024b0986860a2419e833f05760a9c8b684d9041608746658b0919c246a45f34ac786860a248e491a5163a2c9415d916d041608745638b4b2353013c3a0850304ba1b8c7f781f6a2470cf419f82c1224546968e484f3173e09648c190cb05762f3412c85bf05120cf4120825d13c6))) (q (q (ReplayFast.packedGroup 6 0x139c1aa86e90ece1bb434b86d717721cac5dd844517920adc2d092148e571ca45d584ad095e0ebc5d891f520522f141e68b1a8e530de42218bbb176a0ea45d88b9f163647d41e28bc48daf1b5c2188baa8daf139c30a83550dd21d9c37686e30a9212b41a89031174210cc9188bc88c2b00dc083451787fa272a262c1c70cb2016c10c80cf0973145c36b42f985f2139464084e712710be62628ad7020e00bc17c84b91902110c2188b8706e231cc2ddc2b70c2912e622482f989722e1c21984b9170e12bc17c908d0e560d0c2628ad70e821ba43b386ed0dc6041c5bc842f177512e639584c515ae041c2dd8aed09722ccc3948c80966711143958343098a2b5c3a086e3009a2bb425c81d70b521d1429184af05f2423438a84ad177632541ce8bb095db2e0c15d82f9095e42343958b3316be2bb2599d18323ea2ccc1d98bb096bf1cac1a184c515ae1d043728751009a328217cc72b0686131456b87410dd21d9c37686e3020e16ec5af8c8116f231cc2178b870e5212e45d78b83042e0aec17c472986861d0437187150a920ad483f81570e512de664085490e5604a4256848108ae0d44818923109712d7e5d7872b0686131456b87410dc6013427b8433170e11146398b83042e0b240f7801916be0bf416c84b896bf1c5425684af03ae16a464a874518ca148c1d24aed895e426a49cc4490e5712bc90447298b520a3421291530bca42822ddc111021e1ca45c385bb09710be616c82f8898b0ddc5d784c5019e2e0a394c4ad021204442168b86898b0ddc5d78c8109ca1314265804d020e086401e905903da0abc5c182bb0972168c087837d187e0d0c01b8bfb03ae15243a2828f060a2f5490e825518ca149463d46d785de080228bc2c30985131628b84c50971145e9138baf00b6071c32c82870a2e0bbc10445c98a92075c3a2828f0a4647ba28bd227175e086c85e40cf8592130a026c4fb0a0614040268ad7244e033c08344c59706489c5f440cf8a0614040268ad7019e0abc5d784c3056e3202261c21922d5013608385010a0601342e48c80897312bc5d2404d8a02140c36b920b006213fc25c84c10986131425184af089a2d7c222843306aa33945c386e302221c54212842708c21194911921d009a055c22e872b0d4a012c332808b17390136281850108662e1c2228ce5098211345af81110dae482c01884b906aa1b8c38a842708ca109437686830d2e13fc2518133090e013428b8938809b01d4026804b245e117236bc1070a02140c2e484491901172615b80cf8a02140c067920b06fa2b5c083802f0a02140c067920b08622e1c2818501019e482c2e48c81097218542218ce48c2b062430d8b4c8b93033c224920a85af085c82340cf820e00dc2808503172613fc25c84c10986131427d84a3095e172464083550dc61bb438a86970c2a423481b837700922b5c16b8ba1212a0afc5c38111084e109483f81370cca058c0a6845d15da033c9174615820e00dc25c8b930a02140c2e48c8106aa1b8c2a484ff098213ec5d7861516f22b5c16b8bf90b620afc1548021042e081a16bc03706aa1b8c38a8549021e41fc146815705ae1b5c2198729170e11742124615859e0b645fc810f0519172608380370a02140c5c984ff09fa12e426084fb0b92145c30a8baf206e0ddc1b9901d00922b5c4dbc0eb0db1185601b83550dd21d9c2e585c9094612bc84682170c2a1d2c36a8bf117f20b4c15d82d9136d2fc601b83550dc61524087828d228a41fa5f4cbaf0436016c8e94ba597f242345d04b938a0614045c14b87895e2ee48468c6e95db12bc5428445090e339256bc4af15da423456b4b83895e30748468ba4966712bc5994b79843641c25b2cfef0cf12c8e26c84cf0ac92c5e0ea824122d92ae629982571543025411c4a3196462cba22ac4ad095e025c1d241078df62c1c083845514622ae45c9844f16e212b42578aa09573113c5b884e708722e0c1a484f716be460c83b82590c5a0b0c10585630aca2d9c2c2852303ae16a454ed10f0a3d28c637d8455020e2c1c32981c314622ae45c9918320ee096415d821d062a2b4454e844316e12a765b381d7095e12b48148b79068e2e6454e84e516be1d0437190d50e8a14a45b24ab98df62c5c55c8b70962f110c0834ab98df612bc22a84ad154340a41d88b78953b12b42d085a3170647ec5b34a3196d61bee223810688ab041c5ba8447162d10fe0ea84e31905041e329864b08aa18d454e8455020e113421f8cf10c3a337a21fc61b0c323362083ca9d08aa2dd4583865b0ca6192c0e18597020e1bec21f8b4919b2094c2c48be3062e2a8418d830517e22a5237dc4ad243e2ae221fc23f095a1bec2c48b532476094c5cf8be919362e1c0ea834706a240c421f91ff181a31742cf830509ce1b02083c65b0c96165c58381071462162461a4a31985a12b455c86fb89062afa083c045058e1bec86f81e909c2133426784f9041608748ff810719b22eec6288b010b12013c51d8a7104d61b62083c4ad095e0e745188b870906041a5c3cc9b08c23322518ca31157209b45334a9d970e11545c98b75162e12b42579029076a2de222acb750ca606ec0e184ad245a115458b8b87008245bc12c8b79153a417c5b3831503420314219809517062d9423083050482285254ecb75245a11545cc8b1704b2) (ReplayFast.packedGroup 6 0x266205ec0bd03c6093c2c48c8283c713dc20f80bd0ca21924318820b09f2085c10e81e303c2339473a824d194236746e78d0904fa09b45fc4ce583c2087410b84f9041613341268241194209f41368ce5047636746e78bf91a1133967368ecd17f234da20fc41f01792b1e04a80c08d1709cc4a7454b958e04da20fc20b099a194427c84f7042e08740f181e1190616346728e911bca152c73a841f1ac635ac1d98d08883f078c0f084f909ee085c10e8c830b1a339474886510416379473a84cd0a96133c755841f1f0a373c7b482b3056e00b407280891df638fc7f38119059e2e7482786b303021a2c056441f809e133c74d82b3056e107c1d98db11b1e3f9c1678b9d0d661bac3a0441f8416138420f8ddc9d5713342658283113a10442c14ea3836606fc07e4e9b9f0a3ea41d98df49ceb13343288e749bcb13342708d731ee6013c73a841f1bc93a4632886490c62133c6068e911d563a6c7f58ea3201e0ecc7c282b3056e3bec9028e3ea01f37d415982b71b6248146c74feb9b020acc15b8d47240a345a755c4cd09960f9c2c14ea3899e133411d900f1d363a8c77382b3056e3ac49028e0e9d47097458b8ff1242d3a6e7d482b3056e3c0c9028e4c9d233eec15982b71e1a481472b4ce58ca2192431884cf099a3a847558e8f19ca152c74d83b31b3a39d65508d269b3f0b6c08e82a89a4f0c5c89a81790189339660682b3056e39d49028dfa981b280c19089f497f300c4027921716cb2d94039454b8ca20f9c8d983a083d3073c0ce40bd8ca2192427c84f70c6202f42c681e90a96083c1de824f14762f5430c8bf91d21152e2a5899e83d302f42c686510c9213dc3188d27041e3394328864909ee18c40f484f9099a2f545fc8e8f1d5637ec1d382b71d3627fc15d8c0c9a4f401c4cf40bd8ca2192427b863109f23fac2c4824f1a4e28ec5ea820f0c322fe47488ea3079602f46cf454b8a962772807c3e720413fae328864909ee18c47f5900784f633927f5c6510c9213dc31881e909f21334693820f1fd62f545fc8ea11d1e3aac6fd80bd056e36744ff83b30576303474d4feb8ca2192427b86310502349e32889a306422664675831505763496198899699d7268c190899902e231ea2fcc5f90c85339613b8cb7866a2772653c5a3021e0a3a5fcc4cf099a19445fd8bf9062e0b6415d81210551328619a832d1529320e328864909ee07843188c6f98de28ea5fdc4cd09962fea640c2bb062907a602282c703d130760e780fc851b043c14640bd8ca213dc821804105760c4c18a809502e202f407b8c7b041e084c6928d270b12307263dc9a3066e24f2637c33113fd30d602786e30dda1b947f786830ea232da610d0fd1769307630c8a3a981b19448d9823906252fee102801f04712fe63288bf186260c5404e823897d321d4450832b115d2f5651d832114312f1626784cb05b2474c01082ac8d830d1c3604a6b8ca229aa3c1c4dd0f052f0615b9006977313a48ea4bb589c632825d8c401224d2ebe27390a697570cf48074ba58066479a5d1c24922fd2d0e06990e68bff05ac2ff424b84962d0a56bc15315ad2e8616391ac973b08448e849078afa241a3a0c3430e811b260ea86c88df704a437d4b9381b245925c3c40f22112e0e2568fea8c2b18545e04b799db2097474f4b5f836606fc0814b558b12267a5a1c0870a4e08a2599c46f074500ee0e7803a85ab178c16a4b29896244941f14b1b82e611ea576c6570ca216f48424ae380c2073256bc1fb05e1272e0e780d7039926e628181f692e312bc06c81cc9273121c25947c98f92137a3bdc31b063e25d2395c31b063e25c2394d1830b311b7e2bf84de8cb3027c23983a28477025411d4521895a44621c3c3450cce1d141c391d6898b327c90e8bec851b168c14644c3a20a45421b1c25701810bf60888b54838f16c42ec40cf8892071c0678615182e041c16484b9042e010459781290376070c0ce818512820ac417e82d917e9071e0678615089213141098ae8819f071c067820b05920c020e3c0cf0cb2071c273861516522dd4019811106aa1bb434b8185026e0abc261821315c5033e0e382f909ce18541b18b29020e033c1648217006e2b2c1aa86e30dda1b9433386830ea21ca21b1c65905f2139c30a8b75006604441aa86ed0d2e1cac1b18ae309860abc5d14363809a139c5ba803306aa1b943a885210a3e1bb434186e30cce16fc02891d718760d8c36c856f228203342228781185a1b7c1db83e08e570be42738b7500660d5437287510dda1a0c3718667038e185406782c9042e1ca422283c916011ca60268521025216fc0dd81c300a246d461d836322821e04222873f033e12dc4a48131137119660e382f909ce10cc2df8615009a2d0c5ba803306aa1b8c37686e50cce1a0c3a88c290cb214840678afb00a246d41b191510daf4504390877a8cb310cc067821315f5071e17c81c7020e00dc2198615185219640678afa8cb3139c1aa86e50ea21bb434186e30cce01340288213187633ac65241c7838e139c30a8107006e04441aa86ed0d2e196415781370c2a041c02084b9088a06246164659808212e48c18c34897313dc16484b8838f18540e384f70592010425cc21703dd071e36b820b0c2a071c32c821315c6016c25c46d789ce013465381068c2b041c3948bab0c2a)) (q (ReplayFast.packedGroup 6 0x1df42f785bf24fd4a263288405096e441439d86d504e64952941c27313c1279e01f814493cb09cc4f24339867239d42c280bd23ce4a24947865125224a0c8f38405096e1cdc252856922c617844f3529182e20a4418a52899cea0ce42c28405096e1cec3be80bd0ca21924944849f13ce45042df927d0c5d4a269408e75190617148a089e686731a2c73a91e725120ce2947cc83250f175c943528b8102087a944d28b1906175c944528b8b0a163c17a84a51d0a19442b48657092612cc39d87370d364a2c17789e7028e06f40da81c50bc2056c8b1806b250603f418c928d8a6e2a82945c29106564a0a19cc68b250204c419c85bf237a279a19cc68b25020ce464192898b0a02f4943c6510c9249fa4f3c27313cd4a1632e865b032204fc8ac81cca50709cc4f1528184e6277a93fc63124fb14b42b046df8b021b7a742c5851d0903fe1fc80fea4f712dc93a873aa4f30a6418a527788522c6a93ac77d029e16fc8a047fd8ffa137a939c42908ed49c69278a2ea4df19443248630a4db410408050e9a29a43a489f526b8f82137a934c80309bd499e40484dea4cb064c062511f852a0bba0a7c5e5029e194432b87250daa447a931c5cd0c65498625b91530e75497e14f831486b712dc39d87250d3617840a6845d215205641ad802f00e5447e22d911f08320a1c2de525d8bc217c2928d2511159490e92188a8a4b7037c0e65259891e12c292bc4072481494e04c823884ef494c13482771369494e4f8826f13451c162ff8705168527de4fb8b4313f5294e5368a73149e44145295247a11a0e024d0c9a104de27ba05ed247017a13cc3c4524d866e25724cec99d04de27aa4cdc99b04de49324cdc99d07f6266a849d0bd212549364f283fb13d5492e27c84f71f09491e923924b24a622a2925c0bd248e492c926826911620cd492b88bea49b15f432888a31136227492084b70e6e1c0c8728b430706229c92692578aaa1752926c8af133e0cdc0be924d10e9492e92380bd065a492a929c2691171492e2be86491146226c4549241096e1cdc198832f0e0622bc43a8b430aaa4094453524784f2492c05e924524ae491c2aa827124a5495e9289243080e12dc39d86d50ca209c492ac9df06420cdc4f1894f02e20c54143829124462782929c5d513bd492e13c924b24a309c44f7524d893611f2925c0bd0afa492c52c826b080e490a925c279017a490c25b873b0e721df43b9924b0662491c138924ca49f127485c524d8afa19242b489e5065e2ec44a78385204a27a2925c5410aaa491c2e2848f0bde18ec30f524984e22792923c27113e149161388910a48709c44f5524191460fec45451bba37617ba52cc40707fe29628dfd1bf248209dc137889aa48346fc4438269111146fe13f8279237d48fe23e917f885e11fa8a9c14b0d361df40ad821319d52fee5fd88aaa02340448bf46438bca190c8a9523b81023f8a806d00d02b548c651d833712bd48be24f8632a45b04a422b5227852241b2911c14b05a919a6039867b0cd1488614382d4a43f052c0ac49f393e60cbc4a940bd89e602f290ac91104e62472905c27b04d224928e8d1d115c1482602891ff9fd62b828f7c30b039947b609081cc9fb73f6c6df8db5076236da7a9c61d0c323d4a8f3c27313d53fc612e917f1fe21b228eac68100e51a760ad869d0bdd47463a78fef22fd46ce26684cb0b053a167f18e84a35b19443248634996f3f8c2b3ce85196d03b62b380eca2ff14148f6516f9f4a37c41d98f808b1f44642c7474b8bee1d2a2eac6510c9217528b6c6d505a944260ba80769fc709ec8844f479fc63d242c48f46939b27341fd89d6a2cb45946aa820f1a394596109820d1d01449e04b80c0a23309ec13b82691361443e0338204a0e3018c83846ad8a06485c356851e920b171448284b6a21309e413488baa20b178c0a584b70e76440634d86d50efa0b540ac82b50bdd439e33c8072a14316247b94e559caa16342c58e609cab395c2c48e5480b7127c317405980b60164179509b8bee1d22841cff103ed404635986f7202141c616f8206a06f09cc488503180a21b6280ec0d10ed9403e85584b6a00f071407e4feba0d201ca7f3c41102093aae26189f89d0b09cc141889a8e7b047c21640bd8e7a02f21f3c3e70cd91cf627b873c99d7178c2f84c8384e627c25fdc40114411cf612786510c9218c439e8c830e7a07846754995a10612da39ec24f0e791da60b883148e7b1cf41408547134502f627b80bd132a1da24cfc8af064222824cac6510c9218c42668995049a09046f88aa11dc926560f08ceb19051da632886490c62401c2c7c58f0e7b267c13789ec8b1f0a041398994883f1cf43b4858e817b02f420f824f09ee2fea6f2c331147532de4558ca184e227b25fdc5890c9219443188a3b17aa186419b895f190644d44cf8bfb041e3a1220fc4f7083e02f432486510c6232dc0f0827b194132de12086510c9218c413d8cb71bca2fec760441f817a13dc20f81e119061924328863119d709cc4ef8ce5866227c220fc64909ee194431884f9083e33946f2899f19d609cc1418e831e5a2fe41bf8d56981b3034748c3310636287273ac27313dd37961078e8299d7267c2c68f4899cb13dc32486510c6213445fd831702f205d467582131aae00f4880441f97aa0a044d181e38642) (q (ReplayFast.packedGroup 6 0x266e22286349333024c04881cc92f3024c9324961813a07324add06f0411255e284821e92371cdc2594919831e031248bc1b312f12406148906d037a0bba3e0caab041109de07f826904ed1ea6222842f15d909de3e080bd04ee24644b5927d0f522056328864908751ea613b87c101fe0cd4538427792021ea448c857901fe02f4196831d04ee245c40a81cf093e43c4550906484ef1944324926304ed205640a908484ef259413b896692330ccc07f49178fb64212488c1b5194124062bc87a9017a40423d4c0ff04f2240407f8fe3017a1ea4842832d116209dc18e88b4920309a407f480d84d209e445e480981b202047f347ff890e058c3bf47fd86a2456c42c47c184f603fa3bbc537203119de33b87768e9702f493e472f849e090476044b5892212d2391c49b24ed1a8e0a585e3220111a625b85e124650f8e31685648673135426c858285ab4a2443a42778af2194414c927281ff0ce405e86510c920f8c07f891d12221f0448d8579210a09dc4809263202109de2be89170f82421432883371232247a07fc3e3067202f407f8a39134209dc4b0857d144628d44f78651251e297425b87370e0643945a1838324e109de4f7857d144628d440690850ca20cdc51e849107f612cc39b870321ca2d0c1c19255145d03fe19c80bd0ca2192407f8277146627ac404899d210a0b54931895c85ab15f450f80d3101242143288649065e27f42e78723141a052c319857d143e12ac4048481093228b40b183850d461a8439786d508d20b5420c828715d91c8e40490850b9e15f450f865705ea0a5488f8aed037a289c20c842920da45445168a170e46122c39785fe84ef03fc328864904ee1d2c2eb922e8fef2f7419d474b84ee03fc1f180bd0e9615e42bd895712b61fdc2e687fd220a1ffa3fbc57d0af2073c32886490c62422c2c887f7226643c24adc57d017a0fe44cd808124d9255e07f82770e9615ec2bc80bd0ca2192424f89570b9a1ff418d927f0c6a20048484957893e254e32886490c651fde25b87370e061fdc4fb89de8fef4a3418d8a1512a2284a3a5c0bd0ca2192493e843b893e18d213bc0ff07c602f413b843b0e9615f43fb895b12a6255c1fd927b12b1256e2cf85d70afa0abc30986510c920c7c3198481093212cc39d87370d361b543be870312b6052c2f18ceb02b20b542f784e5021e0a3c35a85ca92b727845038a0b12a30fec5a147f78af615f42bc92690ffe052c84287f70fb2034c1fd92948f4f1244259443b817a194432486570e96175c3d382950b7a18cc318843b0b220b3417a8805a05607b401e81008f4f15ec2be857924d242143fb87d901a60fec402814d25291d2e05e928684ef03fc19c80bd0ca219243d382fb04ee27cc0a5874b0b9a18cc24084b30e761a6c36a915302b2056c8a282d500d607cc158821f132d1d2e2bd85790e951e9e19c80bd04ee1e9c2fcc5f912a20c7c4fa47a78af615e432892830e971ff4842832f0fb117e6197831b12a909de4af832f13fd03fe19c80bd01fe28cc51b814f04ee49d42e8c321142d09de51b833113f9053e9268a3681ff0f8c19c80bd01fe073c6378143029e4a3c5ea414f82e2320a07fc0ff067202f491885790afa280c0a78a1112c627c4512814b01a647120a7c4a50ad20cdc4a987d90296178c842814f050e0a6416a85f912a9053e3ec90850ba215a457689590852053c3a5895a81ff0ce405e865101fe31bc0a1929117aa15e42bd899904ee1e9c17a82950ba20b324ccc651252226641908800933319449488143017a421414a85d106420b344f182f504de2662637c3e3067202f4637928f8af2404207fc3e3067202f432b92310af215f42bd8a0301fe09dc4b189f1144a1e9c17a80d3223e051c8e2d1c5252903fe05e86510cae0cdc4a787d904de421449e82950ba20bd42de911f12b210640da81c501fd280e9478a03065e258a947c33706622542941c29f17e1404620a9010a4eb05c49415273a5060c4c92bc1790471246624883fb09621cdc3818b4321ca24641c19255893249ca8b6d16d0d4149260e28104a38b0fe4808c5650b311ffe3ff90849943071408147a79022137a1f1c339017a46fc9219251248a47141f188ab0afa1e9c44f924121d11e9e2be9257113615f445180d30f4e421432886490cae328443a927524fe22744cf85cf245d32861979295113a051c88f43e3a4a249148e29243237e082c19c80bd0ad232842be9249019a100425b87370e060f8c8088657248a490c19c8ca10afa492420084b70e761b5405e8651251e09c43fb89df24aa27c4842911f052a173c0a39293859a04a48075245a48a21a28e2d243237e0ce405e91c511561e9c2be90852526227c920927b11494a5625284b7201e1cdc0c18674a5270bd444e832f10ea49d618d927f1141471692191bf04160ce405e8569194215f492480cd080212dc39b870307c64714808c271096e1cec3fb89e1210a453493a9010a38b46fc17a91c5251f0cbc9448339194202f493f82712519498e24f9262a51b0c6c4f1527f8af219440b89135062a08e414f927ea51309c44a752838af2194418a8317053208e493fc027210940de1b9859886730ce481b4e7589b6160a641c651226a4a340ce40ff81fe130a19cc3391cea4a0c8f385e30b0a02f432886492512320c20284b70e76) (ReplayFast.packedGroup 6 0x41468288db901ca3542952d2ab11f9282e3c28d7314164a9a076c0a701d94a3e18f8a5694db09c453651bda59e236418f8884916f10ec94788b70ca2192424f8633089a069245bc8b705064b246b98331230d22de94792a50f0a4a2421d864911f2194424f81a50c6604a42df91bd116d4a963c28d73256e4a6a94fc14303494a3e94f928f04ee07649599186a53f0a0c94748d3a53e234a43ec32f063621f2943c2711251237e95288ce887709dc95a88df0ab24a1c32486510876237e3c288df04ee076496892d304e20cc453652d1a5a223da96bc7b304e2207296acae120061a5c3ac52d384e22922968c33111954a8e01c80bea50f09dc95a92870f0a4a8a943c8df1ae61e1494352cf86420cdc43e52cd87fe2aa2965c58d0b163f22964c27114e14ad63c288df1f9528f6296855c91bf09dc95a92c904ee237c95a878503b24a8c505c271141628f2964c65104b207641299135102a4b1e13892c706620c6c52b52c794820c8452752c584b2166295ac78504ee4ad40ec865104b2094c89a881525874af4960c8d10642230a951c1db254649ca95fc871066221b295ec3310636236295dc34d06960e0295ac78511be09dc6b992b490cb2194197886ca56b076c05f802724e64a9a958c3b11f314a5e328864904b218c246fc8df0f0a09dc32b92890f724a5c95881d9230e4ad405d80b3080e43a494f8ad71fda00a4177829d050609c418d8a54a5634ac494752b98ab6137a958c2770f0a076495d528f8f0a09dc0ec928ea52f09dc94b92b1255e0bd48c38651050609c418d92b914a94ac613b92970f0a4ac417a92bba5360c6c32892bb2572235a95dc6511faa4ae61299134a56f0cc494c5297a52e4ac417a9187256b0a0c959c271065e25aa94fc283253d4a5e3c292b105ea4a3e94b8273251d4ac613b92af83b20bea952c33111f949ce2ac81dd20224212812d2a50f75237e6b988cf0f0a09dc46f88f906624aac2ac927291df0dfc2cc48df9ae6233c3c282770ca2192445e92af11f215f446f88f5066223f42ac90250c6a23bc2408b43224b449425852af8f0a220c6b992ad865e233a076c0ed09614aae1388a72a55342244f3529d84e621da469d29d11a54a9e9538331066e21e2953c885065e2342952c27110414a8e01380bea54309c43e1529f84e2294294ec27311654a6e94d88b0a30f0a0c8c3529b84e6233294cc8bf04e623ea94bc877065e22c2941d299116f4a5c45b4fcb9f964a0a94cc27125313f2e1418fcaa5330a0c5305283a50623ca94bc27311c9249e13889269f9709c453448f991f23f2c1388a6e91f33f2c47c5289a5120a0c139886aa51f23341978880a51321bc1388924a50f4a1c1388a0b14914a1e465832f10fd4a0e13988b899430bec32b91531fda0a7c6504295852a16f27fdc58d1ff52f1e00b8bc6a4ff062c442478581021e1293dc1a3088e067293bc139033949d67a582b71c55099e0698266a4db01543635205852246c28f6c4ef0ab946ce11680a2a2133d546de83cb1e55291e0bc91089487087410c82f093e702748a949ef8b163f0a4abc34d24d91e163c2827712ae164463749578f0a09dc4ab8c6e930310cc23d49578f0a14b413b86510cae0fe42088339141a46cc2c1855d0a0e255c8f681d904aa3a8c803831719421e1c90282ab004a27cc23f81e9142226045218a5d13dd290e3288649096e291c39b85bf0e5a18cc2408a4294bb09cc5114a47896e1cec3be914104e61cac5118a40948709cc5118a47148217fc52149819302233a168c14b05a11e1613b8785020202e43c4891714ba35cc129865122370c5c508478594ba35cc3c4827708220ce4506911b12ae087c2c185370ca2096c05c878512b60084154831314212f761c0850706d9297613b8bdd020235cc05c878924e629725eec78904ee104488d89570b0614dc5ee80b904b5493602886d91e5947161d98e3e8f0b03c407c878497bb10443c4911b12ae160c29b821f141a0ce46b9827704b602c407880f917ba1e1605881db0cba196c32b8ad71fda47143c24bdd8cba194432d924d12b6073401082a9062605fc5ee8a5ca2371e242088a0d06720dcc6b982770cae0bec0ed821723da44048038ca104b6440c88d9152a4e71944324899b0c6135ce0ec82769ae335c42c685891ae535c66b8858b1afd49c62d882a8a4db0d3c506926581b20fc252ec27314b9498e06b8068a3db076407880f923d949562808bb4a49b018c4ad498b8922120c4c55249821e1992919cad7229148be250843708fd47b605880b70cba196c32b82fb042e44047f682f3238b47b486351538a6e08f2899c1cf017203f288dc0250555401e0da9006a203035c0a98068a117007c00b81fb1fda01a2832c2b11dd940663c2821ea023194432485cd0c61248e49b827312451e0e56b87829fcf2b5c88d498386360cbc19889829ceb06d49244ca185f6320e10b82f298df09640804bdd8ca2192424c863497ab096c18a823c92d3263c139896894ef178453b4a7f87623ce24c0c32f0636260252ec9f7147b259419b8a4e946b2594517c31f1481288e197831b12cd28465088977063e29fa508c32f063625fa506c4d71ce927de4fb827314170cbc198896c93ef0cbc198899292b71974328865b0c92256a4f9c535074127be54789a184e629224cec5b12089))))) (q (q (q (ReplayFast.packedGroup 6 0x4b740158031006e1c5c378835d077a0e9c2798b9118f22b145858c990336017404b90210052045497352eb89e6120426683bd074e4baa977c4f3077a2d42976c0e10b1a103202ec4ab0952012402e835f18f140561aa901525b94bae66b8b5119322ef466352e989e60ef467152e78072407c1f6809708e6073407a80bea5cb066c5e08b6ea5bb168425384a908414b4604b8028972f4b445cb84a709524b746308037077e0eec1de83a716ae33746778c9d0a622ef4666811108461c6c374835509ce33a296ecce925a22e5c2188ccd25ba1bd438d92dea5c7024404b83f286bb12ac254835ca5c3405496fc4a70952044421152dd89520df41b88b1122ea31fa96dc66722e94b66028835ea5a34b442258c60a5a30efc5ab804507760ef41d38cdd19de327412c819b2099059635c808d0456059433250d384aa434a82ec24d060a097482e52cf805a01ca964c04709f207c2885c4b7221611728b6c61909d2153285ed059099642f2085c10d0216043c8b650c98aa24322963c0a123b94b0e05e859aa343006c8d04fcf9f9e082295fd0e1054d4ae672e8e3f075e393295bc5b70b66197a2d6cff915c116ae2d685ab0cbd4ad680f860f0a7a0c5a959c55325714ab6052819ca55715f420992a58cc2166a94dc4ed0dc2168c4995287a50e26c41388894a52f142c32f5187a30e4a6a943c28304e6222293bc1b7037e02e40f49277027e4562942c539073949ce24f8636a4c319443228596a49f029412d524b890212ca067c0cf160d47fe1649046a3ab01442c484e3042647fa0d5c1ab07c1451e49f8273129525fe088810f1de9250e19089428b070a04137858312fd294e0508cad228e00a24bfc97f0642264a528ca5114a52f062748bc0977300cc5dc5073845a41ca4cec2c31339447e1609202a21f179c88f50cf89e6492a6ebc577219d1c8e30487229acf18149274c278a1e443a385c4ab0e150e1e28083869447075c61349579ace375c1de83c507563712488c91112ae0ef41e28db492af36e41e58f2492233d2479683bf1b7d1e161d58f228a13175c32886490c6209dc12a878520ee19442ac850906fe2d7c488831712ae288c41d513d87920eec6dc506b81ee1662808c03d1399375e6eb83ad077e3da26ebcdcf074e37726b9c3af1bad29be04f847502fd20ee41d8d72939b13cc0f64517939a101428b4a5b84de296a284c509202229a620a81008d0f1c3c343483b84de0a044b58583863e2952284c6510c92475489e906b04aa4044080858303ca401c75183f90ca20c5c284883b14a309bc1408a689447073c51181a2907709bc1408a6f14a2498449245098f0a195c1778509058207a441d4583a022040420890070a5a1e1432b82bb0b0520ee140883b063e1faa835c6490ca241ac8eac5d70c61142632b8508a0d7175c8ea4509a23e0bc4284906aa3ab1944324913d0c6609548088ea3062e401c3c2895723aa35ca2c1c2ff0b060bca936c90d04e6242292bc291210d107e20f84b0a3ab073c51151a98a4a149c75c513d8f0a163a847d08f23c1441602a8794a02309dc8088a4d882a2932860cd4b1a9f0ec46a7505584ba2fe2808c5d7202249ba2c1c5090b0540462eb92970e952fe61088bf89fcf16842d18d409e73006c8d44e938b42172a6b9cca104e624fc18f89a89943271418f894a94a7275c13989ae8bab024c06245cf8ca2192431885d50b9e421251fc57f203e4992506c051009e3a4a3c7c0370f1d255e506841112ad28be0ef80289447067409c9284931710144c54a0b9416257c18e897e942f07640f0856085a7178c16949f393e625f418e895c94170ccc18f8a1893e70ccc18f8a16932b421c92b906c924f249c190833712f9249e54f831f1321237e282926c91ab13bc0e348b787663ce2441cd5901ca370243ec995228121e632e865b0a6e08f44f980990399219614192c8902b1264317476ba53a22022bcd055227a1dac1e683c91ed110ee40a8277116e10ec2ac8d73258e09dc43286510af120563c288b704ee21946b9843b0ab21944961857984aa44d221dc865102a09dc0ec857908764b1a2bcc43b04ee07643c292c2887709dc432843b03b222dc2be87850ca205c489a831503ba19b40e38579257e4a1c49392a1124217146508dc11e820ee47ac4579916e430413b878503b221e4441887d04e20cc413b81d914a6208c2bc487d84ee076443e4883a54a0cc44674879916e43043c2827710ca07643288171062a237c14392d1096e1cec36a922310f20cc43de857911a921e613b81d90f0a1eac2bc88c090cb09dc50588b703b21e1443c8865254249ca43cc27703b221e44418a2f04e2288a517cfe704e228ba441c879116e09dc50585590b320fe40ee88832022421419792b2910709dc45b855903b2233c43ed2d3255632842bc90e910f709c451f487984ee07643c2887b10fa21e243fc02d23a921e643c831f118521ee3c28277141622dc2ac81d90b320fe444192ad256a21fc3d291050af221ea95aca0b04ee22dc2ac859907f21e140ec8883065e4ab613b8785116e15640ec88cb0f5632842bc90e91181220e9568882a56709c43ed52ab84e2204a490c27112413f9e13889648af322dc2bd8579087609dc32b825b1942076c0ee822d1fcd328645b857b0af210ec13b825b03b607741168ca109bd) (ReplayFast.packedGroup 6 0x196c54d8b070b1a0fe42cd85831692040c0748fe31155160e37d8107160e2a6c1fc865b0396192c0dd81c30b3616342c1825902062d240cf80e9030a22022c1ca9b160e163432d864b07f2166c37d86530376070c3db82530c6a0c5c0d08a1103b2160c65047b799b22a6c1e28b488f6b041c0178aa300d62604583804d15360fe432d81cb0c9606ec25684af0b3604142c6821301d623743da87b700e623b433c86830cca1d641c78bb51566324254dccab06f231440838037160e0134273834306aa1b8c5758bbb019e337c54d8c2d042e2bcc648921d23ea2f8c21f8cd895e70ecc1d88b4920ee3362575c37918a212b42578aeb010a0e7c64883b30762023c5a48cd915722f8a575c37918a2041c01b89810686074c3328cc500aa31ca564c1d322092b1607291d49587101450f4ac1895e03dc20b4ab3a3ea3362551c4af009e014466a49818222043c4c04a9b8b4616844c0cc09212a32fa389c40509611c3e2d084268bb313c45ad4595a10608a22c3c90d129604c44dd44f5839e02e40d144e1a10a166a21ed27720c105de0bd817687d700e4968402b805601721cbc2c3062900ae015839725ca19142248433088a456c58d84e10c4e129449343978056129c25484a507f22ab4426893107d62ad42e686050ba61b7c88b839709be1c4c25284a900560fac55a84a7155a24c430281bf13010fae25484a50b2a2ac43098931094e2ab401583f90812238c06c83eb0b0e10f438743eb894a12a4498859515362ac42a385d90c2621342538aad0056128c1cb83eb23da138456284f50b56137a54dc4a509522ac420488e301b2151c30984a7155a00ac1fc926507ea0e5c32891ed09c2335c21e84951636261a2ecc4a509520fe42c0840911c60d94388459592621294254884d094e2ab401583f90afa165419b89870e4605cc52f85d9028606842be83f9036e1c4a2ecc57d0b2a1c8c30985d894bf182426f839708f924c625484a5094e2ab424d898709320cdc55a461182fa184418a459589de165240cc1b50339138649884e08f1b224c20489d689c31384627470f87f20fcc38788190afa28f43c6493187760f0462d4819805613bc27a870f0f1b32641d38c5a8e1f0eac1de8c4282ef05dc014470d87de0fc432891108b0f11dc23c86512229088e0be90cc80571c3c111802b172e12ac25384a9094a0fe44268aad1546161c32886df08521c3423f81bf07e1161e25484a5156624c42558aa30e1e088c1fc83f3036e161a304c6090c1a137a3bbc57d07e51c3e02e84a7094a12a455683970e1e0d3c111802b07f224c45598587036606dc80d86df09be1c4e1b283f48b0f12a425283f90b0e01ac07590bf11c51c4606c83f48e1f088c5cb92e508de1c3425584a918ee330c388837d18aa13b480a92dd00021c3a388ccc30e1a31dc25584a9160a014496e870f95e60d7a386c37106ee2c1462a8cc30dfb00c4377c4ed20291a1e04f83a28b0f19040d78ffc872b151c62d422387f2088c2c38541095212942cc8ab08653010c04b80be84470ca411183948b6b14bc298847684472e5c1118371088610c46388cbd06ba2bcc96e4223972e139425384a9094a12041b8837d089610c455683c322b62a6c11192dd0e2e1bc41ae8aeb16e6103601785ba844712a42528a5f16822ae45ef822304b2289a1cac329072a1c5c378835d10310e565cb92dd0862331a194c329072a2e5c272840d202a4b74018871716161bc41ae837718f110361dd8cc7085e335a1cacb97081a0efc1dd825909ca2d1c2178b41202a4b740188717072a1bc41ae440d972e139401583f9077e0eec1d385b5081a323c343853309ca2f5c377842f19111bce8658b768ddf405496e80370e3e2ddc36790cb1fe62ff2343cac309ca128c2b085650cc2184c343859f0dde4adc8708c890de62ff2377cab90dfa2f5a343c56109561a1c2be857b157249a41208bd68d0f15949528560881b14c42b08565008210322dac4a3166e2b045a385310ac2159433086130c4a1bbc34385b50cbe1ddc58f86fd848203fa2dac59f0b6616d45a08b210de70acc96e85cb0e3a1dd2377c6611582128c2bd865f0a1601741fa809b09320e8a343c34f09bd103604b9021255603021cacb3106ee2b22194c02b18b60ca4596839507f20eb462185310ac21594330859b049a03fa1cac329165a0e5461e835d0de61c4425584a50b1a03a4206439586522cb401584ab094a0ddc57380e70b1a084c20687130d0e30543418b6f16f64b3c0278ba88653096401583f9065215842b28661072a1e3425584a7094a40846b38aa6872b161425584a501860384206870d0dde2ae45e883951886010482643958956129c047852907290ca625584a7094a148c29785310a66310c5e8808f072a1bf4387832925da030a194d2e51ace0ca2972c4a7095212945564329a26a12a42528a9b144e0ca455a4687806612ac252823f04aa2f442c680e9010e0614206868701592ef62698560805713e40154aeb86e22baa40cc37118f100ae0158c55172e00ac97384f318b60f1459684cd0756310c5de8c4b012e4b7438a876d25ca1c5c38784ab094a161c206804110314ba611f80c2a5cf00ac62783c109e6316a015c02b09e60eec270c3bd19ad017625584a9094a2a8a015c3bf25d22e5c26884cd09c2128c97792eb202a)) (q (ReplayFast.packedGroup 6 0x5ac41781f78bc6488c62085ee82d30d041a783510446126c3f087990fbe05a4912914480971cb4240802f069e0d44235884b0446126c3f088370fbe458c2f892230d4a451413284fd021e012c10881f7026e1a5435940d382261f4c43187a7090212cc39d87370d361c943be87fd0fde126c42c80d30fde050c23682af02d620fc4299151104620d414882cd05ea056c92e82130fe9208e23690f319d6121c0ac880b805e200e2728b4c8ffb0d3c1a887fd02c6058442c8223107d1ff63d3848109661cdc069c7d308da129441186750196034c42447a78fa611b4089834b06a2115c09481430fde42ac3d3446d829a214a089c5bf0226218c2368445207621643fe848309651ff639d877d090d11b608988630b7e1fbc222846d090f4504429446d8f021cfc49c87fd063e20fa089c113088a16fc1a78351100611dc243846c9007202c8908487100520de2f087e4901719442fa84a5069a0d3c0ae81bf07ee200c24987bf0fda1f6c3f287e3029a17840d848038b7e11b625983370e761fb43f2877d228106c62bb81b08227044c2df8445091e200c19a846c900f4a843d14803825242041a6834f09661cec3be880307f2201c0df817107e223d48a08836900f0fe4840834d069e06840db83f111ea45045dd480382524204812908110fa1ebc138881688db40ec0948027003a0d3440385f709661ce43b981a50c3e151c060880b1726073c40181a1070a0fec0ae846c822711148c08143066a267481d85bf055e463c0d2834f06a2123c72d8e491c3a094c2d481131c15463e1a5834f100e17dc24284b31c7646747245181889a4604243918ea33b1ce43b983b10c3d463e1a78e49069638ec2df84b30e761ce43be87730762187c31d85f70bde215a8c0c34f06a2088c19083370fc121263de9105109145f640e827310b545e613a87ae906f0c8441b50498b52044a5ddc7af08022102595c0d907ed1af60e1865e8227044c182828f0d7a4122412c1710621204e412881293072eec4c148258196034c3d5910510490bb614882ed05d6193c595516ba5b61b8a8b3c5711041452e3278630a24709c4411511787f6209288ac4830e0944161a6834f2209444624c9082a20f0d341a7905ca20b10449324487891a121c3f750fd83021282866cfb31ede432e1d88f96890f121c42f50bf90b6218443e884e890f121c42c50a19a0a340c2308cfea1070d3c1a891e4891b420c246849310a9420e3f484850fcd418e0a18456a0c306f40da81a0a0bb15f41f7503b82e644827fbd2190f0e04847fb502b82da04e40d0478b8f16452c9114bbb866e2eea4c1cbbb1306460280dc62b0c4a197a80ac271135d40360bc91b299c333841e58b4a992f0f2c1d98c96991b0f241d98c8c965315dc5944ffd937609cc4d2452d8a5a14bc32f4eef866e21ca6dcc99924b5337e445827113491c9e265872699b30ccc4424cd584fe23ea662c2e523dd32fe26691ae997b2204138896a8733036c1cc4cab995616348504cab9ee2162c7c04c9993ba0cdc8a34245847208d429d83148017091412e85271372002c1144c9187aa19b2644c2c9043a45aa639c3bd18e531f62c48ea098e70eac7b34c5fa3d60a3a62cc28104de09fc45d4c53807a0764041492584de2492628c0d901aa0e82620c5a3051d30b62cc8277254a1592609c253154130260c1810d026d2fee32386570b352fce182916704552f8e12e830513c50e661cc83f28e0f18b45ad445b829a40348af441381b215f420983f2880717840a684030ade03341f0870708b52f3e20887108d8b47a48ba46bb979e0f2c77c83cb078a2f3c779837306fe3bbc5628d3a850b1aec3628284958b00b456244718a7211c41d143e981360fa41cf4bcf86f22f3a2c1c25d0b052f7e27485a123563a4a5e7c3c5079a110c7844bbb930645e25cbc25d242d2db6267855c969318cc59bc4ef0ac12cc60e781a08d4b052c3524b2b837a0c5258fc483070a11b6258910708d92c0687e874095e7182c93c47298e520402575c4e70db1258611a809912c12ace5598df51ba20ef46f34ae587860f046e74ab395660efc1e58fba95673e141e28f74954714c41d148b7916e36d46dc83a71b6d22de45b8f25075a3c8a45bc3bf116d11561de8454953713ac27384ed1f91260614982ea8d5f42142cb4583a39a07da15ec6af15022fcc4c08583179e0af462c833d0cba193462985970b120c1452a46af93021abc15e924e93030af462c833d195a31044c082530d5d26061dc8b2a8d5f304c19e82bd18b21abc8318a0516560ee462046af857a31645e78583048a0cf44f186550c9a0c8418289f117e640ec31842bd867a06e40e086af231e2f3c2c1824113c6304c18d8305063e277c5f9894f057a1ede9568a808d5f06e40e0825504b22f3c2c18b2b0d5e2fcc8be912318be2db40ce82b7030a46744b246af96560a2419e81b903820c1482e86bb0d5e304c3db8ba116da06740c289668f6f0a2410e8ae5242e314a3dac33d067e0af4152458398fa0a2222ac3530ef20efc1dd8dec8207160c3da8b01160e2a6c1fc865b0c9612bc2cd858d020602047f18bfb1f95040e08187b719b22a6c2c1902b099a11541d58c9082072a6c583858d0cb6192c1fc859b0b061ed4580803d139a08645dd810315722f8c12e923b13d9040e0dd864b0396) (ReplayFast.packedGroup 6 0x32c96b80cb000e07dc2eb814d004e17843f48163220a211425484dd09a2136c26b881d036217d48be826920fa499a065c00703ee175c0a68027003a1784309834b069a0d4406580e1220a034c87c815b02b204a422b848109661cec392877d22a2457c2f785f10836014427282650702172c1fc87750d02084c1ad40d3829a12a434c869b0e421cec8a8915f096612dc49c84650fc60f6c35040cb83ee009c00e8007029a032c094900f02d6034c3d2416b829a42ac49c40cb8bae0534254834b06a2115c24084b30e761c948af80cb07161ffc1fc834d069e03241ed83f1080e1eb2065c73b0daa1cdc3d2816b0cea032c3ed416b82ba05ac3f0906d244e0a1c91187de87170d2c2eb835108ae1204259873b0e4a454420e841b029a1ffc1a585d706a2115c24084b30e761c948af861307161e5c0a4c053029a17841a0814910fa11a409784e504ca40742e5438b89661cec392915f00a6184c066887d08d209962728bf70e1107de0a68027003a001c88887dd105220ac40987fe804f007400380270f8a07dc4158265080e1eaa132c3f910560d341a79265222d07de0038027093e20ac0a6834b06a221f480785bf2459009e24f834b06a2175c831401d800e00743e6802721061f2c26e84d109b6135c241801309621cec3be832d228249ac2df81f70c6d004e20383fb00261e8a0fbc0070ab21f3c13987c2804f0074003849f065e1efa00ec027055e134400e81ee804f001c19785e1029a0e1c39d826506360cb40fb866108760e2c01390eb1001009e3308027003a181c0b886330c6a11342ac81a5166203021c5c6610fb226f43f043878d361df40ac82b70bdd0996240849f09661fa20fbc1f706960d341c080810f7107de1fc814d000e07dc197814d070e16fc132849f04e61f6a1c3c87d22f909961a5835108ae04a4807917c83ef216c85f82b7201d06ae7f082f282930d2c1a891bb02b216fc34d84570e76492a069c3f9081610040a487ea800f034c0d58811000e20b443187d3065e1fbc0fb831b107e05c427a91230f7907de236848110be12cc39d869b0efa056415b84868357001c069832d105905a68b5874081a70cc400387c5000e233c3cd882b066e05a43ee873b0e7e034c34d87250efa20a42fb8485104e12941a085e1029a4504915915124ba1d340ad85c30b8209920b4c4b3090a0cdc41480d30fb9059e0a681588293441c3f140d3893640ea003c0d3000e1fa40a187e90292059c05c81e91d460dfc5af416790be137426884db09ae0cd493341498f66052413f81d90fe105263d984dd09a2136c26b827924cd034e003833710bd001e0698337000d044e06587b0821b0a441664013a20a1f1a003c0d302260d2c1a880070f7e050c22b848109361f2c2fb80130f8e0fec25887370e06012e5a187c280271f4425284dd09a2136c26b834d069e1f0c3e485e109661cdc3a485690ae20fbc20787ce800f034c089834b06a2001c3f6814308ae120424d885710a212cc39b87030e761a6c2fb814d002618fc2f288330096211c1fd8b1f070a06aa025c4a5220a20843dd80cb0cea05ac41e8291059a0bd43f9815a802712cc2fb8737094a0d341a78013108e1d242b4916707de103c430401389661cdc38183fb16862082003c0d3022612941a5834d069e0d4400386990d361c8439d84b709660fe42408457028620dc24682230e1a1f843f1916307b2457c3f2400781a6044c157834106960d341a78351009605a40a184570902126c259873b0e6e1df439680070bba177c2f0879f1096004c2f985c30292056c0ac802f021a1a3c34986670e8a1ba41c5835522e63d6a086c1372006059c23540138bc21e7c2ef85dd0c7612cc39c87730e6e1cb41a085ed0c3e138c2a281490e8a056c3a78bb4800f12cc39d877d0e4a0d2c1a785f1021a001c00981d303ae1e843cf814d2456457c0ad81370d1e1a4c33386e923ae1d041c28ef11d120b64791410d89661cec3be85ef0b8617042f887370e5a1c941a081f70c7a13f40a4815b02b200bc1329151109611ac233810d0716405c09b4265805e13f408890030d1e199c38a8745084a15cc8eb915e82930d040d4814d0292212c23590b1084a0e2c26441f789661cec3be85ef0e6e1c9439f84a503ee0f3c132815b029a0e1a1e7c4b30e6e12949158387a136212a0fbd15103ee212a132c02f0e7e0444801868f0e2a1c3c0fbc5f70e9905a61a0834b069a0d443cc88370fca05340ad815900d604a40178457090212cc39d87370e4a1df4381915f22a209942f785f10a02014408885c320061a3c1c086670e2a1d1433283f90e121c3c1c980d10ae60f82025c34b06a205a422b848109661cec3be804b21e6056c0a6882e82d304a40a1815902961f7a025c4a5055e0d041a583510daa012c13281690296178c9118ceb228a05642f781d7021e13941088503009e04a4017900308ae1a3c2408fef0a921d1425989b903ee1cdc2ba916282d3012c1328725055e0d041a583510fbe1e740a18457090212cc39c86ff02d2044401781370d1e1a4c34a86670e2a1ba43ba842522be450492e8501175e170c8eb8bdf070e0fec1e742658b4a17042f74169a45620ba025c6d50e4a0abc8a8804b02b2052c417404b894a0d2c1a88129005e115c24084b30e6e1d0c025810d026e1a3c2a481691096))) (q (q (ReplayFast.packedGroup 6 0x754047810704b213cc017856100e6136433c8665021204442168c4c8e3b0be40c3871d06f20ea41be8af68e3b11240838b0705f2061c1d4843106f200bc65d8ca509ca16ea17ec2f9030e0ebc1da87af06f2317217cd1f50f59061e12184af030e1ec46228c9b07760f246438b39082e2b040708af105f22ae45ec42f9960e084c273905520620be20c3c37d05fa0de464381870a662f640ea8523160e01345788371089210c46328c9f020e322c1a284e50b4200bc3a386f10ea219ec1098c3a830f2c1c12184af030e1c7420b837b0f6a162464d47b5839606ec278856104b203f238ec58d190d061e0c3837d15e1067e2788560830f090c08386fb09f20bf40358481039606ec0e1856104b22ce407e819f01ca061c44042fd86f21eba121c65b0c96165c32d864b0b361c7425784ad04860e7417e871d095e12b4121839d07921ed459c47b9809e014417c47b5890210543da471d8cb6192c3dc92070e391ee632d864b0b2d1c763d983b70e3a12043dac1bb03861bec12c8b8c8487090c3d9c65b0c96166a121c6fb04851abe00b909c848712040dd81c30342090a17ec3791889090e26984d90d5e17d436f853105fa14cc5ec8243082a030a121c4810376070c2568b3916ea090c0948187033e26344ae42fd8d5e0edc17e871d86f228c217ec379075e1abc2998bd303aa134c26c86df0bea12b420a91a1085a313423082fd18c6033c12e8a65091e299a17ec347160e013429184e50b421aa438e82fd020d1abe32586ae8f630f1c1da8c448f5f1ebc1e083b5190d1ebe64d83a919691abe26684d90d5d1eb625684af20521eb43d783c1079a2cfa3d7c7ad16a60f0c1bc8cb48f5b1eb462e83cd165d1eb61e383c916a517fe2ff83fb0e5a1cdc92c47ab84e209fc4d747a98b4613a430c85270b961db435c854917e51e9e08884248f4b123c2448a888afb15f4207859a8f47019457147a1891e1c4a3cfc17d21ad1e76050853d04711e6e20883d881bb0374014479984e226b23cbc0b503d11d263c1822f2386137a1b1c09506c515de02880eb1fd6307a142c0970086030427885310aca4aac2b0424b84860a141254361a3820d82213c111084d099e2bb82668bef024c48c44858bee12143a4891a8f2b0aec10b8bc503dd141e2839296800f001c5294783800e4aca1f5c00707d51dce0038a5e8c13001c30446af800e1aba0bbc00702ed138600384e08e9b001c87b4735800e49da386c00721a11b7e00390c88b9f001c2e746d3800e28ba360c00722051af60038a468d43001c8454643800e48ca31fc0070dbd18f600387a88c77001c576403b800e00ea31cc00722b1187e00391488bfb001c54945fb800e431a2fac007212117ce00390848bcb001c31c40c7800e031a2efc0071fd901de00380768053001c01444df800e137a2eec10f0b46288a2e1c2890c2a07322e0c1c10d7911561fc84548b4f181440a450b8a160db22d2c219217915ce0a88980873315fc1cc457182321ed2015c02b16f915a60158c4689fb00ac57a44dd805632ba26dc02b1951135e0158bb289a300ac60044c980563092246c02b17b5121e0158b3c88db00ac659446b80563212233c02b194511960158cb8887b00ac634441d947e1c4220dc5e70f05102e254864287bf075436043db8d7636b21ecc0d907e50f3e24e84f487170534889435b876a357a1acc5d70c6d0d4600390b5016a43da1a7c00708790d3618a83110a762a821a5c0d914350d060cd8269812e4312132c0510a0a083491e41f78b22164c2d541b1836e06fc0d041ad9fce35242d48d7682d73ebc2d48f0e82d3141456440ed8922101c076415d98b24a1a0a4c4ed06a9044e0e7927a81a7178c2f740cb9fbe36ea025c64f0c65009e74d8ddf1ed60ee46e8401387f64452003c0131042004c00382710f75001e009885d000e2082011c359083a1e52003c013000e444442b834d004612dc39b870304e621845c98b43108d008e009834d069e0fe493283fb108d004e0138013000e0d2c1a6804b00460e04427911110960fe425b87370e06032c1fc88411686205a065d10522f2205a011c37f00d6004c025884f004e136c26b84d109ba1f24003911110960d341a780cb108249941f7843b0045032e20284b70e6e1c0c1c290b7035a42a2025c0270026001c888884b0f3e0d041a5834d069e012c1bf91071082120c8aa83fb070a12cc24f8f871ec61cdc3f284470e5a1cd47cc8e470bfa17ec064c4e7175e1404809404b804e004c00391111096012c240849f09661f9439b81630e064aec1fc8415081e1ebc42080cd070a2c7c31e83e080974444425834f0096441c8aa884080970d2c1a6834f081e210424183851f123d946b481691f41009e009884c803b127c22b4013800e44441a6834f003a009c06487c50f961efc06587030f9a201c284801300962cac3e340cb800e44443e5873712721f32064c00706960d440a681f70bae032c06486990e6e034c87d845681a7444424084b310a903260039111004e032c3f381f7029a12a43698721019219d40ae81611072489c8369221106103268af9151000e444406587a1004e1f9c0a6801d0bc212a4309834b10aa032425b873b0e7e1a6c069884307be1d342d390f922ba04a4095814881a74414089881a819303241a6834f07f20f6c1f888428197) (ReplayFast.packedGroup 6 0x41a2bfc1bf204e3f742bf83f48cbf094c906465b8616041a329c3fd1585192e27690a68c87084c2818c34851b0ad414646158dc240fc0a44603813a041a2fec2f50c8517961d0839f0a7211ea026c04d0f4516ae0268a008a0f013428341f7809a07da2cec04d257d160e026859c8aef01346dc452d809a14b2262c04d203512be0268cc4895b01344b044a3809a266222dc04d256d116602685aa889f01347e74439809a272a212c04d17550f7602690e087af013489b411f809a047a1d2c04d0bf90e160268a96850b01347fa41eb809a180a0e6c04d20dd06ee02685e4830f01347e6415b809a197a083c04d0399040e6b48d5b079233fa067c04d256e1cf2064c097050a4782029c04d031e1672026c107037601341058053077a0efc1d380c9193641dc59c40c98376014c1df83bd23ea2e7c5a9404d837600dc0268b0709ce0d52026c6e50ea2014c0dd8b07009a139c57740538376032458384e706ee0dfc635806b03d6061c08184a3088e2dfc01b80cf088a10bc1aa8cbb194a1b8c37686e90b42044433387150d2e1d9c212870f026e3a4c22c816302b61a6439686752166014c1ee870883771c74064837f0f6603241bb8c3f189206ec62283d7095e0e141d28aa8870b31240648377187e06ec62283d70f660e141d68b2f095e101c20288dd010241da1d2c58d160d0e1662481bb188a0eac62e41bb989247d45cf8c5d078a2cba067c1eb030e040c8518ca50872425465d84c5180503260648187085e040a064c0c91852061c08184ad03d61f0c0648c390b42110c60b84ed088e1ef40a486e90ece172c30987c916d503260c38103088a033c08382170c2a06ec58384e7006e01341d28b130376033c58384e7042e18541058107006e01341d28187020610bc57d85a10222139c01b804d074a07ac1aa80c920fe1e3c371871508b61e9a0ddc71d0375070e57984de8377033c583804d042e1854083820b0df6194c0e184ad095e1ef457487b903760b2415d81d917ea0c54087838523e6311422790d517a5113e1a381d3011e160a1c2cc63160e196c329864b0b2e31743da8631231906ee067865b042e185458381eb0c9606ec8c185970f6a292c12e8bd30397094c55084cd208106ee57481cb03d606ec25684af01fa2cbc3e680e523e6232446283851889033e2bb87af089e041c58386fb03d606ec0e182c923fe033c0ce8b2f0f8e2ba22bbc7af089e1e5437d85768f9b2ba45978b0703d6196c0e5864b037603f42cb87b501ca23322bbc1870206110c217857718c51ebe2278795020e2c1c37d81870206194c325804108861a143de8c5d0c62318c271861903d6061c08184ad094206042178b4d1899113e3ca8107160e07ac0c381030ca6192c25684af006e113c02086850c6210bc81484a103021ebc09b86930dd21d0458683b115e11ebe08781110f5e0ec466447cb84a6410a3e4c1110dda1a5c87e81368f8f08440c289408f7f1d445da4795820e2c1c37d8187020612b425791f320ee110c3de8a310f2a10bc3df87410dda1a5c25784ad23e607ac0c2813702220ecc64547bf87662bc23cac1bb0386067458387bd146206140f58187020612b42508445085e184c631880318991a161649168889f0c040dd86fb0386067416481cb01fa113a2bbcb71165e31745dc8c4c898b13b43df444f830e040c32984ad237e057483e84a0874b083c3e842fd842615da064c05503a604440268345095a12bc5d780c90dc630d429187150cca109c0428393074a2bc20f5c7c9030e040c3e581eb0872425460841eb8f961f343e48187020607ac6088c8915be2c1c06782fd089e2fd217ec211009a1bec3e48b67005e1f4a0f5c1eb0f960abc0c38103095a12bc583810705fa029426287952592096c8f9844f193e1a145894795820e00cc2628b070f86333c5f68b1318c60d2408881d5010e1ee48118740898b1f34157821d1912411c8fc8c63079633c217ec7cb0f9a0abc25784c5043a3224823905923f22d642668cf120420bf2262c653038607ac18b87cb098a1c760c3844302051316583804d0f9a0abc3e18ccf16b22fb45898c63069201048c187410f2a33c43718bc91fde10fc10881f90b3e0b3c15341eb8f961f3437d82af0376070c3e7819d160e041c02684c5191213dc06781eb04161c74565802f0f8e2cbc3e9c4e70fa330d43a0471d83961f340dd8c890f9e03f490e871d15e2061c08183b3089e2ba238ec107030a196c325824d01ca21dc43a827304aa165c44041eb8cb6072c32581bb03d609542cb80fd02b913163e7921d04421f3415784c516b21a14589821d208e47e438e4685830a00cc0448ccf02220d243e682af0f721f4410b8bc903a6093434247d1a08e0ecc63147cf80820abc12981f1099a304a3e6c7c318721f2e15b81068f930ac415987c30df62e623e3c187089e040a3e2c01722391f0e0c3844502051efe15a90968f7b1ef401b803115a11ef65b8802f15d11eee10689b68f6b162462e47b191f24a247e5915d25051ebe2568bff23f6322a3d6c2b525350bf617e8c628e8f0dcc288471d98c633c417ec3b1193d0be60a6900e848713642678560830f0be412184810ca6192c257818707520edc1d782fd0e3a31245188417158203845748373187e01443a38bd30a66095c5a485628e8f2c1c1098347095a)) (q (ReplayFast.packedGroup 6 0x77c10e80bd047e073c4048665082a39d448b81050f8e2cc406b8639024e10dc10e90008ccb02f42e482c7043a1994127837908861a6648b8b308ccb019c11f80bd058e077c10e85630cca06f43a6891706e6498a332c49f1661170e2f584c48433041c2e182bd17ca086456c45c9847e0aec16381e1043a02f413682ed1fc61f3c8ef823285db3a8c0f4426d812a104c0b882348467019c13641c38466070a127c0670482093c7368ee51a6e086476640bd847e0bb405e85c9007a07c427988070fcd172605e823f05da4b2403385c9018609b22eac66d12ad172611f92c900ce13cc8c1842583e20064869827d848209346c98da719ea08646d140bd847e0bb496480670102087c2128789017a09b6127824d1a1237c46ce8dcf043309f413687de817b08fc02085d5018a3ce405e80f9047e41042668aa1099e0904127821917ce0aa416d84a2817b08fc02092c92082031455580bd099612f61c092e306d91096040823f05da13cc8c181f102023a8c00d841504861584299852f062e0aac10c42ed80ce0bb4212821f010212f43f3442585da10943c484bd8b9e1faa212cfe3047e087415d82c9058e0bb40ef82af0cca0864070820b00ce08fc3ce8413047e093c1268df11a12363c6fa8ddd1b623674281804f005e043c27285a3068e01cc34c8679010a1722209c095069a08d2176c413084a1cbc0338413043e01ec04081e1047e472429990d3046e494c04e82ed0f9e1e9c3e9442580ce104c10f808125d1104e21281df03c2019c11f82bb043a1f3c209866509791d6604f91e08d07421c33586aa8ccb17547514413847e019c0f0842505761f3c10e8413097b161411f8241049a1fac2a780c3185a369c6c98cf50fbe0de46d14413884a08fc13b84150b36077c10e8101209a104c33080e100ce078415d87cf06220b2416385850416090483c848d018a2aac3558cc1010a148c80087e503a6204c0858d291a6a34bc4088d388217074c027802f00e619e4341875902163b4c75783472491042e7f7802f009e074c28189b9173a147c13084bd02161992409c1d31c1a37fc7088e051023140c2d184e5068e2a723f2ce6b1a3637dc737802f09ca0dc49048e668f9f14cc86990d5013a41b42b2442580ce10943f3821e884b3f8c212821d05763a8c50b85330431109611f81df05762ae42ea821884f717ac2964219847e0c4413d8a0a80cf019c11f91bf0432085c3f287cf047e085c0338cb704321cbc2798424900f1fac401c66104ee165a3e7c219047e13cc0f8801921a6085c39745cf8cc2173c2cb4425a1a614cc11b801f013a15943e7854f21a608dc00f809d084a489c28682088fd709e43f547f581d636923f2c24f049a36fa397c241049a368210cc067047e46fc10c82170082019c11f8ac70e5d08663fa83790432085c03387f506e62ae412087e4900334bc69983af1a591ff60f9828907ba0b9c29684de8fcb3afc75b8d2b0fca3ad23fac23f00ce010455c91270fea090410b84431d763ae41d48ebc8feb08fc0208067018213cc65b8c2d0732086492347f1894218248bf474b804a0552033c0670e961fc4127824d082a446410b8dbe8fe31d2c0338415049a090411f84f30ac214cc88c82171b411d2e03387c300ce03e40f98289047e085c3f887f50e9606f40b884ad0e5d1d2e02081f3051208fc33a874a8feb010411f8aab0e951fc60338415042e03e40788041047e13cc12185630ac2460c55c84d30a5e349c3f880af0fe6063c3a6816d03f60ab42eb82cc8fe707cc14481070bbe113a3f8c23f1572010427985610a5e349c26991830ac60fe40f98289155603144f982090946051c17282e9241614b431392928f9b3b3c76a83af1dc5143e6ab924d1e6d019e28785990fce143c11f8067207a085c397823f0202010448b8e7503e60a2404a87cd08720312033c1010082143c11f8381184e019c10b874b8f9a1cba0e1c1e10385143e12081f3051208fc27988050102085c08089170082460c55c850f04ee166c32386450cc20c5c3a587c70aca14c43f880af039e17f422747f193e648bc23e898d1d791d2e8c1804101020e048cd85fd25c64232287c23f09e62014040810123062ae410b89171cea09040f982890a1e158c833874b015e073c21c849f20561b4a3a5c4f30ac214bc29889f3088611f475d898b1d79143e11f84f3100a0204080874b2306085c73a83812336143c88784df0a620f6484647ef836e06823f6c1990326041a3f5c33519b11f4e0e8810684fb1f7c13e8bf887c713bc1f141f789de15942aa866103ee18843e942a38546137a3f4c04301811f9e7f1808122311f7e0278503042600c427387de8fcb08fc65b8585237e082c27387e396022b823f0c25d23a11f7e356851f04d63faa3e1c23f0f8646fa3eec04f0a0630623e6caa1012a134c3e682348fb7073410447d9894603023e9c1cd09bd1f3e32880bd0be6497c4ad47cd805208240ba829d06991f2608c80288f8f132c2698c2c8f87105488c47bd9f6216247d947b9a50227fa3dac29d046600a23d9c17708f51ebe117853e8f4f04740aa47a38c3a186c7dd479584de22e23c7c3dd05511cf6304847c8e3b1e1c82d91fa8e1305e437dc17500511b8621c8aaa8d5707840ec85648d33075c00a86730d561b34291828f060608da33ac06300be) (q (ReplayFast.packedGroup 6 0x3d1205ecf21017a39e218cc84f12b20f0c6da40b58f1202d412c8414845b08b418c4415907a02d4526841492930ec479d42a385460c5a4a1cf511e520ef47a249198242041a14cc299062510563c489431292258405a8257082a24624b1c17510112466535891892c302d483580f704ae29ac1898317024201e42fd49559aa6084c7a7494992861e2405a8255082a29ac5af831692871e2405a825914d21e244a191f8928f352c1e58d569287250c49c8949128d250e4aa80b49273250c49c4959909e3ca24aac415069d1dee4aa877b065e29f24aac77b12f925261378337251d251e1378967064225b24a1c337063e271a49cc9431299246648b831691bf2a441908a7c849709741254103876e040a46ec6090b79210e2e985f2854708bc1518314908332b4579907a884b05dc01484a1084920d62f98834905b0f2c1d98d6a87cf45fc25041e384b60f9c2bc40ff891e12448c540fb91ba414c41640b5816a105403380fe817b097446f40b5882a078c2cc8bfb01f607cc14480b5017a02040fe81fb1cea040480c918305260a44499893c817b02f42cc41e381f616640f9828903c6020473a8101122e3304370820883c7330410140fb8f12105405a928b017b29ac05e806713460cc44cb8c7b039e050c0f191351572427a079c0fb01e6041a05ac41501691ca633081f30512210a05ac067016a03fe33080fe816b02d4394830104361e240808a6b1fae2ae418987c180ce3032394c729016a086c73a891702021e2417a81f30512466c1c0844319821b8448c87c08e5302f40338c7b039e02d48498cc10b310d2e6b38a2c816b24e4420834b127202d439480bd00ce0bd463d40b5927202d4394c4150e5125060338d25134502d649c834b082a073c0808e7517f6041405a82f3052618e21a5c9390696210620a81010b3221048c1434b882a24e408089170b3229ac55c834b039e0c5c49ec067127a258c18f8a1c927b0cdc19089548697166449c810104d639d448b834b020a128c06b82ff23060aec36982c7024e16640808917008233040628b31086e400249cc415127221040408300927324e40408301017a019c4d18a6b066e078c948893c9273020417f46358cc218d22d7c5af024d24de04f839e926702bc05a8028923f27f44678eab1225053e033814e817b105410580bc81ff03fc2cd4915923e0c8448a492d92b20cdc5154919839e050c1a841cd8512073247ac4e50fb923767b790531b952236217812690eb05dc23c4863837a028c2ef4335865a0cd44bd4861890612444a3435186a2068242fc291069921462478850863b0c74199896e90bb0c5c0ba878f0625216e19f85df0052041c09082f290b305dc3434857874e376a42ac3c307520eec6e2485393a2122c4a44851892a2522427d13d1e8a0efc6dd484d867a041a425c2f105e60aec18048498bbe0bfa3eec2110fb9211e29d823682d30d140b44845846a1d2c256484383fa153c2aa80c7100d210633085090b3520fe31c8c1c907b02045344839918e17144744827904e2a3a41bc6bd05e5116e22c845a906b14fc26f483388521282418c52d0ac117de01f85f6905f39947e38fc11f5220bc78f48298c9e20a2417c10f192a16a462f482d874e3762415c11f085920a629f86bc904f24dc098898e904719842cb48218946031240ec459225d1d2e00f874a902320443c740fd8372072407e481b8b8a21f240bc019099a07c240ac4592089204e40484a302fd204617382dd043d113e0e6844e901b17942bc480981f203c408348078d7a056a3f2c7e509411fae79c89e68fcf416c3f2c42f04451f7e09380288fa714bc30584de8f9f1b54467892d228a29e22ffc48f0bfd116e22d84568f8f010456347c3a38a39323a3cd891b1e0ec46c546d989e6478a35ec5e90bce137a332c17708f9180620286008a7314e40ad4601880e467a2e4c4cd0475123629984de884b047c22b427d90da231c8ae88ca84f73fec8a64279911a224c8a6889684d706e40e48104849f193432e8596849b2a6c36c4241926604da10cc6bd062d070e01884e72411042e2b2860109bd019e033823f223246fc3e180bd900a13cc2cc4067817a042c033823f043e00f43f381f109e623ba05ec0670216087c1bf80bd0216019c10f80811fc6093412081df00f61d3410c823f0b3209dc2cd83770c8e14446d090d303864352119c49f0ac50866033810b043e020410c88ef1fc50866033810b043e0df40858067043e020411f81df1572449c120837f1d723ad41d38eba8217019c11f821d02164b2410c823309e6109210cc23f02164b2410e904123061334550824e8217087405e82c70b92042c0d2844300ce09f2085c23f0b92077c10e80bd0cca3f8c10c810b02de030210cd1df049d042e10c82c7017a042c22181a0821708fc33287e900ce17240ef91271fc6203415d82c9058e078410e80bd041606641bc8241010a161411f827725c630b4246852304d6204c13c810b1a6634bc1d48d3084d71f94734826b14b10866033823f0b92199417a81df043a090406091a1003e024413d815504311cbe29684c50ac909ee033823f04ee199410e82c91fc6077c06082f503c202f40dc819904f6153c3308c2d0c66193c25ec747018d09ee11f8cc10aca136425e859304f512f600f823f04ee12f2332c2bb058e) (ReplayFast.packedGroup 6 0x16148b28ae90cb22b8c11f8ac306e609943f08d4b017a36d23f0c4e715da34746a687e11a552bb62738aed01ca36545338da095db00c427381c30fba39ea132cd551d0236f479a8ebf01ca0992561c70d04aa2b8a32cd165043e02d45359051063222dc298865900ce221c2ac825511320c5c5614ae9843e41dc3864ae3843e25f2568c89915870c84447470d843e02d43868ac304b646fa386c21f0b32103c8b09165016a1614020850b15c6025c814870d017e47c4813849b0bca2e6c5688ae91dd63a0c760830504ba26a2574c3c71e562ba46a54ad195a239fc12e8ebc95c72b8c7aa8f2d1d06355c7608a3114cd2b8e8608ae31e562ba673c8eb515cb138c5334ae394620ec479e8e7d1d72299e12e86ac928f3bbc44c40bd81ca299c05e491b928e33e2125c0e50495218e0e288628e431c8448d4adf8136041a22cc3dd08b20b32568cf291e9e354c73f84e70d592a5e54b8acb95960f241e58f50959736fc1e38dba958724447ed840f0cd9211e89a91f125091e9e83391f1126d05ee3d384a10fca05ec11a47a78fca211c1f3465b8f4e196a554c2b3056e384a4a1c2b7128525265618aa9078e2522564c64f0a212b0e7968f51075e3cfa560c42b16350a5e8398313052e0c5c01481bd037e01a22e9c5cd0ba6137a554cf29076a3c8a54ec1d1094602fa54bcf2d1e520f346da4a85950a219a549c22f09bd2a16138890894ff29a42ef4a7984e226ca534c097046214fa3c4c4eb0f120d52533cd4b041a39e24a1c61916991e164a18f2d0f0a3c9200fc021003d299608e82a885e31af41784a61816a030a52fd0d909bd05fe0ad85070bd5007e00f817f0ce9296e1ea92369463139c2758f54945f00c401b8d0e945704741564a218c7e1e6a427c11d05550c6618c884f1e4920ae31f83ee8ef3128441584568df7481437d83108ec7187458c44558ef211543b1483588124b3240cc51110691d8e5728f7d078a372a07dc0fb0ec62064518443f887e3b724dcc40507fa2a12492c02514b6041a2e8c5d1146d215e1df8856923324646e581891b1124660c581851c7520a631386210ba920661e48d728a4306f440c44258a62196203cc17708fd001e1be800680b3195c4144007945601644dc8007017202d41a7832f12d501660038a2b00f201644dc813d0bf501660038a2b01de03d403c80f7014a016441885fb20ee10542128a810239109622282cc80b3016417f4215806e429202cca2b000e26e405880b9123203bc07a807900720cfc42485fb020e148408f811d02ea32240f38253016a25ac1bb80f7083a24dc19f80ef01ea0abc01c806b14a2124421282150a1207cc41480588d6f49b41408924842b019c5288a2f09621cec51086b7042a328465585892561085610a858914be44ec4924a5f84de2982510cf9b1e1a3eb48248eda87f70fec5104919a0ee001a418c0b50b1d047608e89188f8720c42b145398c363f0a1a7c5391ff9032e7ef80cb069e0ebc6db47478e8e1f0c1dc83cb1c6d296e17981792431294e29a839c937b49c42d8884d8242047442682a6800f0dfc1be800723f20c044884539850226f229ac5350a71292e65f91ec948f3e741d98de69463371c1db8f628f1b1e342038405112926f61378a4a92cf3dc45188f9892b32a3c1fd8a8690f30fc41f781b7038a21e2003c37d000d201e59283cb18650d3e7ef8db4800f0dfc4038a2b00f20ddc1a7803d12ce2d7c2c7800704b5201e523834f86fe0d3a2eac33f100d0d3e2ea896709e640440ae834f12d626f41bb8711116e2d6c8f98a5109222562526cde1030a394a4acc49912b1001e33687110ca2001a523c37f12ad28c61d98de2942f184496348418cda096a2eac37f12ce0bfc15d815d058e32241bb8b5f142e255c2c7825b108217542c08710942f0ddc4b3815d16be404427989bd0e2229440f4896b09220cfc5178a31142e28fe2a986bd144525ae4b58281228d285e6f08f6f1ca63ed450b8f08946315745ad80ff09a61fc43b14a2f94a2145c14083fb14b528ae4b3815c92f725ec6cd83b31d2d288e28484c4943b028412d484183ce2102500ca011959286e96386111959285e0c2860a9403184490d49cb8642270a487c90b0642243a4e3c273136926f62848a3c9373259c2c749b7850233524ccc63f07e925ae8a3826f12d520c627786271061265e0e684de931f132c5de498189b22db24b3c37f12cd1f1e16c83dd0be51eee38a91848f530a441894615809e1eea2fcc2b30f5103ee1fc80fa863b17e4196831c8c1700dc30a42998c160a62285c2530f8d0196032850a839b07cc0e6416583aa0592363c0670d8d09960338264895f0cfc25746ad84221ab24b3c96712fb02d48df497b9d163a241d68d9692cf4b144b345f38aae1b7c2f9851092df0c142ee496d81fe249a4b3c0b512ce2fec17f8791007a41d4424884a92cf0df42cc8551016a1e448fc8c53170e0e8445b479180321e424a1c943077a29fa4a1cf3f074e3d22151c02902ea0a8a20ac415128516be2d885ae80b3016442d496192c20cc419b897490ab177c177476381f63e5c6f083b31edd03ee42a80fa8d871d8c2a642678d861c0c13390e504420e0c29f4415882a0eec1e08f2c92c326441978a90907b44042fd473d88fe10dc39e4789a012153205ec0bd1d6910567a48f25078e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14e0e080528c8700c4321400b841e002a431cbc714ed12562488494908f19b442347a78cda1e9a1e7c173079d17e612485f890270cb4748423d8a7a08f2408c49b158114de29b925280470d2401147d38c8e204239ec0f910251216253848486c30d141b045dd8c121cf21a8c1cf06a1014e0d980528adb0ad42ee456b8ad615b43a2429b90560fc414d80da85e3218c17843358fa644d20c5c18b0312361a199ca0306660cd2526c019247105060a0813b005128f65cd8a4c82db06840b6817308590cce1998a0281d303ac0748d0493830be44e0495d823201f458082a48f632dac10f479f837e1a82351c48b12b91a1e299899521a90aa6343874b1545048615482a70242419a343c68715be2a8a204c409080a101c45544099152102451944c5996e28f426291870abb0cc443241bb83e60a240dd42078cea081a262c4c504b215741fc83fd16ce112c09d815d087604a40a087b106ee0fd22aec4c504b22d9c0948b48898b05742ae81d90d460cfc3cf81dd04b2076c55b843b13ee154c35e84c5178a0df41bc83710862087c93a81fd07fa2d7c3c182a107e92f16941928911f23f2c22b841909860fe418c4ab783b609540ee84471962413c21a9129022e07f41888bc51305262e35e84df0c7e07f41b2851091a71f4c18b479f83b2461a351c1d90aba461c7e588f911a64a244fb90e90d461cec2598481131610143cf8a10875b393c1d68d90892b125455b4bd3865e22122c0c3650b020fba0b7c16f01452f2619f82dd0a5925ce241849112e52ef6012812708560e8a0ffc2990df607fc26f4bbb81b618fc1f9495b87de0fc402f895a92a70de4089455d82ba2ef408984f1042e4abc17a804704b2095410e89530bb21574431844306e206944c190d90cd606cc0df817905ba01a442d46d79fa200a222ec5e1029a1b5c22e495389e2154c35e844306f20dc42188953177614443c182a107ea0ff48c38fcb250623e45a482b710f929ee1b885108e571cac53d47db83e60a243ed483586de20d420b47e18fc2379a5e2c04b16bd2ef622581129777012c2888b5e89ab471c26a91d281bb0374202840711f50fd606d83f497673f2c944913f11a52ebe19e82a4936f05dc23f4977936e25da089c113175708740034a77a1120faa040c081000d141e313850692c70cf44b1493b9276260a4dbc27312c9178e2f18a7684eb26dc4da89dd04ea2262432c86525312e7e6bc820d1d492e76350885a956f122c55b427d84fa233a43cc29f0e41037e656887880c3018406f4b9b8312062c6c642a3995a02841514b9987ea15fc3f74a7d855e0bea53ace071c32391c8248e50948f130c89c492b94ea24ac8a68a7c8fa3140c52384ed1732182c01b87d11a7d2e666c683b31c8d2e4e4488899112e206c4494b8d9bc203946b74b7f803207ba460c8c110da453446546438c861d024fbc9f7230d2df621d815a907f3a8c41f81e896eb1f944c1411384aa044a5b8c0b3017600a23b5c76b184d2db60f98289027606ea089c2590225279e0df81b30ef124ee01f89e71962045c188455b93ce4aa408a81171011044e2ad8ea302260aec18882c703b20bb441d411382262d4c08986210c4e154c2798b6c822724ec2ad8ea3022613cc2ae90d9130524ee2ad8ea3200e419c49d8b7094bb29745084b718aa613cc17d86bd0602085c179878708ae18943158b6c9277156c751811309e6401c2238b7b223e012c49d4b6d85f60c0421d85d496d7466c1c046018c02386415b8f0e8c030ac41598e5887fb18041fe4b5f8f06031c2de455b8ab628f60ec815c8ed70bd48cd4721a3622bea2adc55b09e615745ad8a3d0a5e2d7c3b581a5167e44d424088df10520e041ab928911f24a0c390915e905344b420b476b957e198c17d815b05ba0c4c4c1455b8ab6154c3b5862710520bec1c0833f0a0d1dae2a9855b16be2d9c8c38fcb02ba4a2417d843b11f21ec419f86bd2506131409884570832130c203876a96cf127c0d24b5f82521ec25acd11f209e045417948d591aa20da5a9c2c914952d267e5928905f24a0a41bccbf106e0bea59fc1bf036e067241fc13b028220fa59ed1f123620e8a59cd04b225d2cbe16d82dd061e17040834abf867a260a497c31b066224ba41ac0db07ed0ff641a88db07fa467a06ec8f708122afa06dc0db01b92cae2028a10905317342eb841710520bea429c86110a52ca632485108097191c0254b25a11e47ca58fc1cd0f052c6678283b31b652c4e0cb8191020d1b162d086c4947f0cfc2ad8a3e961b3d9c1d68dcc960f031c3194b018b7244d2187c107061e213a57dc5df05e52bde0c28dea95eb401458d48df91be2a7e198831b153d272e4e589d895231e945484a6f82e611e2532c51b229d048e0918a6e90bb217415383390b39217618b885d037e0ce453248298c7e20a2283c5cd0c42141c3c1484d9d8a3bcc7b190491ed91a1e2988686861b2134154423d81420c3411e4af387660f2c7d247a98c1e1ea2509ca250642284a578c1950fb12bbe0cc81930aed11fe304847e95db09c44da47e7a3e219b43f34ae98ab225f2571c8a9014e2572549c0cd16510e161c28a930e192b0e53c889694bf031c31847e181ca35d204cc04d020e026401446038132180a386c38514bd19667a58dc1077e3cba132cf531eb2186c7a840bd8e1a) (ReplayFast.packedGroup 6 0x21a207dc3f509c2164c1c0864700fe03ec17d8b23198213cc10b8565091a07c4298801700360db43bb81bf038a0bcc86c82aa81f701fc2f984e10b261914157807f164633041fa820b059213cc35581df042e0aec24686830a6205bc22b80fb0186468485c842c82df019c1c0842f133e0ae41b38399018205ba15cc06706da1abc19a82b912f629d442687d10552154a270c07f1646170496184e08da3019c8e546598a6246441d045c187ea01fc2f985c08c87030c01f8af08be713cc90745c18b820bec0338b23198213cc2b2848d0a5e2f241898c0c8b8317cc6608b2305ea17ac2c886ab0a5e14c429685c108fa06e415e81a1191a030c12b8b448be711146608b2305ea17ac2c885f28c13453445445f389e60aec355872f0a5e14c40e08289057a0f9c0c085f319ce0aa458745f3851217cc1548add0c162b322f9cc0b0c162e222d2c5e508f1160653586328aa70614680417f8a5e05fa24ac07f0ac50fd603f91be866b215c4b342f1866a2a42081c37906e20fc203fc5f303b201fc081825504b2076c24a86090b4a01ec03585530ab20ddc1bf862d09de174c22685cd08660bc40908bb307ea16041fe46099406087a24ac07f0206156424a45f3820615640ae41038be601fc0818a4a82df26dc250852102de0b0a2f9c1d9020605722a8c64716511256224811284f32bb444c410380fe112403f844d088a040c13c42c38e9a1f7a13cc25504b22ce40d289828207076413c8007017a07cc144800700fe111413c855109de0954161907703ca4a7c24a861103fe040a24ac007127225b44aa42a989ce190a13cc07f089a09e403f82a9092a29ac22284ef038e085c46a81bd20c20c544c1449584f201fc2c985910929155e47888bf1686238224ad17b10390cd63d2848315190aa613c8300835721440d5894c84f30b2403f4257892a26344c8848913110746224838080ff01fc2ac84c480ff13140e8807f0aa21aac00341d180fe13142a886ab04aa155c19a91f1067a41dc17f8103226a4a7c535844307f202f40f981d1150a09e480a8a79229a09c44d341d184fe09bc45c886b1166453445e410385fe074425082a90206251c4298fe4820712844aa8257120641440378379020633e22abc07f03ca095426285510aae1af419a829103fe1c8204fc47b0f6611dc04f8b87074103fe07f827f0f290cd603f84c50aa21aac169827f066a09bc45f4335864209bc45a42d395a209c44da8271064226a212bc6d111d6122447b41c382b6144430441ab8922276203fc07f000e0c040d592a70386096482841c3898a06ac03f83010aae0de412c898304aa07bc8f8801909422a8c06541ab80fe13140d582590602070c221844b0349070e00380bd0632111c24d8c2705a506ae12c83f900fe06ac8fe81a483570c04003844703561b7c13f8cde835706ac5c9826f066222fa0d5c88b04de22c203fc4c503560dfc5fd837700fe070c12b821b05f617cc43c898284af070c26281ab06fe29ac19a82572546024c18b8982866b070c0d5837f06fa0c64250825523e2260a0e1c1ab043a070a15cc27114b1070e0d5807b06fe0df415c81c3035601ec1be837f098a0ae41bb849b04b20b4e59f88b7120e47ca15cc447028202cc18c41ab83560de4218844305724a9c12c80e9130625848ad898c857306ac221844b038709640d241ab835613142a8855703b609540e18abf0572085c17d86bd05a629ac4c191f110f2279c18b42d38aae154435e85930b220dcc16985110be620cc22d42b98386096412a84c50416161415c837320a24a9a15cc98312c247c4250898d15bd070e12c8255035613142a885570a42069424081c3042e0bec35e82f3050e0b4c535913510720ae446f8407066a0adc3f043359a2603946c642b98572237c464865885a70cfc2c9859106e61f1a0e1c4c504aa06ac12c820b0b0a087c0f983350f62466c1fc82d303861b7e44182b71a1e03946c341c38386196619882b711ee23a443e88fc838738bc7138d0f03863892169c1a50902233c4608659050e0b4c25892d285a71cec36a82d310f5196653b8825064224aa19ac4c5043e09540d58259034a126c240852103b615442ab86bd03fa0bbc36f8335050e106c0b7839d081e41449608659056e0ae2419c4a1106623720bbc4a102ee1fc241cd2c104fb09c453b8321148106ae262898b035629ac5fd8255042e096421a844702520bec5ac8fe1226a2c6c179828704fa20e454f892f01d2231624784831576457455740e981d22e3241cc2b9153e1b46247848311e10ae654f892f09661cec34d86d102b20ae40a6883911cd09f613e88df156e23145c641ab898a262c10b84470b2616441b982fb04b215442ab833f0d7a2d643e381aa9317096412a8447098a155c56083190b0a164c2c8898a9583413c88f81170622260a4c5c21f088e04a41058ac113162572560c37307f220945608adf1602220c1598ee9079236aa580c92f153e0cc417c88e895bf354c7998f291e9e3f940e14ac184fa29dc7f2861b11052ade3d28a7784e2293a4c5c1fd0ff9232620392bc918b101c96047059162232446187051189249e24d929e90b3249c20391bc90af215c58643f5964a216431f83f5133207145de46d7853a1b5a0b7cb3f02dd0bc6178898b1649280e2e686210c4e2c7a370c6e10d5d)) (q (ReplayFast.packedGroup 6 0x19ac0f386fb03fe01a204fc8950a8e226202dcc7d1d3d004e02d84fb088e004c33092610c5d004e27d8599013e016c0098571081e10d422380ff09f60bec16d86430232437c88f84cd15ea0e742bc409f89f6498402d801302320dfc20783f9086a111c09480ff223e2bd404f8253226a093c46f82f1118a24ba04fc25b258e15e2009c37f081e055402d8435088e03fc0b482fb09f6437c10b8045099a49848b08b5905e6027c5f882371fc2407c009416986e6016c21a844701fe13ec93091610b7a077431d82fb03b6085c5ac851105e6137c53f8fe082ab03fc180405b82aa03fc17d8169081e13ec930826704fa030c0bb866100b505de1fc9029234205dc22b871d085a13645f887c082ef1abc061833f0902064c57782db069a05da13ec4fb02d2200c13384fb01fe05a420783f904fa0ccc42386d105171d1c15b802684fb260c0d2848102ef204c0bb426789f649840b4827d04ce030c24d90b9012e0104060427d8cc2169a133c40f0fce03fc4c1849b034908c602081ee82d313ec930907d09f603fc0b4830122c2498417d837306fe103c1fc8231016602ec2ef826708ae09f48fd8c8284fb05cc40880290fde1a82133c49b0902094c89a824f91be05dc25887370e060cc418d855704e2295a118c4fb01fe05a48b0837306fe103c1fc81a50902126c420830105f6148459f825b042e1a840ed82f30d821d1c01382b702ef09f4382416989f6498483e816902ee13ec07f816924c208c422b871d1306094c189423196ea05de04b816f808202fa0b4c4fb24c241f427d80ff0602458493082fb067e2df427d80ff24c20dcc1bf840f02d2096c336857882d30c0417d825b042e19b40ee81db0aa20f9c3cf817681ff03fc0aac4fb0b31053e3188ac914bd03fe15d837f081e03fc27d85cf049e49840a780c300824684357850b0182209404b91bf05ea085c0aa84e10cca004e0338013051608c42418489146d053e07f814f05ea46fa0a7c4fb24c2173c15d82c706e60dfc20783f901fe161417f820b03c2085c0b48a1b00ce0c4c48a8267083210bc1b3929f0aa6053c50982d302dd053e4968a47029d099e2e7858508ae099c49382df8026284c14582d384e227c44f585ff13c50a2e13889e884cf120448a84a108be05be2a98a09125a053c2f0900f246a130c43e84bd09ca147c0888b3b0e1d05a614582d324c245842e7863b0b7a165c28884df0a46115c157817b0302249c40f8235010a019c48a8013004e1d1c0b785d5066a25fc072806d1b9a37246e18dcf09c616840b4416f9536099c0b785c085170a2c169c42f0af10a2e93091610c7616f440c4267842a182c0888f1081ff13ec47781d901fd083e7da8fb31e1217e476b40ff89f616641b9840f24c241f42cc824f22c2079416382bb01fe083c22b841905fe099c425872120c224e2133c2ff07f20aec0f282df04ce0a2c0f1426785fe0b7c0f982bb03ca0b4c336825b062640845428ad114f2405425b84c30e6e272413389ac85a715e4145ca9d04a62094568890f139629e42618798846308c47bf8ef71efa17e4764423185161f1c1188fc485170a2c1188f151f8617e4770428b90021e942fc8d7a84630aa475383b11d31083e15d82c703ca079c930907d049e10bc11882ff05be17d412d8a01041e4a44169420f8fca24e207fc2bb058e07940f3926120fa45841458231041e0bfc425906101fd083e5cf8213041e348a118d26122c210bc31e85bd0a220bfc42584df109229a4118825a85170aec16381e524c2093c8b0823f055e161417f82cf05be176c2cf84d90b7a10bc214839d0af22a74129875503022a6c304828b000a0d5437487670a721f3429385291f5114e63d885cb0426151429c45db85be0b3c15d82c703ca498412785850bb6115c15d82c703ca08fc157878f0cda096c54e90210302148c3558a9b05151aae3558d6504263e0a355c7d904261aaa3eccd631a761f462fc8d2c85170a2c3e382131f8a0f1c7e447c79b020f1c6be428b8f62084c01883550dc61b9c2a487610f8e168c305828b060a38323e3d16d1e351ec63d2860b1a2e0f1c68a47a59a8e0f1c6a1478f8af22a741298181217210b40848755153618223aac35b04261b7e7c186ab9df23b2c2fc8f8086b7358c1ad8d5a8c13085495c85f1878e0ec472445db859e10bc2fa825b140217c43a380271536176a2faca9d0332064c25186750fbd17c63a380270bb600dc1aa86e30a920a342f8821315e636ba2f8c82d19ed176e2ea82131b9a3ddc5dc8f808bab358c6ad83b919f5170601b860b06aa1bb437286970ea2400c7898d41176a3c422a9c06724a113ee1fa821d01f5138606181990fb10cd66cb80e51a3d03ee07d807f196d0ae65d7878e81f70cd407d86610afa155403f81f1002e0ae42c88bdc85730fd407d8661066a155410b82b90a9e175417d4367914a22b443484c31151004e450889b1146229c00988a8866b0fd407d86610bae0bd415785550a9e1614105807f042e0aec15c8633090210bc31e849f0b36030c1fc8373132a0d9c2fa85bd0bb60cd425ec16f13e648d483c416f80ce140c2808d211b3203940b7436789f614442ed83358c2626544f9907909621cec3be85ef0be2139428f87550ece3a4c2e585a3035a3bd41548e728573193c32884bd14d505be44f88ad0c12) (ReplayFast.packedGroup 6 0x109c1c680d107c101b61c380b5113a16140368912870f02d4203889c80db053489d80e3252a01b41c3432d865e0cb4317463b8c9a1954319430d965e0c32318c1a722b644aa0e1c0b5002501be1eb81c280db053403784b70e761c948af877d0986178489d846905f24504482806d09ca4b52037c06f21510b5605a82d48483168c0878240870f12dc39d814d0bc2130c43e846922760be41c3880a8c5f0b5405a82a28c2b14c459b4611a186180600381008bff001c08245f58336156a11cc23902b5176e293822a8bab325c5a78b348a0b281c87289e080ab141402a45d19ec60ed47b745c1878e432a2cec5130b8d163e05a8891016a16641fc8867016a16144498897096e0be4234887d22761cec01784e50e4a48248af421b8436001a2abc15b05ba167215ac2b5194d14ee05a84fa88ff095436c4453869a29ac64044398ab2044a16fc06705bd0d361bc84fa8527401c256426781fe04fc41840ff8bb604fc05a858f082203fc12d866d06f204fc75182bb016a15e4133883a81ff04fc17f80ff06e60a4a07fc13f05fe0dcc12980b701fe02d441d429385260b6441e41a3839e3a8c0d1433380e641a48e7413f8872040400e813f069a47dc21c883f066508e629d823886670d3400e813f06660d9e2238636827f02d44a98439069a007410b81dd107e413c88f845306ce04fa229c25b1436046c41f90071d460de417d915708fe12842bc413f96b20bea09cc1cf034604e409f85f480b30bec02c82f288730d348c18439069a007422987eb0bee02bc73a86e10281114e1a6801d0172085c12982fb16b20d9c49d4439869a007401f80f101f2156c0298107015e155a209c44b07010d36163801c84cf41b430884a0849b019c8f38a32847b15842988a20846b110c1c04233816a17520bac0b512a505b616c830c828f12040d2405b93e209cc51d401d8146016c12c918305ea0aec00e8917069a05ec05a82331661007612c804106f20072067c49104cd007605a82430ac603e411e801d093e05b202dc0a30082085c0ba81d90576033c48b8e7500b6051c5988439086e049c4994147922e0d340bd405b922e39d402d8b3108722234499405b922e0d34209827700ce02d4062809725c605a46ae8453141632ac154805a819f05d415d81d905ea028c020821704160de415782350b82209413b80f901e202d40a386371662115c3318173019d051e0c0814f04ee019c07c80f107f202d424f849b0fda198c0a380cf06e61744070900f215217fc006824d12fd17fe01781370d2219ec039862f009e01442a282151d0d170607c823d818a1d2c4104235812a08d40628171069907d62c689ee82eb028c0ba81f5008239d448b80b500ce1ee42de81cf015e2cc421c89710052127c0b48c0d047a18022dec0670f7216de19782a283eb05d448b80a3042e02e40ee825303ea16dc4c183170c9e19143288a7b0e1916de48b898323e24ad418884a10b171c7422b423d853a0bea0fac637088618dc24c863704a6245c833926f042e02c405c8e75041602d42de8a9b142235c472a823d01b20fcc238863105f6191c16782f30f0e07d42c6858b0c2a3aa20fac05b0552013c7dc8fb716f23eac0fa8677178108f650890290b82016c15492b11f6d05d6051804101e203e40ba823d03e2133455084cf00ce0ccc60688251b3e0f5a2abc5df05f50a8e0338556847b0de405180f104a602e40ba80f9130647c405c84a108ae1de48fd85b70625078e2fd83730d4105d605180410c6e127c0ba8979018a0254833831c82eb028c0588217008205d40f182fa82eb028c12980b124de03e40788041042e419c84381750fa60bec1b98b9c83c718dc24f849901f203c42ef873d004214e442d41c3909e0bca051c10106f202d4051811309e620fc75180b5131e478c469863a814742bc05184570c6e20fc7518217016a15e40e181d905761e74188863a83870ccc803810103ba076c12d81e3143619b45e1823d024a1f4c06c82a2829f019c05a92148147085c0a7842f107e401c75185ff03c2077c15d812701461e74188817b816a18ea051c63904ee02d431e817b0942198c3f883e70146193c0148369038518f6836863b9416019c139894f063e278a2ffc83f029e02d42ff833302021264208839f102e0e720a7c1db03ba076410b814e851706146e7414f84b6040441f841106e60bec3368b75200e498c12d866d107e02d429c814f05e61b5c1458a1104e628d2317ca0d00e516561a280510cd1015612e80550b290fde67b86bb1a8d0a8e93183f70a220a8a304c53518a1053e937814e8bff0a2c2ea45f58c722c4a2e1c243131e170a2edc0b905d9175603387b88b83297413e45bd816a169e6558a108abf3ef46f483cd1f7d155e345895e8aa3498c42d45459536138c2748f828a73191c327921121dd14a654d851f1f0613a47c0451f89c613947c2448b891638fa11bc66b046d12f632690e289170adc7c244738d0e157a229cfb91db23edc2fc8f0a87f711cc49b43678c8e193c87784530c610cd6276867085a70b4c6e68df1078e37aa169c2d31f020f247e142d3879a0f2c7bd4299949e09cc54a427d93722562133c6a3145905564b98154849f158c4c78b06846f0a6426f41ff8bf6401a0bbc31f130905a632983fb146505564ba848b151103fe18881bf037a))) (q (q (ReplayFast.packedGroup 6 0x2cc5b681bb95f60bea0c3c259030e498408c82c104a6413c89a82c523be004a0c3c11905820a64225904f031e065405981bb074a02f202cc05902ba04640ec918704b2113482792730ab90166223815d03b2096414c803f0912063c0ca80b300b2061c0838029089a49cc0a9886505f6099202cc2530166063c0ae81d903ba096401f84a3042e04ec0e2843501b6179402c44a384b20e4c432844d04c912260ae81d925510a66223829889073f2c2478864853302942418a81080e113432a864d0c660a640ae8cb71f9621940ec9187091e336c1598c068533332c05284831502101c22680e109120af4144829918162fbc5e590551742087456e42998caa193431982990c36187461b8ced058e044c8fb429989462fac5e682b3058e0a62251c289067a09741828a568913120c15e828919962f8412e80e119a22fe457e8007043a30aa241c483080e05741bc8483039206e42ff448388fa0cfc16382fa88fb0df487a8288880f02d432e864d0b2e166c203834d051207cc86e44078cba193483b859684571d3c3ab86b90d0208ac001807487ff084c57042f395f60bcc05b900687bb2a3c05a88ca82730bb4751900702710ce692083ff080e287a17fc48309122762170c17112ba0c42127c13f060108f6040810102c3080c04080b502c208f427985f320ee093c326801c85470dcc2a8423d847a05d40b0423d82c20204135813f20ed05860b082590406020448b84f3100a087c8c181df1cea09ac02580b5131e090c3708561018e08f4104853108fa187c0578067054605a40678f4482c309641018081016a0fe420880f101f2263c12191b909e6460c83b81df23c6093c063821f1a4e193417082cd02c20932170c11d14560ab417284a282c3019c05281290bee050c81782a3096a058c0b08a148407020417f8c6f0c4a18ac2fa81cd05fe1e0c170849f0c26020412c82551d46419c19c81d9147e080a19cc44707f2167c2408541010202d4070833906e6233c2218a110ef61cac3898a6510fa11a427285cb0eea1a0437583dd145e0d521eecd4b1e4207a46da4339882207cc14480b506720f741f042ff893e18ac17085f503e60a2431281cd016a111c279927d0b861ff416685bc802b019c00a423d816a08f2170c5f503e60a24040813f03e60a241708a2306010b8617082fe8beb17d424f80810c06087c040813f067a05ea301c8310beb17d424f8081016a41dc12a8ea320ce20ea2fac081251604fc12c80fc8b0f0204212c30122f604fa145c28b1c7d0c361ee830c848b211421287090cb609120cfc531033d14ee1f082cd002b233c4fe801513f114be3849066884b1d2c3014403821618cc2b2410b8a5e042a108c21100e50b568e78ae123ae45d420191b483d3014496740579dda14ec1638e2300ae0b5483b8db3030a161c2fa89cd0032434c75982470c5e069477e84fb03d2109458c45f58b0e0b5c02b45ab816a01fa2c3c05705aa41dc5d5903d215e01fa16ac53b00ae2eac6a48c0f0be2076417a834d04ee3c3c2a98cb700ce166c075866110d222bc44f92430f160b54190881f114114ee02b8c0f0a76411c96485f100fd14ee02b8bab181e14ec2f880fa8a7742ec16bc53b0225015e02b8bab1a923c7c78e84e30b0e3bf482382d72592082c73b85890a06013c3568bb504ba1d5c759868104a6464c6d945879e3e161c02b8c0f0d760ef41e38db31e1e17d478c458780ae2eac6a48f1f0b563c7427185871dfa0b5c9648e7704a616245338eb28b0f16ac71180571756352478f8c0f0c7a02d409f90430172084c2c485868c7b3c7c27585ab1756352402b863d042e39dc2c486ad0a160974759463d808208c426683c707623c647828097206a407a02bc0570b5736cc35d8f1e87d311bc96340579e3a2eac6a482c71c4600bc78f84e300ae3bf41bc8f0f05fa0dc478040579e3e2eac6a4821300820b1c60783bd078e0ec47878f191e0a025c02b81d904ce02fc0c981991092041c24d83e880af030405a813f0979014e0cc85aa802f1f1402b801700a6065414245f1843a04fa25ec06716a9124e41891be884f36c43d68d8e8833085c1804393871e00ec1c9849f152d0e4e249841907260e3c01d80b9016617c41bf849f21de12f44a4842707aa0f9427b82310c7a3cac6a58f210a02475c7fc8bb48c7b082c51883c71e9e354c79985890fc5124e1c7803b0c7a124c1bf85f08c7b00ec796849f1595124e01d838f092617c624f841489270e3c05c8d5700763cb47aa82131462124c3f183731e6d146e8c48ae0892700c42c2841707aa0dcc79b8c0523ad0e8e5c183a2884f105c0f583a088330e3c93943e1955241947194393893e0d641c7c07f010201fc05c883e80770e3c03f80b90726114401d84f506f63a8a1c9c38f00fe02e45b3438f889249ca1c6d26f10450ab601481fb05590e1e5cc902086c3191c8a541a38102068a111d2b902bf17c471d83b51c6d01b670b83b11c29008e17d86a10601005648987fb0ff217840a6806d13fe101425b891f221621f489d8469201e1cdc28084e50b42014428d802f02221c0c39680d10cf21a3c3b6807320063a4c249802323ae0d8437c86f5002a1c6c0af8427072642c2011c419094a1fe42b78bb122c60e0c4fa822313f60e3c1c6802281a3044401785010cce1c542b5874523ae) (ReplayFast.packedGroup 6 0x18642d185f90a9e1494702442984a6142c50285f12059086e2c48e0d0bf2387a024c2c9058e002415d853b0092086c2fc8e0c84370b1c15d8e1f00930aec29d82c9058e002430c8067055e16240248dff0a4e45b42a7875d0eca168435c8fef0dd6386c0058df9043610c468687411c29012604b80410c3213a42d185f90b96153c3b685230cce1c5480f902108be4614704846f08ea10a42158e0b00520f1c1e080491c02381c27c836f0ee6468c701454f89d21b0c2e545458fd204fc81e453b84a614f450b823a89ab172c84c874085b30924696422d9a2e351c6c0860b1ac508364c181d9127108060b483c506e20de47c74169888637ac1e083791bc504b60b480b50671014e29d83ab07620ed40298fb106f23dea038c10f0b4624d2029c53b0762110c00e84471c79007629d83b1077237341d58f71003a3cac02082bd00e2358410e87912546064c029407180e20adc2228f8280e300bc28580410a8201c4105820d0d0a3a34096805f0302422436f82bb09a901c62858ecb0492023c292854100e20604222812d9f0608b430c854e82570aec3c340718a163b2c0208bc706e63d7402a8e8d042e12e410082d90dbd00761d883b91b9a0eac7b88041068e038407b8d61005e007412980b101723b2c0ea808f0a8a3cac25c82c90d0a3a34105804f162e097435f86810ce601c4095812d12c9151607b8d61005e03c407c8041085e3e0c76581d5057a15047bb86df02222f0408e876d242600a200ec0f71ac200bc00e81810a8a3e0c1168619056e153e5a6842f1eed00760208541018a025400e85459e560b24906401d81ee04a415e86df1e560aec00e90428a7714ec7b383c71f42111c72584eb006e0d5437487671f4211142178fa717823e7a29dc53b06f23e6229dcc730782110c7d042038c5a080a28fc3bd0b81146e0e48608852b179c14a430f8caa0c3a251c4e70a3d08b62a0854482f305e4116436386c611fe05a847e838f071c41b433f867e2492244c6570fa5116e3358b3c861f16e418744598532156a14fc1db03ba08bc360829f0d7a077452184df06d61a8222bc3bd07760e9c7d142f7827e0bda229c33712d5062e0c58dbb030a38b2216d15b195a21d21f3c07f010242ba1ecc5d702c10eb631f83d885e313c463340fb816a019c2cc807f0c5d028e2978a10801303ec72c80a31cca00241de8e4081f70dfc68c83731c8a398c0518e650012390417880310b12475452d8406814700241788b951c66044c05190770be232da051c0091c660f9c68c8b951b2203941d680a301f50eb617880091c66044c279806703da42ec2b180190576434c02b90871c220c1441888a0846b09640b08562801300241be8d18833f020403f4009801203ac21640099cc6067c6c883ad1cca002422b821305e2162444a80671156138c8ea8ae100061d3c12981d90d723844466831b0bb500262168e63033e36441d68e650b12138c109806b07f2245c1b88e4523aa2b841d5874f1c9e199c04b8009086208d41ea85e4875b114c1d6445786e23912229c04305e20384075807f224e468472c827710690eb603382f104b2158c0b08e851155067e052819f075a10b61bc8e58833f398c2168e65014a0bc40cf837900d6040403f442d958a39141e2836f1cb10bc61f38d19085a39942298d911cc616645628e4507960bc2229c4531c9e10b473284570762390222bc42d23bd114e0208067085a39941f38d19016a161404b8e630b32084c271850b017e3844293845306de103c722839f15c2126c3a987631cbd114e2168e650b32398c27183e71a32084c2c28e4100620dcc28d8e44885b10b41f38d190426398a216c42d0b5625f2216c0b500fe114c1f38d19016a087c216834d01d63962229c2171c6510b605a8067110e13cc73183e71a3216146fe821f009e140c363825d1c22434c86a8019013a114c0f8440789ce084c2d691d688070abc18043e7800e087471940398072449a178c36f1c810b96494827110e10ae619082b885c329dc46842b9948209c446140638c9a0ae202fc1f305122f1c02f80630fd90b16053831f11410ae632e859a83ef153c2aa8559185a07dc2eb86610afa153c05a8555058213ec103859106fe02f415c86330c0a4a1406542b983e60a2422382c483ef19842be854f016a155416084fb0ab207c486f910d003602f40f9908d05120e042c881f70e520ae4033853a858b189422c8996858311242218379041f19842c04207880e02d42ac80c3093e15542a78661041e15ec103420f8cc2083c1bc859a841f156405a80130186127c35791a10aaa153c330845b09f6137c107842d08ae175c8c1420f8cc218146b381cd07d602f2067c0cf0c5d081e2e98402830f0bc41074013802e004c061405982a60baa009c1430a16016400b91972592004c65b4059802e465c8c190df099e01640cd81872086087c1038299031e065433a803f104a0b8489a87c905ca024418742078c6e1f020c3d183002e0dfc2cc8cb680b3030c00bc059058a02cc0ca818f0582061c12c8299007e458442a8017000e050c8238231017a132c103401785820b140598259032a063c0ec8b6d0b320a6410f8017074a04542078576858b4aa40ec82c1030e096486282692362024c93085cf000e0f9c91f893904ae2552160c25922c20b1c0c3803f2552)) (q (ReplayFast.packedGroup 6 0x3ec2178ef481f703ec30c85a11772153c6d685270a163ab207dc24904a23ab42858dac801f012401782bb0592015c30c84e9055e12f2006c2bb0592015c049800d0c36186478b400d881a0abc15d804901262eac164805708e60b1c1bc800d0f4a34ea006c37909ca00bc1ed8f171df606241e483af01f60d542138f03098e130410a86e30dca14ec007800d0d721d447588067042608a463a8aea87b70de426583b5078e0f6c778853b1d5a019c2c4852722da153c3af84c10f7d132e26583791ded132e01784e5097b13541aa84c1184111ce78a8f1b1a8a13a401785bb1e2210c41e38ef8881b0b2415d8049175611cc0498057097a132c276843109d2150c78a8d45081a3c422a1c2c9057601245d584730126015c25e84cb09da10c41b884e90a86350c7848eff005e0bf22a1c2bb0592015c0248093175611cc25e84e9078234fc2068f0689db3bdc1e08ef289970f1c1de8f08897b3c6c6a38f0d1e2e139401785bb1e2610c41dd8efa88e712f415d82c900ae2eac049804908863be42398380897b0aec16480570092024c54d8037055e192c37186ed0dd21c5434b8767091a10bc78983bd1e0d12360888e930e1e400c309845f21f911ce2728ef31a763f4c01780eb0fba1dac738442b830a13946798de1005e0dc417e8dd287bf1fdc15a43b9842612f21ccc2171fd10d460808881068703ac3f0433387f21664965899285db351c69b85a30482172c35a8ff2811f0924182808f0bb50b160c481851bd90b060c48af6846f168c856421b831206146f74207830a00cc08785a3060a40e409b409d821e00cc0c28ba321fe04da049c237012608748084093840e08dc16482ed207a09ac26282370592081c176903d04d6027410d84f305760b1c535831300ce09dc2cd8661077230b466082c10fd2024c1cc82c485830b04317844319e50bb610382c905da09ac27d42ed840e08dc279880509f5081e1a6823710620b2411b834d040e11fc05a821b09e6012415d82af043a17c42b08289161e0af45818ad915ba148c281834309da25ba103c0b506f6081c81e4237846e05d41a6423783b209641ef421b858e01ac10d82370666096417684fa8667086c27d80b5046e0b242b1833320ee17c424f863a866708dc03582c705d908de10d823706a20cca19ac33502910d4610d806b0592123427d426b84d617c211bc25905920d4210dc2c904360764239823706a308d40614237857613cc10d81d90856088423982370192085c03582c9058e110c0d8906106e2040c1bc843100d20d4453784c503ee0b7a239c21b0856088403582bb05920b1c246834d05820764221806704ee32dc317859b14d628f4330831301d62fa2215c473043741dc10d842a88e701ac15d82c903b20274239848d069a1314535831300ce09dc2cd8661133e03943fa448d81fa17c2239c09d03b213cc15d82c908e608d605a823488e708dc064834d0fd21314049809103ee1ddc66082c4813b076427982bb08fe434c1a6809d08e64354535831487bf180403f43b98bb216ac178433389f602d41dc423b816a15820f6c051066503ee272823a80930b1c5d5804901f6345c1ef8e3f006239840f68e57059200242728e5501d60bf43ee8e431bf6085c61343df80920b1c07d81ed1cae2eac68b8e610b32084c72a80eb08860b1c0248b8f0592002472e86370c3623ec2f889dc83db0de41fc848d058e2eac02480fb1a2e398415d8e21059207b411f81d904a6383c109830507be393422d89c31382242a1efce0f060a002427285a307be14041b98e4283db0b1c5d5804901f6345c71f8e6103da085c1548dfa83db123407d82c9058e01245c78bab04ce01048938d171cc207b426585511bf641c42a14551855238fa2a1c4e10445123616482c70012012407d8e6109ca2eac68b8b8f1b1e00b410980e5091a099c1b98e4300a207a490486790b0a199c8cc84168a2b186c93f448d80ce16640808e551156076444a4237a10e330411b423b8c36135207dc23b17560b2416380fb09f603842f8847f05120af45b08b8920aa2b3207dc23b17560b2407d80b5040f17c411a80fc81f708ec0ef81d909e60aec16482c7069a131407d8ab9224e1fa410386832342024c5918cc117760b162ee82de81f7131407d82c18886069207dc1d909e60b045918cc1091a08dc03380fb058a21646c6423b847613ec215c07f207908ee05a823b0773044c418423ba0ee086e1bc860080db094c2e4404980da0f2c024406d8436012616380490592002415d8d850bf201b46c1421b84360de410d8443058e0f141e68e5284370b1c10d83c51c71086e1638e3d1756344456283731c6901b6036815f8576286a036c049058e15043a38049058e01b41d583b906f23632036c2c70092362c1e684431c91012616482c70012186403382bb055e01240af806d09f210dc214821b0856385c70d85250b42153a036c04900820b2416380090c32019c27482bb055e014c03681d70b46154412980950a16281421480c5016a17c4266818104760c0c898833b1346203c51d86db0a8614522a8c5a30c3213a415785511c6e3804761830508ea0f7c3ae876d0b3a45b22a8c2af0762381429384750eba16248b644758d7215242d18bf282bf0b2402482c70012019c15d82af02be13e4214821b0856385c1da8e1c8857) (q (ReplayFast.packedGroup 6 0x22c6e483e91b8a0d1c292916d0e8a15ac27f850323b1022e38a85a303ae0d24387917108be4b1c6e2852522da1d142b58503081500ce0078049000200bc0068bab058e0abc01984e90c3209040c4844306f210ac1604033801e0124000802f001a043c04982c9058e0abc22184310c6e0b140d281370d1e1c54019861b04ae090422f84e51ffe157a019c049001e00040178093004f110c1b883791f863ecc7c984e505f9003e0248001005e0034087809305920abc00780271bea0614019808b088610c431b8fc71f8204dc12b868f08be1eea045cdf5030a022a036c0670c5d00ce00780930592009c16381a508863e140248df5030a003408782af00d9009e0078049001a043c04982c9055e009c1bc803301173e14036c529042900ce00780930592009c1bc8f850002003402482af0302062404e8fc71dce0c14087842f1f8216a414786cd0dd61d047e440278592024c0078fbb004e3ea40198443074e3e12019c02701260b240078fbb001a0aec16382af1f8e0eec8678f85085210c47738305105d009e04982c9001e3eec676800d17560aec04b853b1dce0c140198fc707763e142a2845b004d00ce04982c9001e003415d853b1dce0c1404b84710626009e04982c9001e3eec00080eb19da3f242cc92cb0426235c2f8806c801f003c0008bab0126012416482c7004e110c1bc86370b3200cc48b826b166203ec7e28fb903121874199403380663f147dc861d01b900ce03382130b12027c0ec88aa804f009c020800f00ce0124000802f001a043c04982c9055e14a40458033042616248ea87dd011e076410b88ab206e3a52047c58f1129022e1648001001e009c045808f1756024c02482c7016a17c441880fb1f060ef407f8fb881f700bc109858923aa24344e7845d13b5023e14482bd19ce41545f5408b80020aec164853b1996142c12980530be202d41dc4027801e00045d5809300920b24163808b004e024c16483731565022e22183790c6e086c0d28599020222142a38350804f00bc01383cb1f062b147b040279be647546ea400f800200340498049059203ac072808b001e37446f384eb1be6162401383731baa023c2038c911b51003e070804101160124006810f01260b241578529001e00ce7c183b100663e9a007c5890002024c164808b0a520384285804101d60124006810f05760abc09a8ecf1dba0dcc07d840707aa003a09ac589042614a4070850b008203ac08782af060a023c07d83731eea16641d88f9d012e03040ec845b138903ee7b083b11f1600ce04b8032811f149c18285890426038c0758067005e0d140288ae10e9e08ac35c866702ca055c047822723ae097c385408b800203ac5d582bb059213e41bc843106e23ee41a18faf02d63e4427182130b122b8421483490a0210fc3a7406d911e02d44e24033817e060410a400387ca4082000c00d1756024c02482c90002360400180331a6e0c1415a86cd0dd6192c2218d628067024c5d5800100920aec16482c700da00cc116406d8302061404e8d088067110c001c093175600041648d81001a012415d82c7055e35ec0c4861b045a13e401984291a12000c02b403381262eac1648d8100920aec15782ed000713946bf4001801a2eac02482c7055e00cc00185a309d2186404a806d0002015c67d40018c3213a42d1843719e617e42e5805704821db467a8d0500020f041da86671a0233fc1b7866d1a0e466467e406d855e0124001800d0b46186404a8033175601b40c08189013a022c21b85f91a65025601b8334811702743e8406d800618640068bab00920abc305806d0116025469682d9060a0f7a04ac041059210a41298095003a027426681e10332494c42483d6811700345d58093057617e4696853b06b501b62188032800700cc024800d021e2eac16482af00da03ec04584f9086e10a46be8d3900ce062430e833b0db61b7435c86950bb6000c09b408b808235940458181031235f41de83b11aea35b404b846f073e104405f409d8082094c8a1408b9aca13ac08782af042901b6685806d086e0f2c6b2406d9a160f346be4033809200340878bab05760b2415781ad00da35dc0458d0b0066061404e81371a721a3c38a91850796117c6b292c7088635b41db8d7c81172eac1648b110092003408782bb055e03ec14786cf0e3e45c40458d39085214ec27c8d6d07623592045c10f051e1b2c34686cd0d2a09242938ad30bb604d4604808b071503ee0068bab05920c0c182801d1a7101b60068049055e13a430c80570c3213a41648bab057606b40068049055e17e42e5876d0eea152438a86eb056a192c181806d19f6340c67a8443230a057c850406d97560074696844306f234cc1e08d30803b0b2400e405780660614120401d80da10a2007c1c3082d003615d82c91756024c02482af001a003c78d8d4708863bec02b84e50e821b8c38a86ed0d2e1ba43b3801d085e3c4a00ec02f0919003e006844305760b24006840d1756024c02482c7055e003c6a28c0b1df200bc133801d079636ba00ec0570c3213a4020801d012e02fc0c0842f169a3c42007c2bb059200342068bab0126012416382af001e2b741fb8267008234ec01b80570c3213a41d88d3d012e02fc0c0842f169a3502007c2bb0592015c006840d1756024c02482c7055e003c15e82670b12) (ReplayFast.packedGroup 6 0x3bc06c80f101aa112405a84b90002111421990450bca028c6558d710a3e3edc1548ea080e7010431c813d00c7010431c81bf00c6113406c80f101aa02d408c81cb023609f422386370b4a061a038c03d000203bc1274063807a03bc1578063089a093a031c2af008218e408c80d701de036407880d500c6087c0f79047099a31443c2406380c621548cd841280c714341b6841280af0004166404f807a17c410f4049807a14dc11c403d807a07240dc804906f217fc031815c809300f402481d922f611f2024c03d09f2011c14481f3207a07c4000928b007a0a240f9865d0c9a32dc2cd837b043d00f601e800122f500f614481f3009200f42498cb7236e087a01ec049009e029414c8a811996197432682590b2e05740ec803c8093013c05282991502332c05a8049017200f40ec833d1075012605a804f1996019c024828903e6124c10f8bcd01ee0974611858d13d9013e15e833d009e32b48e485d4809f013c02b8081009e01c465b82bd00fe201a038c04f236e015e14481f3043e02f407e815c809f0af45d580fd009e2c741e584fb17cd013e144825d0002019c19e804f251a277a027c2d704b5012615e8289067a01240278ce116960ecc6498cad17ca13cc12e8c2f0226000462b80b516060394458831b1169013e15e8289067a029414c8ccb15022e245f28c0b04ba0ac41828a4100e230ba01ec03d1799012619e8289009243540dc81c117ca019c12e8c2f13c60c1418f8c0b0c5e15c43db404985120cf402480a522ee2a040338be517c6302a024cce1057900f6144825d067a2da45f782b1060a2902019c0db07e1009e01e8082802300040088300803b08c412d401180223b34013821d1ac6007401781291f02085c7478503009e019c10580010396373c14580730cf219fc33e8fef0d261a240fc80ad059e02247b48a1b258e069c3188f79174a11147c24011804e08746b1801d005e3e0410b8e8f009e082c0084027803a04a47c082171d1e08746b1820b000203946e78027091614a40e58ecd172e3fbc33c804f005e01d40ab80e51b9e038c0e58ecd04ba00cc0c481830efe2922019c0eb1ee600bc033825d172e1acc3588fef06e61a5437b868d0e9e3d7c80186c905a9009e10e8d6301ca373c07580e3003a085c747804f00ce082c62d8f810002197c766825d172e1acc35886810d1a1b240138309011a0892013c02f00ea055c353870107a1007671f844d1c7e08746b182bd1f0a17c40098dcf01ca00742238f7d0c6e145200ed273043a358c71f82bd0be2004c6e780e51f0a000400e8efb0566234430d8f7d03220c84461831524c2461a00ec21d1ac60af42f880131b9e00b4072801d04b614a47c280451f02082c000802703da3d7c08c82bd11fa186c7be81970322126c0268099258e1f240e282db201a0a92013c119003a0af42f8801304b6088410e8d631b9e03942948f851f02085c7478503009e074c1058c5b000217b421a8f79088e0d242d08f7d15ea186c43f88f10d661aa42318461242e15d4295875a803b019c10e8d63042e0af400090df232e133c86785f10026373c072889d05663bec03e811909122d6445685c524e622ba008cb65172d003e1a481110a9500361808001801a003c2d18049000200bc1578033004e13a430c80570116007404a80110482172c0c0876d013a152438a8ec9056a0c9c2c4854f0a463b0c80f80971666117c7ff8ec68023186427485a304920c1429382b508ea1b2c3ae876d0d1a15342e385db0a2600442b6408f816a243200ec0710039022e30c84e903120902038c00f004e186400685a300920abc04a401d80ae003c0138033001a0124157801d056a1b2c3b0868d0c3213a403383df0302027476585270a9a09cc113401d80ae00cc0068303060a00747654057801e009c30c84e9006600342d18049000200bc16482af09f210a42fc82410312015c2218ee080af186427485cb0ede1d4422183710b120ffc76840278066003c0248001005e003404982c900ae13e42148027060a3b94272843100e216ec76f402780ae00340078049000200bc0878093055e0ad43668695026e0624013407188860de41b88fb305fa3e4a02bc00f001a012402b8071056a1b34375864a80e3003400785a300920abc04a832b0c15015e024800f001a00cc02b82b50a921db4366869501260b2429485a3000200bc08782af174e04da02bc00d01260c0c182801d1d9900ce006800f0b460124000802f021e075c04982c9055e00cc294805700e206140458f81040e04dc766868f0cce023c7af834500a214048eb854b0e8a0f541c8866d1ed1023e0248185000200bc157800d021e04dc348867b001e08dc1678093011e0e647b98e8f01ce013c108408f809206140078001005e003408781d701260abc1038237026e3b34167869317860e647b48e8f068e0224027866e811701c40c2810f042901c62d1802f021e46946e74057801e186404982c9006614a40068049055e01c402b86190b4602546e64071801e186404982c9006614a400685a300920abc038808b012a17e46d1408b8c32015a038c03301260b24294800f0c3201c4157804900ae0032038c00f01260b240198529001a012400082c7055e18642d1802f021e075c12080710b96135448c81570eda1dc459685490ec20a3415a8307064e))))) (q (q (q (ReplayFast.packedGroup 6 0x46c25384a9094a2ab402e849d0822103c55a8495072a2ac208dc11901ea051c627411986f203fe01a856881ef13bc0bb870681eb113400140a986ba0024582404d800601342268b14809b000c2198b4125be1c64399871f0d2e04444988b47006a2cb401b84a7094a062424b81370c260ac44ce8b20806b1124001c0a906f203dc07a8035024a004c07a803501fe000c08c804d03362e1201ac0f701ea00d40268003094e12945968c5b189e185c1da8c43012e046c3988497030205ba08dc667015203fc0048373187903fe07f822b15cd03fe07f80f701ea01340a48cd715fe08b45c283b1191e025c134818f032a04ec08d422d81ea02a4001803706ea31c411b8cd284570dfc054419b878e2e420a4c0a9009a0f1c1bf8b0a81ff03d409240f781ea03dc07f80f5006a01340a48b2d18b6313c5b7819b086a312a0cdc0030c2e13a405484a7094a4b7438c87150e661db424b8e9303020abc22c4149833600c40548003078e0dcc6388009201605220cdc04d172201340cd8435198d066e37e8002823308ac0cd8119015103fe07f806b016a03d4026822d18b6305409f8c55094a162410989d6845b02a4001822b033604661e38118833702a4026819a84570024805864a83370dcc63c411986e631c207fc0f501ef02a402680ff024a03dc08c4125806a01345a883c7168d046657f83c7161503fe0548035165a03dc57340f581ea111c5b7804d18b6000c253842f1896066c7ff40f5888e02a41bf80a9000603d437780ff06e6095207fc00301ea1bbc07f842f170103fe32586e3085e199c0048af881eb00c401b8ace815302a4026846d000603d42b480ff08ce4b7438a876d08a22f0401540ff815203d421b856881eb02a400180f509fa00c421786ef08cd03d601a84870152000c026846d01fe00ac115846701ea06040cc8193023218643d684d1024a0fac1d8846a81eb0ec4235809710c603bc07a8007023e01da115d2dd03371c543b68bc081ff00d42438081002502a6026846d09b602a41e385688153000c1be84dd094e12a427e843106e2119c362843c806b00d4026846d079615a41e6844309b500d6026803506f20dcc1bf8c5b187a31545628ae6806b02a41b98003006a01341e5823718f102a602683cb19c50136001804d048a099c07f80a904d608b427d8b268153000c122826701fe0134135819b0a6202a42798560815312ac25280b502ee103c05488da8337000c13380ff009a09ac0cd800304ce03fc1d98035048a158c0a486e30d7213cc2b091e30a462f5c123905704560c143178bfd030a1bca135c487006a1bbc233842f0792136a133c003094e0de41b884dd087a0d7437a871b089600ac7ff843108cd03fe2b4824506fe30541a6813f01fd097e2c9862b0ac5097603384a9094a289a122c245009a0f9a122c04d048a093e308807e848b093c1228003006a0b5c618823704a109562178c6c84a30dcc60d424f85ae3052122c04d05ae2c9a120c48709b60f242b4423986fe2b9a11bc14920160d72026c259009908b625584a50822019c50f404d809a158c0b0804d196d08ae25384a50695066e0338176809b02d403f8067016a12949214003800633bc2328067009a05de25584a5016a103c03f8a1e809b000c67784f308ca12ac25384a5009a095403f8227154e47c454c819b16b60f3c0bb419b800633bc12c8b57193a0ecc1db8c6108863372026c067000633bc27984ab094a09dc2b08531196e1e6c50f4003809a119400183751621000e232804d06de318400183cb16ad000e232804d033632741b7800318c1066e026846507620dbc630404d98fe0134588837f08c9013625584a900a20d7c333874f24aa33a2004c4ab09524b62001c465078e337402084eb012e002405f80e101f2066c63f83e500060fec269804d06d9066e01891d519d10026018819b001210bc66692df0e362c22114c64f061e0bba113c41100fd089617482e3017908866ab8d51078a33e20d6c10f0c0a06b210dc1d9000e44ca068c14d0bc212dc88590a90e761cdc028877d0e0605342f0910b0986450423482f92152168428c802f01a2439a108c4d9133100f601e82f6840f00f41224139807a04e20fcc03d0be101be01e806e827f00f409f41ed807a155a0f5c03d0619075e01e829283a700f4133417f807a05fa0e6c03d09c1072e01e8506839300f442e41c1807a213a00fc03d003d047601e811c837300f429a41ad807a294a0d3c03d0f8503ce01e80f2832f00f439e4191807a20520c3c03d0911060e01e882082d700f44044165807a113a0afc03d0ce9056e01e872e809b00f4026413d807a160a09ac03d0a59048601e84ac823f00f408f411b807a0e9208cc03d0509044e01e81ea821f00f40ad4107807a041a07fc001217503f60b8839681f7048484340e78502271a071d2d307b9036e299847f00fe1592051d22301a60a1c2df8056813f01fc2cc4099816a01fc8b04095887643b2049c1cd043d023603f80c8811716641fe40898416001c8b2820b0019020e000904680fb147c7cd83af1f6501d60008c5680171ae47f7800a80e715641c6407180ea01c4000920d008201cc31c81c5037e16bc05c81cb01b203c406a80b5088a112421990450bca419c22b85a680eb01c4000920d008201cc31c81c5037e16bc05c81cb01ae) (ReplayFast.packedGroup 6 0x7c40248431042e112c1b880b30016418403480290e9a049c01582a11332005c8c388f91f96219440d928280770bfc01d89d4811305440ff407d8022158a03bc0b518de158a03ad01f09361c8c31f838680ab149402a403980ce4912004c0091c5600e41bc8e24807338bc03b8e310072343c03a8d87001238ac072821315d6014403e407580ea01dc71880091c5600e41a9804109e6096483b827704be056c10f864f12f2022407c816b05d20592044c64f00be073465b82250fb501de0448a2f1a1e38bc03b86e50ea20024715925500f90226004808880fb0dcc713407580fa361c71683c900ea389203ece2d00ea389403e80751c4a38b40048e2b0152022c207809e815300247158227013f46e41d78e288117002471580751c4a38b42b1801101860ebc20891b91c5101f61e38e3080eb01d4004c0091c4a0fe403e4009877e361c02083bd074e38c4714825909e6002201cc0391c4a0dec03e4039833e020401c808986fe38aa01cc3bf074e361c01c8e2880fb01f47188e2b0782110c716407d9c56110c71683c30752361c7148259019101de275835480eb0de47154071a2ee075a037c067016a06cc0e7862f2462282c19792270465018e7d986191f6901660fd805880bb217c84f404d888a070a024c0b5013d011e3d58795112500ee24789d08057000417d40258022030a00dc2832539006627b82bf0b6200ac0d981b50092006430382ab0036009486d803b02d6096c0f8403b80320afc30386050c46012400880b500750066024802b0366004405a82bf0032017431480750202197c18b8ff700771dec5088b2b0f7a29740aa40198092018c037899b0b620afc7eb82fb0c92191c01581b3036a03cc0b581b700320dcc01d401980920064023804c80df018c01581b3036a05ac02482bf0b620aac153802505ba454c656810f0c5211242bc4063805606cc0da816b00920afc2d8831704b60aac00d81f080bb266c024c02b036602d415f85b10c4211fc18b82ab0036018c4a9905e805702d415f85b10056189c310847f00ba072416e810f0092018e8c18610809305d413b402b8b620afc01589bd038205b416e82db0c0e041c19f830b00923a8c08280410545012610c800680570afc0248fd700560c02024c04901ae0afc12d806305f60c040ed86c080c7012412d80d508920afc8a990db195a07b43148578809306fc224804920ce018c15f878701b203540df84451019018e2d882bf037e012483382ab003600440e281828093036406a81c500ce112415f80110f3a048417d82dd009218a482d804d01e204b406790cc809b0afc17d829d060201dc026810080bb18fc06c81ea809b11142bc84110f4d00ee01185110f6a137a01acc270111004601a8011092500d601d8011006a0172001c0030d4900ee01d8823006a004465b403b802209da00bc3f9011500461c9849f009a000400884f7042e2dec11881a480173f6400581b0802300d4026803b087243bc000806f235a208c0ae81db00e2018c12d8017036213dc17d801111f101c62d881ba80c700ec21c804d00c601be0598a1d0af10046026803b087246b441180352512000487785bf0bbe2bec03781b300c643c4095807110520fcc1fe807d0ba20042038cfcb0bca01c44cc928307f221f2038c35708ba4a0a031c03b04a615e40d2853d08820e8a026c04d093e00d42628636809b0e340fb804c80bb07dc65b404d809a00d48df404d806a01cc0ae403783f6087a01ac49f006e00d41ec8358807f04fc4184037806e00d405c920c806f49cc8c18035893e068a015c0ef00e2087a005c0630025001605a824c8007000c2648003000a0942004c5310476449a001c00309ee013402085bf0c8206bc6448685000212e4105865f230607c411f8009160a002c56a8adb161610cc22680350a061a3c3a7875d09c6149c2c48af9159e2b9c28e854d022200dc34e8337026500260158009009a000c02084b9086601745df803f176d017600282a918ee0dcc26e403fa5c21d02015c04d0002460c001865f008212e401f802b006a2f4462d858915c900ae0028bad17520dbc26b4009809a00048c180030cbe010425c802b001201745c58b5d16c62e44273858914cd00ae001844d00550176002800916e60dbc5b7403f98aa0de426e400b809a000c02080010972197c8c18ad515b6002c5854009809a00fc0018013232e0b2c07c80f1017204f2002c005015201740558cc706fe2be400486670e9e495466140ab809a096412e40a98866000a02ec003000a10cc2334005806a0014001805d089a2dba02ed2df0e2e1bc40028569001208e2002c0050dc6199c02e4005894e12a405484230842001425d835481531c5c378805d86ba02a41bf84dc809b013408d80ab01fe0f2c02e80f50232049407b8185172103de07b8002824b013407f83b301ea06145bb411b894a04dc254898680bb04dc08c804d00ba02d420784ab094a261405388da80bb017411f8003024a185408d405d823204ec208805c827704dc02684a515c601fc08d413781ea069425384a9094a126c556412581fe01341d983c9191d046e07f804d07960f2466b4119809a03fc00183cb08da13bc08c862d076611ac5ad8531016a01fc1f1411981fe0d4c12040ff81fe013425484a50232261c02e8411014e238a08cc11901fe)) (q (ReplayFast.packedGroup 6 0x3d602e808103a503ce040813881df3d541098d5681d7014c8b740df80a60ec42c480df1a95018e3d1806281d301143e440df8426000a02dc0b500b5028e0a590fb0145034e03389e481a302d449140cb81a22a5c0658531063201bc2498277043e13cc2b085650b2615f439481ad0a1a1962068c37f06310156221803306f2112c005806f00a90306022813c811f3f2c47c887d250501ae12d805d80de01ac02e407f802e0fd2028c0f900a101be00b807e80070574069800301a2252c19789bb0bae00ee037863680071204068894b011e275c19789bb01a612644e9803b01a2252c047832f137612cc2eb831f138a26c40b1873b0daa1a6c3a180c10252015c1438291137e000c13082d08183001c047921f018212d2069cc9901a300444ee849301220cc44dd40c1814a26fc751922680771e3428b8509179e273c1ab803b09661cec392915f010501de26684d90a6220aa00dc01b197901967ea8a5504e2235a02ec01709f500fe0338046804f02040134021816a1adc4b58131069d005e01f80b5002e158c03280110bae483402e4017807e02d4032844508fe10cc03b8727130247b452585b503b2198c09a85eb018208141748021002e02e43d48196802f02d403b803f09de005c2228b5b0086032a060c0b500ee1c9c00b8065130200fc8f68a4b0cc604d42f58373010215cc88085fb002e02044ce900705d501de00b8065007e10cc222841100862c9412c80ca80cb019401f804301020e040e5807680cb00fc05a804301020e04277801708fe158c4c78243034e18542b0927d0c4e00441d68065211a0304175836d0bae008455582ab216a419a01fc03f04b200fc1f3803f09e602d40378727010209647518b5b002e20fc3f880ca80df00fc037841101a101be01f806f01a30584127406f807e005c10180b506f20e3c0b080cb164a1e9c21a818b00de07644b5406f816a1e1c1f08976807f02d42b18011016a158c0b0803f00bb02d41bc84110ac6005c10180670c5e032c5928435031500fe05a823d0ac5005e00b808100ba00fa00bc08105ae0de400b405d8102017403782d706f2072c0e8406f80ba188423f80190626004418e85d700b901ae00092c880bb02d45a9404b8096080c1b0405982d237c2023ca33008e0164248862e80b300442478a3a808f12cc249873b01be1a6c3be804713fe01ac0688a0f052228a402c8cb7029e01bc0b3812903be1c24913805d2461034648e84b30e761a6c3be804713fe01ac24980d1147101ae24982f5196e24740358a0e808f011c6f2406ba1e601ac09f85bf01a628e206fca0b143200441908a3a81a312cc39d877d0daa1a6c0a58ceb21e643a48a280d3245200bc07588f4808f0044196403b81a2004406f803b091e011a06fc279007700ec068848102e6073c0d084f502862502068c1ab0902034442980df112603a414189d681d3181424985590c69037e05a8a5081a3120424888610c0a037c31a894b080a03a404188ff0faa1f5c068894481d318d4141894a81bf2ba447f894b080a0fd44a280e112961f543eb80d10105037605a804114c22b1c00880dd23064984368913510250376530849303c202d40208ac70022019c0748cc1021644d406e80b501bd03a605a8ac70022019c930913501ba037e0338271133d03764f1832113e1009605a802480eb14cc03a40d98c1e1eba01cc14f0071009e10e802680f302e403c406d8c1e01b2067c20b0925032689a81710b720c42062c3310571030626c817e8157019c92140a98bce21e204fcdf102d20b4a048c7350435023648092570bd2179c3a4408ba4de17344214083810602d456140858e761ce434d869f02b206a40c6408393b609cc4d9407d8f9647c2021c3790085005e00b810080f302d403e40758a7a255a02dc06700b501b6117831280d30004821920d03f100ce1fc803280ab069451e806c80a303143a5818280932a5c81489488087002c1be8100806700cc225844300160692019c44308620dc40198043009210c4221915b00ce002c1b8837d02020ff420480df04b501262218431001613c42da824f0ac1010e2cc8a6b08ee11ec0df87930eb100ce033800b06e200cc0218599049e09dc09682f107dd010e01982570886002c1be810101d22af406e849503ea220443788ed11ca23cc45d814d0bc21ffc13184848067019c22184490016083c1be81010812093c31b400b86fa110c005400f80f2476c5e3400b802e002c021837106f200cc2cc844b06c6023403f843120ba030c0608181010a00248c182af00923aec7988d511e860754028802f001d0126033833880670de400b803306520dc42bf8097089613e421885e500ea06c4108403380660de400b800b008611241b8844b09f241dc1188637059a0a6c1fe8f451e96186c13a403386f2005c005804306e2087c27c803307fa040c415895b0122106a019c00b0892005c1bc8f45098a18dc24140178066002c224837106f2112c22184310d32245c00b841d0c6e40a412b8f451e760eac7a84033889208d200bc47b08f2194404b87110bc9002e0058449027e020a005c04308920dc4041820b088613e41bc82170862000428581f1230608fc31b800b0652422405f8bc710ea00cc0428257002e3e347cb8ed71f66015474e400b808611240009183088613e431b83790106) (q (ReplayFast.packedGroup 6 0x2e600192a6816f000c28540b580060d02058c003196d02be001815c8143000c8c3409d80062f1a04cc0032505024e00192888123000c7e5408d800623e2044c003017d020600180c280ff000c45a407d8006231a03cc003119501de001886c80e7000c4444071800621ca036c003115d01a600188d880b7000c43b40518006226a027c0031161012e00188be808f000c45140438006226201fc00311f900f600188f6802f01bc00b80670032159a012c03d004a0064411857b0132044c2e9403d80e6009201dd1ad104500de00c858e803b0fe400f400580324582001c01d0006020400280690201007600e80b5000600fa01ac019104500861bf801f8b32006600f840f00de13cc00c801f00ee30b200fc02106fe00841be806f00ba13cc06e801f185900ae0338ff080430154037805d004216442c9807f01ba032c0fb805d017a01bc27980b5005613cc2b280db1646056c28685eb0ffa126c33582de8057159429887e5127900861c0801980ba0dc41b9806f003213cc2b280dd003f14c445b40198cc215f41b8805d211a0ddc05e400380060064006801d802e00147a34019800a007400180170032085c7a340198102005c00c821e800702d400f80030086020400280350701007e00f801d0102005c00cc13f000a39d405881d903ba106401581c7003214e4179401f803a02e402180050102245c0588017016a094c0ec8785082a11c488d401d81020404002c01d0c9e011c00b8005003e00ec0258021007a05e402281452066045c08a8963006d012e002803b240600f601d801f000a0c04025403b808e02040e780b922663a8c06a80d7007a001400f80470102007432780b91d4644cc06a8017007601143cb403b83de00de2668bd4803f007c023808103b600ec01b80b92266401c06a80d702820b0a01bc0370077020400e864f0c8e00ec09f8093009e001417391a7030d00de040801d0c9e191c01d813f0126011c0ee8657006e00144c1838500da0c4c6098ea28077007432b8647006e00140c8401f808e007c05c801d0c9e0014129803b004201f48fd83128077007432b8047003e094c2d98005007603c407c811f016202e405b864f0c8e005c0408093030e087c0ee83130fe6137c091853e8077007432b8647006e001404081910849008600280371305007e00b8047082210bc4208020803b007401b80b50cc50076040801d003e011c01d91330a36005c1bc8fda807b03a40ce401f810200142128445003d00ee00f8037000a2dd42088017008e0074420401f803a005c1bc8579003a011c00b825b003e028420883a08043005c1bc8578803f0074023801706f215e429e825a803b007400f80470172001401b8983016202dc0788081088a008418082fb0bbe258c0f14021802e0de401e8020803f007400f8047017200dc00b8379007600f602380b9000a00dc4c18c1323e100ee2508021a03e252200fc04701e202e400280f9018202c405b8037002e0de4040813f007a177c0b5898302fa128480f8021044500760028037197e007c040804f099a011c05c8005006e005c00e822f1305007e01d84cd09a6011c07880b9000a03e405880b7006e005c04080b5046204fc3f981bd0cc610ec0dc84d3021e03643068229003e082201dc037000a32fa01bc037000a0c0417d803b0032011c040805b00a2320a01bc037008e0e4c01d8005004211340044037808e076c208803b002e0de42198445009200dc30287b2806f0de400b80470726020401d8445016a001454b82530b9a0fe401b80fb14ba16fc46785e30bde1e0439f84b70ef5016e00b85388077104401d8017000a016c31b8499073a0e7c2668b7e80b7020400284250076011c00b800506f20e4c7ed845900970084004403b802e18dc01d84810932011c040813f0726082c0258017000a0de41fc80e11fb611640048373096214a439b870300ae0adc28780b501c2014c2c484bf150e254454540579eb23cbc1d88f40807719b401d8499008e005c814825a80a3054c044404b8096004405a8005104e03444b481311341012e00b804b06ce0022025c0050b0d011e0028233016a011c00885b6808f0014119833100b5001602385d7008e001402e8637088e03d4002c37900e2005c208800500f2096a002c017008e012c03886370822079c0f280510a12001404080b501e203e4058902d06e6111c02b8009023a00a424c839f011a1444063829710750236023823f000a01443098379010202d40f9801f011a024407791a912d61adc06f8281025e1e247914091816a000c0418a510d6e09ec13989a680e3124c028c08100a2000410f405180a20014000809080a30144023925703b200140bd405186f2005c03881df03b200040238411000a18dc24c919500a23f6a048c411002e0de404e80798cda3f6a038c5d7008f011c0ec807101ce001405a845280e301c405a800303b2011a038c281016a082c002845304de29c2023c00500ce18bc19b805a800b000403380f3015e024403c801100b602d40238547000a123c7a880a507f21e8439c86ff07a601c476081d50102355c1bc8f2d0062064c24980cf039e038420880d30ade107c82a8e83071242340af86d31e6e04242ca4071810203dc10f81df0122073c040807102e204e40af80f104da12bc10340f78122124a067c091019d) (ReplayFast.packedGroup 5 0xcc4490807680730004018c01900e63f6c010821f003e0e0c01881d907f210ec05584b70e6e1c0c061803921d2077c0f0803500e6019c002804300ca14140fe85fd01961114223842f052a137c1cd810d018d00c621d8035003200c4032866d04b600b2018c07300323f6a016c067002a0cc4036806704e23392015c9f121ca289200ec01f06f2007c0298019003a0dcc01680b70416085c015401d80320074032805301d619b4035402d80ca007404a80532042076465f81c2803b0374033805300320074026809e803b019400c801d0cda00b200ec01d0796007c029820b0b0a0dfc1bc8d611d96085c1258e8c803b006400e8ee4805b01cc075401d803a021c0c0801f041600641bf83731afe3e54072802d015a48040f4401d803a007c023837f0061011e00f801906f203aa018c0650cda019c3178383003216140238df11a0e01646d38dcd0a4e00c419b8788808f18bc05380d300a2011c248912521c9014e010820b0032019403c80530cda01c405283cd01060f340528d551d7e44247a78f4d005a03940ea808708a208042ca81110011020e88484371e9d01c6032807900a601c40ec8083072636f40099021001232fc7ab8619056e033a041c06500f2014c336807103b6006412d807f812e022203cc0191ea901c6038807386f2007a038c0dd00324422015c0531f2a3b947d2802b1d51015604d8060802f01546a8801706f2352a02ac0171a9601541fc800b0441005e03880171aad01c603883c71aa501c60388073016a353a038c35300e101ce1a9807100e60f1c6a980b71a5609242938a2f09d60d54373876122da11146ac40738b123552038c5411235016e0ed8fd101110136221804c809f007c057404b8032165a021c01924c100f627489428077083449e403780f20cc401e400d814202fc2e2808c800f001c138800704de00dc0574007892602bc00c8043000e013c198804b011643b2003c043015e00642e7804b24c200ec006800701de0c8419b861900fe016c07e8f5704263562021c27f007726bc03980af01aa00ec02180af003226bc0418071127e496439d869b0daa1df419889a51212028c19089a713524984948407180760cdc021403b802201c40578019135e01cc032803b13561204066840101da029c2588909252a055c04240d5880201944d54071927e09c40384065881e007a021c9b504e2010a001c00300c9023e001808e80c3000c030400f8006003a069c00315c5017e001805e818b000c062401b8006006a068c00305c9004e0018012819f000c17040c780060b7a055c0030155030e00185528183000c5e940bf8006219205ec00313ed)))) (q (q (ReplayFast.packedGroup 4 0x4c01080150016005401280430876012c0328023043e0104002842f002e128403f800e802f006400e8023002a10ec06e804b00ca087c00284450946017c217818109362dc400b8009205204240178057056e0854796803d1e4d001600a80dd03b2010405b81f3003e0094002804307f2006401580b3226a012446f88110e4612dc5b89045055a1cec56b826507c21f3a015c20b00b600ea011c01f06e610ec02581c3009a10cc0118001002a0204012805b1305008e00a8025036241840008023016600b2011c015004a008c01680bb133a0b0a00ac065003200c401c80010056210400a402b8062000421d8035006e006400f83f900720e0c21d803500ce12dc19887370e0621040154039807210ec01a8585007e038c01bc33114da00da01fc01f07f210ec25b803500ce0144198831b007e27c4138806c807f1cdc381873b0e4a011c018803905f610ec0258035000a010c00f83f90032085c0ed81dd00a609c405c803f00d21da406c80a90dae137c288835706d6457c6eb8aa480a729cc52b80d90152137c288835722be298a028c01f07f200c421d804b096e1cec392804700720bec00c80730af2120401a8005002a233c0678217018a076c0ee80d90e4202a436b84df0a220d5c1b5915f15062914549807c808f00e421d803501a2) (ReplayFast.packedGroup 3 0x4010402987da0152013c00304b500361bf800d009d00960ec8020801b002c006837f06fa01bc488807b004d0036001800a800b00140064023800a023a00dc0050035008600280a0803f001404c401d800a024a00cc0050121005e002808c802b00144c9400b800a02c2001c00b0022001c0208253013a14bc00881d9000a028400d83230005003e00280be8017001c0ec800b000a028400780be80170054059800b000e07740ec825304b247c441280c9226a05c486c92b509be194432780050082004c006899d00ae085c28883690b160d9403080290332047200ac005000e076405e400f864a000a002c007002a)) (q (ReplayFast.packedGroup 2 0xde40d28a3d0c6e018c06082830029001600c801f00460be400281310022006a003c025000d0016157800480430abc20c400982620024009c00b002607640034013888e112c00980cb0016008400884470896004c02e845507f200140114021888e112c009805d0af2011421a8a4d0f8a009c21691dc8003) (q (ReplayFast.packedGroup 1 0x76c0ee80210006003453e806f004e004400e8017003e0064002915d07f204c403a838112ae006c35e8029195a1484423829f0e41004622180330892) (ReplayFast.packedGroup 0 0x160004003801d0012006c1c98331001d000600980010806)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30867 : (runProg 6 (evenMask 217) (s30867,get4 s30867 0) p30867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h30 h32 h38 h82 h87 h88 h94 h96 h100 h102 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u28 := (R u32 (R u30 (R u24 Z1617 24) 30) 32)
  have u16 := (R u32 (R u30 (R u24 Z1620 24) 30) 32)
  have u64 := (R u32 (R u30 (R u24 Z1621 24) 30) 32)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s30867 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4268,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z964 u81 81) u87 87),(R Z5338 u124 124),(R (R Z964 u81 81) u87 87),(R (R Z964 u81 81) u87 87)⟩,⟨Z2039,Z6423,Z2039,Z2039⟩,⟨(R u127 Z3151 127),Z7072,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u100 Z186 100),Z4765,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5531,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2348,Z6600,Z2348,Z2348⟩,⟨Z3357,(R (R Z7340 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z402 u88 88),(R Z4905 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z6016,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2597 49),Z6724,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3675,Z7604,Z3675,Z3675⟩⟩,⟨⟨Z671,(R Z5136 u124 124),Z671,Z671⟩,⟨(R (R u100 Z1867 100) u116 116),Z6147,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u127 Z2849 127),Z6883,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3863,(R Z7766 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4364 u87 87) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5394,Z1023,Z1023⟩,⟨(R Z2104 u42 42),(R Z6464 u28 28),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3208,Z7105,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z239 65),Z4787,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1277,Z5706,Z1277,Z1277⟩,⟨(R (R Z2398 u102 102) u112 112),Z6630,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3460,Z7381,Z3460,Z3460⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4952 u76 76) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z6051,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R Z2671 u36 36),Z6770,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3716,(R Z7643 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R Z720 u94 94),(R Z5206 u124 124),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1920 u102 102),Z6244,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6934 u28 28),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3954,(R Z7812 u116 116),Z3954,Z3954⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4628 u107 107),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u30 (R u24 Z1078 24) 30),(R Z5419 u87 87),(R u30 (R u24 Z1078 24) 30),(R u30 (R u24 Z1078 24) 30)⟩,⟨(R u106 Z2172 106),Z6538,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3242 63),Z7136,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z296 u102 102),Z4813,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u82 Z1322 82),Z5879,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u49 Z2515 49),(R Z6662 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3525,(R Z7432 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u106 Z503 106),Z5059,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1659,Z6079,Z1659,Z1659⟩,⟨Z2753,Z6812,Z2753,Z2753⟩,⟨Z3763,(R Z7666 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z749 79),(R Z5252 u107 107),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1938 38),(R Z6284 u116 116),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2966,(R Z6981 u28 28),Z2966,Z2966⟩,⟨(R Z4060 u76 76),Z7842,(R Z4060 u76 76),(R Z4060 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4724 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1135 24),(R (R Z5496 u87 87) u107 107),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2300,Z6567,Z2300,Z2300⟩,⟨(R u127 Z3292 127),(R Z7170 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z353,Z4882,Z353,Z353⟩,⟨Z1376,(R Z5982 u28 28),Z1376,Z1376⟩,⟨Z2541,(R Z6702 u116 116),Z2541,Z2541⟩,⟨Z3620,(R Z7483 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z621 15),(R Z5086 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1788 u36 36),Z6110,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2802 u102 102),(R Z6845 u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3813,Z7740,Z3813,Z3813⟩⟩,⟨⟨(R u82 Z905 82),(R Z5314 u87 87),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z2001,Z6334,Z2001,Z2001⟩,⟨(R u63 Z3024 63),Z7018,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4300 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z969 u81 81) u87 87),(R Z5346 u107 107),(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,⟨(R u38 Z2046 38),Z6436,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3162 127),Z7076,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4769 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1254,(R Z5577 u112 112),Z1254,Z1254⟩,⟨(R u38 Z2356 38),Z6607,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3375,Z7354,Z3375,Z3375⟩⟩,⟨⟨Z406,(R (R Z4922 u76 76) u87 87),Z406,Z406⟩,⟨(R u30 Z1455 30),Z6022,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u113 Z2633 113),Z6729,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3686,Z7614,Z3686,Z3686⟩⟩,⟨⟨(R u30 Z690 30),(R Z5183 u112 112),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u38 Z1875 38),(R Z6158 u116 116),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u24 Z2872 24),Z6891,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3875,Z7772,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4404,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1046,(R Z5405 u107 107),Z1046,Z1046⟩,⟨(R u106 Z2115 106),(R Z6472 u28 28),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3215,(R Z7110 u28 28),Z3215,Z3215⟩⟩,⟨⟨(R u38 Z263 38),(R Z4795 u112 112),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1285 u81 81),(R Z5832 u112 112),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6639,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3465,(R Z7395 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z459,(R (R Z4965 u76 76) u87 87),Z459,Z459⟩,⟨(R u30 Z1509 30),(R Z6056 u28 28),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u49 Z2719 49),Z6780,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3722,(R Z7648 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z731 15),(R Z5210 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1926 38),Z6255,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2932 49),Z6945,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z3992 u87 87),Z7817,(R Z3992 u87 87),(R Z3992 u87 87)⟩⟩⟩,⟨⟨⟨Z88,Z4648,Z88,Z88⟩,⟨(R u30 Z1085 30),(R (R Z5427 u87 87) u112 112),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6544,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3250 127),Z7148,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z300,Z4821,Z300,Z300⟩,⟨(R u82 Z1329 82),Z5955,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u49 Z2524 49),Z6668,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3553,Z7449,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z513 15),(R Z5069 u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6088,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2769 38),Z6817,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3771,(R Z7671 u28 28),Z3771,Z3771⟩⟩,⟨⟨(R u79 Z754 79),(R Z5286 u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1942 38),Z6292,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2989 u42 42),Z6995,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨(R (R Z4100 u76 76) u107 107),(R Z7852 u116 116),(R (R Z4100 u76 76) u107 107),(R (R Z4100 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨Z139,(R Z4735 u76 76),Z139,Z139⟩,⟨(R u32 (R u24 Z1184 24) 32),(R (R Z5503 u87 87) u112 112),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2317,Z6575,Z2317,Z2317⟩,⟨Z3319,Z7300,Z3319,Z3319⟩⟩,⟨⟨(R u24 Z369 24),(R Z4893 u107 107),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1387,Z5992,Z1387,Z1387⟩,⟨(R u49 Z2546 49),(R Z6707 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3637,(R Z7568 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5098 u87 87) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u100 Z1801 100),(R Z6122 u28 28),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2806,Z6859,Z2806,Z2806⟩,⟨Z3829,Z7746,Z3829,Z3829⟩⟩,⟨⟨(R u82 (R Z911 u81 81) 82),(R Z5322 u87 87),(R u82 (R Z911 u81 81) 82),(R u82 (R Z911 u81 81) 82)⟩,⟨Z2007,Z6344,Z2007,Z2007⟩,⟨(R u127 Z3062 127),(R Z7024 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4176 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4312,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z980,Z5351,Z980,Z980⟩,⟨(R u100 Z2063 100),Z6448,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3166 127),Z7081,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4778 u107 107),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1262,(R Z5583 u112 112),Z1262,Z1262⟩,⟨(R u38 Z2363 38),Z6616,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3413,Z7361,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4937 u76 76) u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1494 u94 94),Z6027,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2645 u116 116),Z6738,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3691,(R Z7620 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z704,(R Z5189 u112 112),Z704,Z704⟩,⟨Z1887,Z6163,Z1887,Z1887⟩,⟨Z2888,Z6900,Z2888,Z2888⟩,⟨Z3883,Z7781,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4452,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1059,Z5411,Z1059,Z1059⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z6483 u28 28) u116 116),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z3225 u94 94),(R Z7116 u28 28),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z276,(R Z4799 u87 87),Z276,Z276⟩,⟨(R u30 Z1294 30),(R (R Z5857 u107 107) u112 112),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2476 u16 16) u44 44),(R Z6644 u116 116),(R (R Z2476 u16 16) u44 44),(R (R Z2476 u16 16) u44 44)⟩,⟨Z3501,Z7421,Z3501,Z3501⟩⟩,⟨⟨Z471,(R (R (R Z5043 u76 76) u107 107) u112 112),Z471,Z471⟩,⟨(R u32 (R u30 Z1513 30) 32),Z6067,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u113 Z2732 113),Z6786,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3742,(R Z7653 u28 28),Z3742,Z3742⟩⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),(R Z5219 u87 87),(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨(R u38 Z1930 38),Z6264,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2947 113),Z6969,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z4032,(R Z7827 u116 116),Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4688 u107 107) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u30 Z1096 30),(R Z5440 u87 87),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R u106 Z2180 106),Z6556,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3254 127),Z7152,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4825,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5960,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u113 Z2528 113),(R Z6690 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3566,Z7457,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z550 79),Z5074,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6095,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2783,(R Z6822 u28 28),Z2783,Z2783⟩,⟨Z3794,(R Z7683 u28 28),Z3794,Z3794⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5303 u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u38 Z1947 38),Z6311,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u106 Z3001 106),Z7000,(R u106 Z3001 106),(R u106 Z3001 106)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨Z162,(R Z4750 u76 76),Z162,Z162⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5507 u87 87),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2329,Z6587,Z2329,Z2329⟩,⟨Z3324,Z7322,Z3324,Z3324⟩⟩,⟨⟨Z383,Z4897,Z383,Z383⟩,⟨Z1392,Z6000,Z1392,Z1392⟩,⟨(R u113 Z2573 113),Z6712,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3644,Z7589,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z647 79),(R Z5109 u107 107),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6132,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2815 63),(R Z6866 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3845,(R Z7751 u116 116),Z3845,Z3845⟩⟩,⟨⟨(R u82 (R Z915 u81 81) 82),(R Z5326 u87 87),(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨Z2025,(R Z6404 u28 28),Z2025,Z2025⟩,⟨(R (R (R Z3096 u28 28) u44 44) u64 64),(R Z7034 u116 116),(R (R (R Z3096 u28 28) u44 44) u64 64),(R (R (R Z3096 u28 28) u44 44) u64 64)⟩,(R Z4240 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4349 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z999 82),Z5360,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2083,(R Z6458 u28 28),Z2083,Z2083⟩,⟨(R u30 Z3195 30),Z7100,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u65 Z232 65),Z4783,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1268,(R Z5683 u112 112),Z1268,Z1268⟩,⟨(R u106 Z2380 106),Z6623,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3432,Z7373,Z3432,Z3432⟩⟩,⟨⟨(R u65 Z440 65),(R Z4947 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1499,Z6038,Z1499,Z1499⟩,⟨Z2658,Z6747,Z2658,Z2658⟩,⟨Z3701,Z7629,Z3701,Z3701⟩⟩,⟨⟨Z712,Z5196,Z712,Z712⟩,⟨Z1913,Z6168,Z1913,Z1913⟩,⟨(R (R Z2908 u88 88) u116 116),Z6923,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,⟨Z3902,(R Z7800 u116 116),Z3902,Z3902⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4496,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1072 u81 81) u87 87),(R Z5415 u124 124),(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩,⟨(R u106 Z2168 106),(R Z6492 u28 28),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3229 u94 94),Z7130,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z287,(R (R Z4809 u87 87) u112 112),Z287,Z287⟩,⟨(R (R Z1312 u18 18) u28 28),Z5867,(R (R Z1312 u18 18) u28 28),(R (R Z1312 u18 18) u28 28)⟩,⟨(R u49 Z2509 49),Z6651,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3517,(R Z7426 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z491,(R (R (R Z5052 u76 76) u112 112) u124 124),Z491,Z491⟩,⟨(R u30 Z1519 30),Z6072,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2743 113),Z6792,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3759,(R Z7660 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z745 79),(R Z5231 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1934 38),Z6272,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2956 113),(R Z6975 u28 28),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z4040,(R Z7831 u116 116),Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1121 82),(R (R Z5484 u87 87) u112 112),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2204,Z6562,Z2204,Z2204⟩,⟨(R u127 Z3258 127),Z7157,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4848,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,Z5970,Z1369,Z1369⟩,⟨(R u113 Z2534 113),Z6696,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3579,(R Z7471 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z5082 u107 107),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z1782,Z6100,Z1782,Z1782⟩,⟨Z2794,(R Z6828 u28 28),Z2794,Z2794⟩,⟨Z3800,(R Z7687 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u82 Z901 82),(R Z5309 u112 112),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1983,Z6320,Z1983,Z1983⟩,⟨(R Z3013 u124 124),Z7012,(R Z3013 u124 124),(R Z3013 u124 124)⟩,Z4128⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4754,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5520,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2343,Z6595,Z2343,Z2343⟩,⟨Z3351,(R Z7333 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z394,(R Z4901 u124 124),Z394,Z394⟩,⟨(R (R Z1442 u96 96) u124 124),Z6007,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6719 u28 28),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3651,(R Z7594 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z658 79),(R Z5113 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6140,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u127 Z2834 127),(R Z6878 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3854,Z7757,Z3854,Z3854⟩⟩,⟨⟨Z941,(R Z5334 u107 107),Z941,Z941⟩,⟨Z2030,Z6416,Z2030,Z2030⟩,⟨(R u63 Z3128 63),Z7055,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4284,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z965 u81 81) u87 87),Z5339,(R (R Z965 u81 81) u87 87),(R (R Z965 u81 81) u87 87)⟩,⟨Z2040,Z6424,Z2040,Z2040⟩,⟨(R u127 Z3152 127),Z7073,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4766 u124 124),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5560 u107 107),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u38 Z2350 38),Z6602,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3359,(R Z7341 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z403 u88 88),(R Z4916 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1447,(R Z6018 u116 116),Z1447,Z1447⟩,⟨(R u49 Z2598 49),Z6725,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3680,Z7610,Z3680,Z3680⟩⟩,⟨⟨(R u30 Z677 30),Z5137,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨(R Z2855 u87 87),Z6886,(R Z2855 u87 87),(R Z2855 u87 87)⟩,⟨Z3866,(R Z7767 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4368 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R Z5395 u124 124),Z1025,Z1025⟩,⟨(R Z2105 u42 42),(R Z6466 u28 28),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3209,Z7106,Z3209,Z3209⟩⟩,⟨⟨Z244,Z4791,Z244,Z244⟩,⟨Z1280,(R (R Z5824 u107 107) u112 112),Z1280,Z1280⟩,⟨Z2401,Z6631,Z2401,Z2401⟩,⟨Z3462,Z7382,Z3462,Z3462⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4962 u76 76) u87 87) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1506 30),Z6052,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2700,Z6775,Z2700,Z2700⟩,⟨Z3718,(R Z7644 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R Z721 u94 94),Z5207,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1922 u102 102),(R Z6246 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2921 49),Z6936,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R Z3976 u76 76),Z7813,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1079 24),(R Z5423 u87 87),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6539,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R (R u63 (R Z3247 u31 31) 63) u64 64),Z7143,(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),Z4814,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u82 Z1323 82),Z5923,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u49 Z2516 49),(R Z6663 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3536,Z7445,Z3536,Z3536⟩⟩,⟨⟨(R u106 Z504 106),Z5061,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6080,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2756 38),Z6814,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3764,(R Z7667 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z750 79),(R Z5254 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1939 38),Z6286,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2976,Z6992,Z2976,Z2976⟩,⟨(R (R Z4064 u76 76) u87 87),(R Z7849 u116 116),(R (R Z4064 u76 76) u87 87),(R (R Z4064 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4732 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1139 24),(R (R Z5498 u87 87) u107 107),(R u24 Z1139 24),(R u24 Z1139 24)⟩,⟨Z2301,Z6568,Z2301,Z2301⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7171 u116 116),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4890 u107 107) u112 112),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1377,(R Z5984 u28 28),Z1377,Z1377⟩,⟨(R u49 Z2542 49),(R Z6703 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3632,Z7485,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z622 15),Z5087,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1789 u36 36),Z6111,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2803 u102 102),Z6846,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3814,Z7741,Z3814,Z3814⟩⟩,⟨⟨(R u82 Z906 82),(R Z5315 u87 87),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2002,Z6336,Z2002,Z2002⟩,⟨(R u63 Z3025 63),(R Z7019 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4304,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z5347,Z970,Z970⟩,⟨Z2050,(R Z6438 u116 116),Z2050,Z2050⟩,⟨(R u127 Z3163 127),Z7078,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4770,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1257,Z5578,Z1257,Z1257⟩,⟨(R u38 Z2357 38),Z6608,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3378,Z7355,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z408 1),(R Z4925 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1490,Z6023,Z1490,Z1490⟩,⟨(R u113 Z2634 113),Z6730,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3688,(R Z7615 u116 116),Z3688,Z3688⟩⟩,⟨⟨(R u30 Z691 30),Z5184,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u38 Z1879 38),(R Z6159 u116 116),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u24 Z2875 24),Z6893,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3880,Z7775,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z35,(R Z4408 u112 112),Z35,Z35⟩,⟨Z1048,(R Z5407 u107 107),Z1048,Z1048⟩,⟨(R u106 Z2116 106),(R Z6478 u28 28),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3217,(R Z7111 u28 28),Z3217,Z3217⟩⟩,⟨⟨(R u38 Z267 38),Z4796,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1286 u81 81),(R (R Z5833 u112 112) u124 124),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6640,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3467,Z7397,Z3467,Z3467⟩⟩,⟨⟨Z460,(R Z4967 u76 76),Z460,Z460⟩,⟨(R u30 Z1510 30),Z6062,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2724,(R Z6781 u28 28),Z2724,Z2724⟩,⟨Z3724,(R (R Z7649 u28 28) u116 116),Z3724,Z3724⟩⟩,⟨⟨(R u15 Z732 15),(R Z5214 u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1927 38),Z6256,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2940 113),(R Z6959 u28 28),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3996,(R Z7820 u116 116),Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4676 u107 107),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1086,(R Z5428 u87 87),Z1086,Z1086⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6547,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3251 127),(R Z7149 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4822 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u82 Z1334 82),Z5956,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u113 Z2525 113),Z6670,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3557,(R Z7450 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z518 15),Z5070,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6090 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u38 Z2773 38),(R Z6819 u28 28),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3773,(R Z7672 u28 28),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z755 79),(R Z5288 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1943 38),Z6298,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2990 u42 42),Z6997,(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4736 u76 76) u87 87),Z141,Z141⟩,⟨(R u24 Z1185 24),(R (R (R Z5504 u87 87) u112 112) u124 124),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2318,Z6576,Z2318,Z2318⟩,⟨Z3320,(R Z7304 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u24 Z372 24),(R Z4894 u112 112),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1388,Z5995,Z1388,Z1388⟩,⟨(R u49 Z2547 49),(R Z6708 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3639,(R Z7576 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z634 15),(R Z5099 u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1810,(R Z6124 u28 28),Z1810,Z1810⟩,⟨(R u63 Z2808 63),Z6861,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3830,Z7747,Z3830,Z3830⟩⟩,⟨⟨(R u82 (R Z912 u81 81) 82),(R (R Z5323 u87 87) u112 112),(R u82 (R Z912 u81 81) 82),(R u82 (R Z912 u81 81) 82)⟩,⟨Z2015,Z6346,Z2015,Z2015⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z7031 u116 116),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4316 u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z989 24),Z5355,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2066,(R Z6454 u28 28),Z2066,Z2066⟩,⟨Z3177,(R Z7095 u28 28),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z225 65),(R Z4780 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1264,(R Z5584 u124 124),Z1264,Z1264⟩,⟨Z2364,(R Z6618 u116 116),Z2364,Z2364⟩,⟨Z3417,Z7368,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z426 1),(R Z4938 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1495 u94 94),Z6028,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2652,Z6741,Z2652,Z2652⟩,⟨Z3696,Z7621,Z3696,Z3696⟩⟩,⟨⟨Z706,Z5191,Z706,Z706⟩,⟨Z1891,Z6164,Z1891,Z1891⟩,⟨Z2899,Z6917,Z2899,Z2899⟩,⟨Z3885,Z7792,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4464 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1069,(R Z5412 u112 112),Z1069,Z1069⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6486 u28 28),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z3226 u94 94),(R Z7117 u28 28),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z281,(R Z4800 u87 87),Z281,Z281⟩,⟨(R u30 Z1295 30),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z6647,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3505,Z7422,Z3505,Z3505⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z5047 u76 76) u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u32 (R u30 Z1514 30) 32),Z6068,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u113 Z2733 113),Z6789,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3745,(R Z7656 u28 28),Z3745,Z3745⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5220 u87 87) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1931 38),Z6267,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2952 113),Z6970,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z4036 u112 112),Z7828,(R Z4036 u112 112),(R Z4036 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4692 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z1108 82),(R Z5442 u87 87),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u106 Z2181 106),(R Z6558 u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3255 127),Z7154,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4835,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5966,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u113 Z2530 113),(R Z6691 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3572,(R Z7465 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z555 79),Z5075,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1712,Z6096,Z1712,Z1712⟩,⟨Z2788,(R Z6825 u28 28),Z2788,Z2788⟩,⟨Z3795,(R Z7684 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5304,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1948 38),Z6312,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u106 Z3008 106),Z7005,(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4751,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R Z5508 u87 87) u124 124),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2330,Z6588,Z2330,Z2330⟩,⟨Z3325,Z7326,Z3325,Z3325⟩⟩,⟨⟨Z386,(R Z4898 u112 112),Z386,Z386⟩,⟨Z1393,Z6002,Z1393,Z1393⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6713,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3645,Z7590,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z648 79),Z5110,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6135,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u63 Z2820 63),Z6867,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3847,Z7752,Z3847,Z3847⟩⟩,⟨⟨Z917,Z5327,Z917,Z917⟩,⟨Z2027,Z6410,Z2027,Z2027⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7035 u116 116),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4352 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,(R Z5361 u124 124),Z1004,Z1004⟩,⟨Z2095,(R Z6459 u28 28),Z2095,Z2095⟩,⟨(R u30 Z3196 30),Z7101,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4784 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1271,(R (R Z5694 u107 107) u112 112),Z1271,Z1271⟩,⟨(R u106 Z2381 106),Z6624,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3434,Z7375,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4948 u76 76) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z6040,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2665,Z6764,Z2665,Z2665⟩,⟨Z3703,(R Z7630 u116 116),Z3703,Z3703⟩⟩,⟨⟨Z715,Z5200,Z715,Z715⟩,⟨Z1917,Z6234,Z1917,Z1917⟩,⟨(R (R Z2910 u88 88) u116 116),Z6925,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3918,Z7801,Z3918,Z3918⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4504,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1074 u81 81),Z5416,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u106 Z2169 106),Z6534,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3237 63),Z7133,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z290,(R Z4810 u87 87),Z290,Z290⟩,⟨(R u82 Z1316 82),(R Z5868 u124 124),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u49 Z2511 49),Z6652,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3519,(R Z7427 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z5053 u76 76) u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u30 Z1525 30),Z6074,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u113 Z2744 113),Z6808,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3760,(R Z7663 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z746 79),Z5232,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1935 38),Z6280,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2958 113),(R Z6978 u28 28),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4044 u124 124),Z7832,(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4712 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5485 u87 87),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2212 u44 44),Z6563,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3260 127),Z7159,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4879 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,Z5971,Z1370,Z1370⟩,⟨(R u113 Z2535 113),Z6698,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3598,Z7472,Z3598,Z3598⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z5083,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1783,Z6106,Z1783,Z1783⟩,⟨Z2797,Z6840,Z2797,Z2797⟩,⟨Z3803,Z7733,Z3803,Z3803⟩⟩,⟨⟨(R u82 Z902 82),(R Z5310 u124 124),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1984,Z6323,Z1984,Z1984⟩,⟨Z3018,(R Z7013 u116 116),Z3018,Z3018⟩,(R Z4132 u87 87)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4755,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5526 u107 107),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2344,Z6596,Z2344,Z2344⟩,⟨Z3352,(R Z7334 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z397,Z4902,Z397,Z397⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z6008,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2594,Z6721,Z2594,Z2594⟩,⟨Z3661,Z7595,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z659 79),Z5114,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1857 100),Z6142,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u127 Z2837 127),Z6879,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3858,(R Z7763 u116 116),Z3858,Z3858⟩⟩,⟨⟨Z951,Z5335,Z951,Z951⟩,⟨(R u38 Z2032 38),Z6418,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3136 63),Z7066,(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4292 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z966 u81 81) u87 87),Z5340,(R (R Z966 u81 81) u87 87),(R (R Z966 u81 81) u87 87)⟩,⟨(R u38 Z2044 38),Z6426,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3153 127),Z7074,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z194,Z4767,Z194,Z194⟩,⟨(R u24 Z1205 24),(R Z5562 u112 112),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2351,Z6603,Z2351,Z2351⟩,⟨Z3372,(R Z7342 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4917 u76 76) u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u30 Z1452 30),(R Z6019 u116 116),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2610 49),Z6727,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3682,Z7611,Z3682,Z3682⟩⟩,⟨⟨(R u30 Z688 30),(R Z5168 u112 112),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u38 Z1873 38),Z6155,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2859,Z6888,Z2859,Z2859⟩,⟨Z3868,Z7768,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4392,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,Z5396,Z1044,Z1044⟩,⟨(R Z2107 u42 42),(R Z6467 u28 28),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3211,(R Z7108 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z247,(R Z4793 u107 107),Z247,Z247⟩,⟨(R Z1282 u81 81),(R Z5827 u107 107),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6632,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3463,(R Z7392 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4963 u76 76) u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u30 Z1507 30),(R Z6054 u28 28),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u49 Z2706 49),Z6777,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3719,(R Z7645 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R Z722 u94 94),(R Z5208 u87 87),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1923,(R Z6248 u28 28),Z1923,Z1923⟩,⟨(R u49 Z2926 49),Z6939,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3980,(R Z7815 u116 116),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4636 u112 112),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u24 Z1080 24),(R (R Z5425 u87 87) u107 107),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6540,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3248 127),Z7144,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4818,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1324,Z5947,Z1324,Z1324⟩,⟨(R u49 Z2517 49),(R Z6664 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3546,Z7446,Z3546,Z3546⟩⟩,⟨⟨(R Z506 u76 76),(R Z5067 u107 107),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6086,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2761 38),(R Z6815 u116 116),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3765,(R Z7669 u28 28),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z751 79),Z5255,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1940 38),Z6288,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2978,Z6993,Z2978,Z2978⟩,⟨(R Z4068 u76 76),(R Z7850 u116 116),(R Z4068 u76 76),(R Z4068 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4733 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R (R Z5499 u87 87) u112 112),Z1148,Z1148⟩,⟨Z2302,Z6572,Z2302,Z2302⟩,⟨Z3317,Z7172,Z3317,Z3317⟩⟩,⟨⟨(R u24 Z365 24),(R Z4891 u107 107),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1381,Z5990,Z1381,Z1381⟩,⟨(R u49 Z2543 49),(R Z6704 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3633,(R Z7486 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z630 15),(R Z5088 u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u100 Z1797 100),Z6112,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2804 u102 102),Z6847,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3816,Z7744,Z3816,Z3816⟩⟩,⟨⟨(R u82 Z907 82),(R Z5319 u87 87),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z2004,(R Z6338 u116 116),Z2004,Z2004⟩,⟨(R u63 Z3037 63),Z7020,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4168 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4308 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z976 24),(R Z5348 u112 112),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2055 u36 36),Z6444,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3164 127),(R Z7079 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4771,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1259,Z5580,Z1259,Z1259⟩,⟨Z2358,Z6614,Z2358,Z2358⟩,⟨Z3395,(R Z7359 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u1 Z411 1),(R Z4934 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1491,Z6024,Z1491,Z1491⟩,⟨(R u113 Z2635 113),Z6735,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3689,Z7616,Z3689,Z3689⟩⟩,⟨⟨(R Z693 u16 16),Z5186,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1885,(R Z6160 u116 116),Z1885,Z1885⟩,⟨(R u24 Z2878 24),Z6894,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3881,Z7778,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4420,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1057,(R Z5408 u112 112),Z1057,Z1057⟩,⟨(R Z2135 u107 107),(R Z6480 u28 28),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3220,(R Z7114 u28 28),Z3220,Z3220⟩⟩,⟨⟨Z268,(R Z4797 u124 124),Z268,Z268⟩,⟨(R Z1287 u81 81),(R (R Z5853 u107 107) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6642 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3498,Z7413,Z3498,Z3498⟩⟩,⟨⟨Z462,(R Z4978 u76 76),Z462,Z462⟩,⟨(R u32 (R u30 Z1511 30) 32),Z6063,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u113 Z2727 113),Z6783,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3733,(R Z7650 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5216 u87 87) u107 107),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1928 38),Z6259,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2943 113),Z6961,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z4020,Z7821,Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4680 u107 107) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u30 (R u24 Z1090 24) 30),(R (R Z5429 u87 87) u124 124),(R u30 (R u24 Z1090 24) 30),(R u30 (R u24 Z1090 24) 30)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6548,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3252 127),Z7150,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4823,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1337 u94 94),Z5958,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2526 113),Z6671,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3560,Z7451,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z519 15),Z5072,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6092 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2775,(R Z6820 u28 28),Z2775,Z2775⟩,⟨Z3774,(R (R Z7675 u28 28) u116 116),Z3774,Z3774⟩⟩,⟨⟨(R u79 Z757 79),Z5289,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1944 38),(R Z6302 u28 28),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u106 Z2997 106),(R Z6998 u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨Z152,(R Z4737 u76 76),Z152,Z152⟩,⟨(R u24 Z1186 24),(R (R Z5505 u87 87) u112 112),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2319,Z6579,Z2319,Z2319⟩,⟨Z3322,Z7305,Z3322,Z3322⟩⟩,⟨⟨(R Z375 u16 16),Z4895,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1389,Z5996,Z1389,Z1389⟩,⟨(R u49 Z2549 49),Z6710,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3641,(R Z7577 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z645 79),(R Z5101 u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1817 u107 107),Z6130,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2811 63),Z6862,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3842,Z7748,Z3842,Z3842⟩⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z5324 u87 87),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2016,Z6348,Z2016,Z2016⟩,⟨Z3073,Z7032,Z3073,Z3073⟩,(R Z4184 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4324 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z994 u18 18) u28 28),Z5358,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u100 Z2075 100),(R Z6455 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u30 Z3184 30),Z7097,(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨(R u65 Z226 65),Z4781,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1265,Z5585,Z1265,Z1265⟩,⟨(R u38 Z2368 38),(R Z6620 u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3418,Z7369,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z434 65),(R Z4940 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1496 u94 94),Z6031,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2654,Z6744,Z2654,Z2654⟩,⟨Z3697,(R Z7627 u116 116),Z3697,Z3697⟩⟩,⟨⟨Z708,(R Z5193 u87 87),Z708,Z708⟩,⟨Z1897,Z6166,Z1897,Z1897⟩,⟨(R Z2906 u116 116),(R Z6920 u28 28),(R Z2906 u116 116),(R Z2906 u116 116)⟩,⟨Z3886,(R Z7794 u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4468,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1070 u81 81) u87 87),(R (R Z5413 u112 112) u124 124),(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6488 u28 28),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z3227 u94 94),Z7128,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z284,(R Z4801 u87 87),Z284,Z284⟩,⟨Z1298,(R (R Z5859 u107 107) u112 112),Z1298,Z1298⟩,⟨(R (R Z2478 u16 16) u64 64),Z6648,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3506,(R Z7424 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z483 u42 42),(R Z5050 u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z6070,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u113 Z2738 113),(R Z6790 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3756,(R (R Z7657 u28 28) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z743 79),(R Z5221 u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1932 38),Z6268,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2953 113),(R Z6972 u28 28),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4037,Z7829,Z4037,Z4037⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4696 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1109 82),(R Z5451 u87 87),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u106 Z2182 106),(R Z6559 u116 116),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3256 127),(R Z7155 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4837,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5967,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u113 Z2531 113),(R Z6692 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3575,Z7467,Z3575,Z3575⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z5076,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6098,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2790,(R (R Z6826 u28 28) u116 116),Z2790,Z2790⟩,⟨Z3797,(R (R Z7685 u28 28) u116 116),Z3797,Z3797⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5306,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z6316,Z1977,Z1977⟩,⟨Z3009,Z7008,Z3009,Z3009⟩,Z4121⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4752,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1192 24),Z5509,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2339,(R Z6590 u116 116),Z2339,Z2339⟩,⟨Z3327,Z7330,Z3327,Z3327⟩⟩,⟨⟨Z390,(R (R Z4899 u112 112) u124 124),Z390,Z390⟩,⟨Z1422,Z6003,Z1422,Z1422⟩,⟨(R u113 Z2575 113),Z6716,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3647,Z7591,Z3647,Z3647⟩⟩,⟨⟨(R u79 Z656 79),(R Z5111 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1851 100),Z6136,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z2821 63),Z6868,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3848,Z7753,Z3848,Z3848⟩⟩,⟨⟨Z938,Z5328,Z938,Z938⟩,⟨Z2028,Z6412,Z2028,Z2028⟩,⟨Z3124,Z7036,Z3124,Z3124⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4356 u87 87) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1010 82),Z5362,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2096,(R Z6460 u28 28),Z2096,Z2096⟩,⟨(R u30 Z3197 30),Z7103,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u65 Z237 65),Z4785,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,Z5701,Z1273,Z1273⟩,⟨Z2384,Z6627,Z2384,Z2384⟩,⟨Z3437,Z7379,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z446 65),(R Z4949 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z6042,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2669,(R Z6767 u28 28),Z2669,Z2669⟩,⟨Z3704,(R Z7631 u116 116),Z3704,Z3704⟩⟩,⟨⟨(R Z718 u94 94),(R Z5204 u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1918 u102 102),Z6236,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6930,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,⟨Z3922,Z7802,Z3922,Z3922⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4508 u124 124),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1075 u81 81) u87 87),(R Z5417 u124 124),(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨(R u106 Z2170 106),Z6535,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3238 63),(R Z7134 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z294,(R (R Z4811 u87 87) u124 124),Z294,Z294⟩,⟨Z1317,(R (R Z5869 u112 112) u124 124),Z1317,Z1317⟩,⟨(R u49 Z2512 49),Z6659,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3521,(R Z7430 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u106 Z495 106),Z5057,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6075,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),Z6810,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3761,(R (R Z7664 u28 28) u116 116),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z747 79),(R Z5233 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1936 38),(R Z6282 u116 116),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2961,(R (R Z6979 u28 28) u116 116),Z2961,Z2961⟩,⟨Z4048,(R Z7837 u116 116),Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4716 u112 112) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1130 24),(R (R Z5486 u87 87) u124 124),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2214 u44 44),Z6564,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3261 127),Z7168,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4880,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,Z5978,Z1371,Z1371⟩,⟨(R u113 Z2537 113),Z6699,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3603,Z7473,Z3603,Z3603⟩⟩,⟨⟨Z618,(R Z5084 u112 112),Z618,Z618⟩,⟨(R Z1786 u36 36),Z6107,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2800 u102 102),Z6841,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3810,(R Z7738 u116 116),Z3810,Z3810⟩⟩,⟨⟨(R u82 Z903 82),Z5311,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1990,Z6326,Z1990,Z1990⟩,⟨(R u63 Z3019 63),Z7014,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4136⟩⟩,⟨⟨⟨Z179,Z4756,Z179,Z179⟩,⟨(R u24 Z1198 24),(R Z5528 u112 112),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2345,Z6598,Z2345,Z2345⟩,⟨Z3353,(R Z7335 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z400 u88 88),(R Z4903 u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1444 u76 76) u124 124),Z6014,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u49 Z2595 49),Z6722,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3663,Z7596,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z660 79),(R Z5134 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6143,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2840 127),Z6880,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3860,Z7764,Z3860,Z3860⟩⟩,⟨⟨Z952,(R Z5336 u112 112),Z952,Z952⟩,⟨(R u38 Z2033 38),Z6419,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3138 63),Z7067,(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4296,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u81 81),Z5344,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u38 Z2045 38),Z6434,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3154 127),Z7075,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4768,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,Z5563,Z1235,Z1235⟩,⟨Z2352,Z6604,Z2352,Z2352⟩,⟨Z3373,Z7353,Z3373,Z3373⟩⟩,⟨⟨(R Z405 u88 88),(R Z4920 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u30 Z1454 30),(R Z6020 u116 116),(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u113 Z2632 113),(R Z6728 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3684,Z7612,Z3684,Z3684⟩⟩,⟨⟨Z689,(R (R Z5179 u107 107) u112 112),Z689,Z689⟩,⟨(R u38 Z1874 38),Z6156,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2871,(R Z6889 u28 28),Z2871,Z2871⟩,⟨Z3874,Z7769,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4400 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1045,(R (R Z5404 u107 107) u112 112),Z1045,Z1045⟩,⟨(R Z2108 u42 42),(R Z6470 u28 28),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3214,(R Z7109 u28 28),Z3214,Z3214⟩⟩,⟨⟨(R u38 Z262 38),Z4794,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1283 u81 81),(R Z5828 u112 112),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6638,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3464,Z7393,Z3464,Z3464⟩⟩,⟨⟨Z455,(R (R (R Z4964 u76 76) u87 87) u124 124),Z455,Z455⟩,⟨(R u30 Z1508 30),(R Z6055 u28 28),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u49 Z2707 49),Z6778,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3721,(R Z7646 u28 28),Z3721,Z3721⟩⟩,⟨⟨(R Z723 u94 94),(R Z5209 u87 87),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u38 Z1925 38),Z6254,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2929 49),(R Z6943 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3988,(R Z7816 u116 116),Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4644 u124 124),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u30 Z1084 30),(R Z5426 u87 87),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6543,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3249 127),Z7145,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4820 u107 107),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u82 Z1328 82),Z5954,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u49 Z2518 49),Z6667,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3547,Z7447,Z3547,Z3547⟩⟩,⟨⟨Z512,Z5068,Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6087,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2767 38),Z6816,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3767,(R (R Z7670 u28 28) u116 116),Z3767,Z3767⟩⟩,⟨⟨(R u79 Z753 79),Z5257,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1941 38),Z6290,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2987,Z6994,Z2987,Z2987⟩,⟨(R Z4092 u76 76),Z7851,(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4734 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1155 u31 31),(R Z5502 u87 87),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2316,Z6574,Z2316,Z2316⟩,⟨Z3318,Z7298,Z3318,Z3318⟩⟩,⟨⟨Z366,(R (R Z4892 u107 107) u124 124),Z366,Z366⟩,⟨Z1382,Z5991,Z1382,Z1382⟩,⟨(R u49 Z2544 49),(R Z6706 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3635,Z7488,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z631 15),(R Z5090 u87 87),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u100 Z1798 100),Z6120,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2805 u102 102),Z6856,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3823,(R Z7745 u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u82 Z908 82),(R (R Z5321 u87 87) u107 107),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z2006,Z6342,Z2006,Z2006⟩,⟨(R u127 Z3057 127),Z7021,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4311,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z977 24),Z5349,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u100 Z2062 100),Z6446,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3165 127),Z7080,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4772,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1260,(R Z5581 u112 112),Z1260,Z1260⟩,⟨(R u38 Z2362 38),Z6615,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3412,Z7360,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z414 1),(R Z4936 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1492,Z6026,Z1492,Z1492⟩,⟨(R u113 Z2636 113),(R Z6736 u28 28),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3690,Z7617,Z3690,Z3690⟩⟩,⟨⟨Z702,(R Z5187 u112 112),Z702,Z702⟩,⟨Z1886,Z6162,Z1886,Z1886⟩,⟨(R Z2880 u64 64),Z6899,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3882,(R Z7779 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4448 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1058,(R Z5410 u124 124),Z1058,Z1058⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z6482 u28 28) u116 116),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3224,(R (R Z7115 u28 28) u116 116),Z3224,Z3224⟩⟩,⟨⟨Z275,Z4798,Z275,Z275⟩,⟨Z1288,(R Z5856 u107 107),Z1288,Z1288⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6643 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3500,(R Z7420 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z470,(R Z5001 u76 76),Z470,Z470⟩,⟨(R u32 (R u30 Z1512 30) 32),Z6064,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u113 Z2731 113),Z6785,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3735,(R Z7651 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5218 u87 87) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1929 38),Z6260,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2946 113),(R Z6968 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z4028 u107 107),Z7822,(R Z4028 u107 107),(R Z4028 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4684 u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 (R u24 Z1091 24) 30),(R Z5430 u87 87),(R u30 (R u24 Z1091 24) 30),(R u30 (R u24 Z1091 24) 30)⟩,⟨(R u106 Z2179 106),Z6555,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3253 127),Z7151,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4824 u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1341,Z5959,Z1341,Z1341⟩,⟨(R u113 Z2527 113),Z6672,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3561,Z7452,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z531 15),(R Z5073 u87 87),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6094,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2781,(R Z6821 u28 28),Z2781,Z2781⟩,⟨Z3793,(R (R Z7682 u28 28) u116 116),Z3793,Z3793⟩⟩,⟨⟨(R u79 Z786 79),(R Z5300 u107 107),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1945 38),Z6310,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2998,Z6999,Z2998,Z2998⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4748 u76 76),Z158,Z158⟩,⟨(R u32 (R u24 Z1187 24) 32),(R (R Z5506 u87 87) u124 124),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2326,Z6580,Z2326,Z2326⟩,⟨Z3323,Z7306,Z3323,Z3323⟩⟩,⟨⟨Z380,(R Z4896 u124 124),Z380,Z380⟩,⟨Z1390,Z5998,Z1390,Z1390⟩,⟨(R u113 Z2572 113),Z6711,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3642,Z7588,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z646 79),Z5103,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1845 100),Z6131,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2814 63),Z6865,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3843,Z7750,Z3843,Z3843⟩⟩,⟨⟨(R u82 (R Z914 u81 81) 82),(R (R Z5325 u87 87) u124 124),(R u82 (R Z914 u81 81) 82),(R u82 (R Z914 u81 81) 82)⟩,⟨Z2024,(R Z6402 u28 28),Z2024,Z2024⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7033,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4348 u87 87) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z998 82),(R Z5359 u112 112),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6456 u28 28),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3194,Z7099,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z227 65),(R Z4782 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1267,(R Z5586 u124 124),Z1267,Z1267⟩,⟨(R Z2371 u42 42),Z6622,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3420,Z7370,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z437 65),(R Z4944 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1497 u94 94),Z6032,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2656,Z6746,Z2656,Z2656⟩,⟨Z3699,Z7628,Z3699,Z3699⟩⟩,⟨⟨Z710,Z5194,Z710,Z710⟩,⟨Z1911,Z6167,Z1911,Z1911⟩,⟨(R (R Z2907 u88 88) u116 116),Z6922,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3894,Z7799,Z3894,Z3894⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4492 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1071 u81 81) u87 87),(R Z5414 u112 112),(R (R Z1071 u81 81) u87 87),(R (R Z1071 u81 81) u87 87)⟩,⟨(R u106 Z2167 106),(R Z6490 u28 28),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3228 u94 94),Z7129,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z285,(R (R Z4807 u87 87) u107 107),Z285,Z285⟩,⟨(R u30 Z1307 30),(R Z5865 u112 112),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6650,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3510,(R Z7425 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z5051 u76 76) u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z6071,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u113 Z2739 113),Z6791,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3758,(R Z7658 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z744 79),Z5222,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1933 38),Z6271,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2955 113),(R Z6974 u28 28),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z4039,(R Z7830 u116 116),Z4039,Z4039⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4704 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1112,(R Z5453 u87 87),Z1112,Z1112⟩,⟨(R u106 Z2187 106),(R Z6560 u116 116),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3257 127),Z7156,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4846,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5968,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u113 Z2532 113),Z6695,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3578,Z7470,Z3578,Z3578⟩⟩,⟨⟨Z567,Z5080,Z567,Z567⟩,⟨Z1765,Z6099,Z1765,Z1765⟩,⟨Z2792,(R Z6827 u28 28),Z2792,Z2792⟩,⟨Z3799,(R (R Z7686 u28 28) u116 116),Z3799,Z3799⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5307 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1978,Z6319,Z1978,Z1978⟩,⟨(R u106 Z3010 106),Z7009,(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z4123⟩⟩,⟨⟨⟨Z173,(R Z4753 u87 87),Z173,Z173⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5515 u107 107),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2342,(R Z6591 u116 116),Z2342,Z2342⟩,⟨Z3328,Z7331,Z3328,Z3328⟩⟩,⟨⟨Z392,(R Z4900 u112 112),Z392,Z392⟩,⟨(R (R Z1441 u76 76) u96 96),Z6004,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6718,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3649,Z7593,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z657 79),Z5112,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6139,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u63 Z2826 63),Z6873,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3849,(R Z7756 u116 116),Z3849,Z3849⟩⟩,⟨⟨Z940,Z5332,Z940,Z940⟩,⟨Z2029,Z6414,Z2029,Z2029⟩,⟨(R u63 Z3127 63),Z7053,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4256 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4360 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5393 u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2099,(R Z6462 u28 28),Z2099,Z2099⟩,⟨(R Z3198 u64 64),(R Z7104 u116 116),(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨(R u65 Z238 65),Z4786,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1274,(R Z5704 u112 112),Z1274,Z1274⟩,⟨(R u106 Z2393 106),Z6628,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3452,(R Z7380 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z447 65),(R Z4951 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z6043,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R Z2670 u36 36),Z6769,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3706,Z7632,Z3706,Z3706⟩⟩,⟨⟨Z719,Z5205,Z719,Z719⟩,⟨(R Z1919 u102 102),Z6242,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2912,Z6931,Z2912,Z2912⟩,⟨(R Z3950 u107 107),(R Z7805 u116 116),(R Z3950 u107 107),(R Z3950 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4512,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5418 u87 87),Z1076,Z1076⟩,⟨(R u106 Z2171 106),Z6536,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3241 63),Z7135,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4812 u87 87),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1318,(R Z5870 u112 112),Z1318,Z1318⟩,⟨(R u49 Z2514 49),Z6660,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3524,(R (R Z7431 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z502,(R Z5058 u87 87),Z502,Z502⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6076,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2750,Z6811,Z2750,Z2750⟩,⟨Z3762,(R Z7665 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z748 79),Z5244,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1937 38),(R Z6283 u116 116),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2965,(R Z6980 u28 28),Z2965,Z2965⟩,⟨(R Z4052 u76 76),(R Z7840 u116 116),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4720 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1133 24),(R (R (R Z5495 u87 87) u107 107) u112 112),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2295,Z6566,Z2295,Z2295⟩,⟨(R u127 Z3263 127),Z7169,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4881 u124 124),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1375,Z5980,Z1375,Z1375⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6700,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3613,Z7477,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z620 15),Z5085,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1787 u36 36),Z6108,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2801,Z6844,Z2801,Z2801⟩,⟨Z3811,Z7739,Z3811,Z3811⟩⟩,⟨⟨(R u82 Z904 82),(R Z5313 u87 87),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1996,Z6327,Z1996,Z1996⟩,⟨(R u63 Z3023 63),Z7015,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4140⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4764 u112 112),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5529,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2347,Z6599,Z2347,Z2347⟩,⟨Z3355,(R Z7339 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z401,(R Z4904 u76 76),Z401,Z401⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z6015,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2596 49),Z6723,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3672,Z7601,Z3672,Z3672⟩⟩,⟨⟨Z669,Z5135,Z669,Z669⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6144,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u127 Z2846 127),(R Z6881 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3861,Z7765,Z3861,Z3861⟩⟩,⟨⟨Z963,Z5337,Z963,Z963⟩,⟨(R u38 Z2034 38),Z6420,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3140 63),Z7069,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4264⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30867 ok30867)
