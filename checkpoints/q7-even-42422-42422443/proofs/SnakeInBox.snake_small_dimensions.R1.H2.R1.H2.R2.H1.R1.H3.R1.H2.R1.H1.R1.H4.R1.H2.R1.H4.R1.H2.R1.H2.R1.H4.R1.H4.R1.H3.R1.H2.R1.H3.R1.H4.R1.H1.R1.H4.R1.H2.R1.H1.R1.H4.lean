import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s39612 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 1098955282677268492) (lf 57349)) (node (lf 270359) (lf 119852807913507) (lf 1044956074325377116) (lf 270359)) (node (lf 14698504331) (lf 1116988373153251374) (lf 14698504331) (lf 14698504331)) (node (lf 16175194347) (lf 122610043224084) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268778631) (lf 3162467) (lf 9002776801278559600660) (lf 10268778631)) (node (lf 1908903) (lf 819734302656217104) (lf 1908903) (lf 1908903)) (node (lf 7852433429) (lf 927847081992372288) (lf 7852433429) (lf 7852433429)) (node (lf 1135043461982863588) (lf 122606955462698) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971768328) (lf 89619862126608) (lf 990900775847247908) (lf 1224996691971768328)) (node (lf 1499191) (lf 7379517368183718068248) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 1135024762163740756) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 118761350226002) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1253401) (lf 927848737836482614) (lf 8117513246216660074546) (lf 1253401)) (node (lf 1441222253865320480) (lf 837755298235498524) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040927463) (lf 1062924286098661384) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 74770549080072) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3260741) (lf 801717703244398604) (lf 1204363)) (node (lf 1269903) (lf 1135024766928781398) (lf 1269903) (lf 1269903)) (node (lf 61028197556295) (lf 9298023804341949300790) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200706664) (lf 122606955348004) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033517067) (lf 3457393) (lf 8117513229723985657876) (lf 5033517067)) (node (lf 2885984269) (lf 9150449830861283524624) (lf 2885984269) (lf 2885984269)) (node (lf 118211661586583) (lf 981890278326222912) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393833) (lf 118759201955890) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570224147) (lf 1080971123154092056) (lf 1062977062656868388) (lf 5570224147)) (node (lf 1107989974220062870) (lf 8043645190834743672856) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827023) (lf 1080983764853325914) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 120960776134748) (lf 1007735) (lf 1007735))) (node (node (lf 972861642219094152) (lf 102265520914490) (lf 118760812396600) (lf 972861642219094152)) (node (lf 56630687948871) (lf 9150485866255372320796) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960349040712) (lf 801717705861644300) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293461) (lf 8560054936911655288840) (lf 3293461) (lf 3293461)))) (node (node (node (lf 303109) (lf 3359055) (lf 8707754992490189996044) (lf 303109)) (node (lf 6509830169) (lf 1135043456478969976) (lf 6509830169) (lf 6509830169)) (node (lf 16174932169) (lf 981884780768084022) (lf 16174932169) (lf 16174932169)) (node (lf 8255332403) (lf 14967046180) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246859) (lf 3391869) (lf 891803990382395428) (lf 10537246859)) (node (lf 11745419407) (lf 963849491537641488) (lf 11745419407) (lf 11745419407)) (node (lf 1117012018962432152) (lf 109957605916744) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1153058410315284696) (lf 127550328922168) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46731190542357) (lf 981874339434151964) (lf 1062968270456193062) (lf 46731190542357)) (node (lf 12550824091) (lf 9298086838244058185752) (lf 12550824091) (lf 12550824091)) (node (lf 1876163) (lf 860264503768612872) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 1062970465587028060) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 981890282822516800) (lf 1099008059235991608) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 1080949679992864796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 990868890211549196) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 972888579313844232) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 9003074034455920082956) (lf 11208302727)) (node (lf 1466531) (lf 7379400270195359711248) (lf 1466531) (lf 1466531)) (node (lf 133605361377491) (lf 102261024522298) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867109) (lf 1004411579695415334) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745239183) (lf 878287698908119056) (lf 909824986230177828) (lf 11745239183)) (node (lf 32439284424723) (lf 8043483061248158040088) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407855819) (lf 113256140800078) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 1062958376529264710) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 95668451049518) (lf 972892979642122282) (lf 1237015)) (node (lf 2072769) (lf 9298275989428408090648) (lf 2072769) (lf 2072769)) (node (lf 7047258149) (lf 891787499385962504) (lf 7047258149) (lf 7047258149)) (node (lf 17249050873) (lf 6272523563778688778248) (lf 17249050873) (lf 17249050873))) (node (node (lf 86322065875085) (lf 1080973874818842696) (lf 8707809069770579001418) (lf 86322065875085)) (node (lf 15638012041) (lf 7600923345159537033262) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 765693306889125908) (lf 1941613) (lf 1941613)) (node (lf 3408175) (lf 666609714423037964) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 90119) (lf 3522875) (lf 972868788372684812) (lf 90119)) (node (lf 221199) (lf 10939531348) (lf 1099005866923688040) (lf 221199)) (node (lf 1810635) (lf 1116988373153349678) (lf 1810635) (lf 1810635)) (node (lf 16040943791) (lf 1044940126843371540) (lf 16040943791) (lf 16040943791))) (node (node (lf 13490004101) (lf 3178857) (lf 945837291111645204) (lf 13490004101)) (node (lf 1400875) (lf 9297978747454954586128) (lf 1400875) (lf 1400875)) (node (lf 47834326425623) (lf 8855365002464456196160) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 118760074985514) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 1116999919636250640) (lf 118760812396580) (lf 9731940489)) (node (lf 65424767508519) (lf 8855256894083166552088) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353243) (lf 1135026961187029076) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 990907373118521426) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330320810210796666888) (lf 107214598307894) (lf 1062968271261499442) (lf 10330320810210796666888)) (node (lf 1630403) (lf 7600923335263932383260) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1099000913752653832) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 990866690986508296) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3211591) (lf 8560090967907697573900) (lf 1597587)) (node (lf 1564823) (lf 1117012567442522202) (lf 1564823) (lf 1564823)) (node (lf 12322920488879339913230) (lf 9150485880549023481910) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974511) (lf 14965735460) (lf 1974511) (lf 1974511))) (node (node (lf 13624254603) (lf 3178869) (lf 990910675210174484) (lf 13624254603)) (node (lf 164933992267812) (lf 900799096754339856) (lf 164933992267812) (lf 164933992267812)) (node (lf 8191327264458147414166) (lf 1080969471202164800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926621024313) (lf 1044932977064927282) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10134659219) (lf 819744752848519196) (lf 765703199876530214) (lf 10134659219)) (node (lf 66524279136281) (lf 9298023787849274884120) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 1117024657037197408) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974943) (lf 127557845188703) (lf 974943) (lf 974943))) (node (node (lf 1946378259) (lf 1116994973108994106) (lf 1044950569250865208) (lf 1946378259)) (node (lf 12027736546106405347334) (lf 927827291588378652) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136904835915977) (lf 891789698409218060) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490073) (lf 8707664918298619166728) (lf 3490073) (lf 3490073)))) (node (node (node (lf 81373256810629) (lf 3490127) (lf 8560235083095773691916) (lf 81373256810629)) (node (lf 10805813401) (lf 6715299469142098378768) (lf 10805813401) (lf 10805813401)) (node (lf 131955221397648) (lf 9150666024534118629430) (lf 131955221397648) (lf 131955221397648)) (node (lf 16443662547) (lf 127556167467044) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 3506557) (lf 1062940778772611108) (lf 1171471)) (node (lf 8781505959233624260750) (lf 9298140877041540218896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278171) (lf 963880277863219272) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056315) (lf 134155384815672) (lf 2056315) (lf 2056315))) (node (node (lf 10182981046451145187346) (lf 1080953531236483100) (lf 801734195918815274) (lf 10182981046451145187346)) (node (lf 16845856923) (lf 1116976278525345816) (lf 16845856923) (lf 16845856923)) (node (lf 1892547) (lf 666607518017028104) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 1062977068226936936) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 1080969474624847936) (lf 8707809067571555745862) (lf 14698373275)) (node (lf 4899528713) (lf 9298239962830412316700) (lf 4899528713) (lf 4899528713)) (node (lf 7181262891) (lf 1044957718492545036) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 9002956938666584981512) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 945837291111481364) (lf 11208417415)) (node (lf 10846928735012479320070) (lf 8855139796094808195088) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1089988771729391762) (lf 1080966172667281466) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936103172250681444) (lf 122610043371558) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222791) (lf 837759150552727568) (lf 1044932977064558628) (lf 11745222791)) (node (lf 11289920815357025861650) (lf 9297861658262689251352) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675162) (lf 963883576398102606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 1098987168514957382) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838659603) (lf 95668451147822) (lf 1062968270724628522) (lf 5838659603)) (node (lf 1564735) (lf 7600842270470639566876) (lf 1564735) (lf 1564735)) (node (lf 958565) (lf 945860934235734024) (lf 958565) (lf 958565)) (node (lf 17249018049) (lf 972854494452875272) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832345243) (lf 113255335444515) (lf 8707908148962381332554) (lf 14832345243)) (node (lf 58829979639883) (lf 8855301942174068244526) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484331) (lf 122605479067668) (lf 16980484331) (lf 16980484331)) (node (lf 3162419) (lf 8559955859918876213260) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 6567806579146423091212) (lf 1106053)) (node (lf 778255) (lf 136352529055828) (lf 9003074078436385194076) (lf 778255)) (node (lf 14832722061) (lf 9298276001523035996206) (lf 14832722061) (lf 14832722061)) (node (lf 8855513644349823500462) (lf 1062930883168428052) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7379382255801213173892) (lf 3506539) (lf 1062930883168108564) (lf 7379382255801213173892)) (node (lf 102816082649227) (lf 9150422809263519252496) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104422856248573974) (lf 981890277923520576) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 1044957720505810986) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715081) (lf 878297595049787416) (lf 1098993765584617508) (lf 10805715081)) (node (lf 93696104730989123407757334) (lf 837753099212242968) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553297944732) (lf 1117024657037197396) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050845) (lf 1044957723190165586) (lf 17249050845) (lf 17249050845))) (node (node (lf 119307280507029) (lf 1135014320695902262) (lf 8707908135768241799218) (lf 119307280507029)) (node (lf 178127595274312) (lf 8855301932278463594524) (lf 178127595274312) (lf 178127595274312)) (node (lf 15503777959) (lf 105012755988492) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 6272640657369000624136) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3424585) (lf 945832893065134092) (lf 1409359877)) (node (lf 8191210140627507527822) (lf 131952334995552) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16040714439) (lf 9150512902146787754038) (lf 16040714439) (lf 16040714439)) (node (lf 1974509) (lf 111063492804644) (lf 1974509) (lf 1974509))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 8560280123490093989908) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 927820694518611984) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 136903762043081) (lf 9298239982621621616704) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775554793) (lf 108864469516344) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013723795) (lf 864780749122306076) (lf 1062940778772758566) (lf 12013723795)) (node (lf 1405189058262908952) (lf 8855337958876459368472) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 876647) (lf 122605479125012) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 129757339123820) (lf 2105591) (lf 2105591))) (node (node (lf 3959644179) (lf 900825483422728227) (lf 127557845188664) (lf 3959644179)) (node (lf 127007486189767) (lf 85768350105628) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016101) (lf 1004413776973873164) (lf 16712016101) (lf 16712016101)) (node (lf 3440925) (lf 118756383064072) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 1044953870201847820) (lf 2617319431)) (node (lf 12953329817) (lf 7895891089861657165840) (lf 12953329817) (lf 12953329817)) (node (lf 47834460741651) (lf 864793389479493690) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846315731) (lf 129749620613156) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 3441023) (lf 909820588183601188) (lf 5301739535)) (node (lf 12953444497) (lf 9150666003643397701648) (lf 12953444497) (lf 12953444497)) (node (lf 67626072629275) (lf 1080973869248675912) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615675) (lf 1004418178912763974) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321931657363) (lf 1135014318951071772) (lf 118758664765482) (lf 86321931657363)) (node (lf 9224227823600260169882) (lf 981868288093667352) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 122604673597448) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 1099005860212703327) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129505521677) (lf 1135012670153392192) (lf 1062968272603676742) (lf 51129505521677)) (node (lf 14564270279) (lf 9150404811357684154414) (lf 14564270279) (lf 14564270279)) (node (lf 15906726091) (lf 1098955282677751820) (lf 15906726091) (lf 15906726091)) (node (lf 3211559) (lf 1098997065461956616) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3318163) (lf 1062930883167944724) (lf 1122313)) (node (lf 12282355879) (lf 7084333429808762830864) (lf 12282355879) (lf 12282355879)) (node (lf 64327672045651) (lf 7600959383852160712768) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250566740) (lf 1044957720237375526) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1187857) (lf 900827137522073616) (lf 111055640920100) (lf 1187857)) (node (lf 12550824083) (lf 7379481339386699038744) (lf 12550824083) (lf 12550824083)) (node (lf 53332555817045) (lf 1117005965339394126) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 118760812568650) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282175639) (lf 1116999921649516590) (lf 8707908131370195288106) (lf 12282175639)) (node (lf 516143) (lf 9150368772665060474908) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 122610043125768) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 666607514057605128) (lf 3195139) (lf 3195139))) (node (node (lf 10805813389) (lf 981897981551394894) (lf 1062968273408983122) (lf 10805813389)) (node (lf 1486237360290619402) (lf 900815588623450158) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1957999) (lf 909832138022010900) (lf 1957999) (lf 1957999)) (node (lf 3326259) (lf 801717702841630732) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 972870987395973132) (lf 1597573)) (node (lf 1319055) (lf 117658683703382) (lf 1319055) (lf 1319055)) (node (lf 1941645) (lf 7600923349557583544374) (lf 1941645) (lf 1941645)) (node (lf 13577380161132323242088) (lf 105014500835364) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885804043) (lf 3285391) (lf 9002902902068126203924) (lf 2885804043)) (node (lf 1053944579064422562) (lf 864770298930003984) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 135804250415303) (lf 1135012667535818816) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 1098971775352168490) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 83568521142296) (lf 134154915053604) (lf 1543675923)) (node (lf 135801968320663) (lf 7379562404179991855128) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 9298140915524447191126) (lf 778327) (lf 778327)) (node (lf 9445872513900345131228) (lf 1098993765584617535) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119307280490633) (lf 927848738104918074) (lf 118760543928376) (lf 119307280490633)) (node (lf 178127595274244) (lf 900805693018800156) (lf 178127595274244) (lf 178127595274244)) (node (lf 66527500755017) (lf 1004393985764278284) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522833) (lf 765686707202113544) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 1062926485121597452) (lf 2483134469)) (node (lf 4362346525) (lf 138551552344160) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092016033906830) (lf 1116992771199762486) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 115455096930340) (lf 1990771) (lf 1990771))) (node (node (lf 1946296333) (lf 3506553) (lf 9003056024455457079316) (lf 1946296333)) (node (lf 91277957943849737030778894) (lf 79171280338960) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 136354006221000) (lf 927851480844189768) (lf 136354006221000) (lf 136354006221000)) (node (lf 141303956283609) (lf 14496292920) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161436819) (lf 927848736091652124) (lf 972892979373686822) (lf 14161436819)) (node (lf 11585104751532957909034) (lf 7896134288639582126104) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13060808272824844976162) (lf 122609103093823) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2056439) (lf 1044956072647655516) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 105564055699520) (lf 1062970465587003448) (lf 10537361555)) (node (lf 118211393151111) (lf 963856088607408156) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175145161) (lf 118760074739724) (lf 16175145161) (lf 16175145161)) (node (lf 3359007) (lf 1098953083654176776) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 8707854071681992327180) (lf 4764917767)) (node (lf 352291) (lf 9297843639466133225488) (lf 352291) (lf 352291)) (node (lf 12470404365078758055954) (lf 900822185693216826) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 2007157) (lf 134155384815652) (lf 2007157) (lf 2007157))) (node (node (lf 5301723143) (lf 107215269134371) (lf 1044928579017981988) (lf 5301723143)) (node (lf 1974465) (lf 6715317487938654404632) (lf 1974465) (lf 1974465)) (node (lf 121510733439179) (lf 9298239987019668127816) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 990900776048754758) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537345173) (lf 864786796906020910) (lf 1098971775351849002) (lf 10537345173)) (node (lf 1532061) (lf 1116976278525444120) (lf 1532061) (lf 1532061)) (node (lf 1876069) (lf 1004400582565707784) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 1099008066416705644) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164982626875818004) (lf 981894683016511560) (lf 9003002008747719229510) (lf 10478164982626875818004)) (node (lf 119310502125705) (lf 837765194645454894) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846250187) (lf 122605478903828) (lf 16846250187) (lf 16846250187)) (node (lf 3375405) (lf 8707908112678497615880) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205143286557491204) (lf 3473761) (lf 765693304271880212) (lf 9740205143286557491204)) (node (lf 15503646887) (lf 8855220860888101011472) (lf 15503646887) (lf 15503646887)) (node (lf 64327135158293) (lf 900825485033406528) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 1098983323579875366) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035172900632860393480) (lf 107212048072720) (lf 127550328602660) (lf 10035172900632860393480)) (node (lf 2007219) (lf 8855220865286147522584) (lf 2007219) (lf 2007219)) (node (lf 51133398294557) (lf 9298276019115222040654) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025499227553884) (lf 1044957722653294666) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159239) (lf 878304194132918326) (lf 8707755013380910923826) (lf 12282159239)) (node (lf 1564847) (lf 819740899725983772) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 1044940126038065160) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 8707529810309797806088) (lf 3318163) (lf 3318163))) (node (node (lf 14832345237) (lf 1080977173353726030) (lf 9003002015344788996178) (lf 14832345237)) (node (lf 14698537163) (lf 927837187193028654) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 945837291984273428) (lf 7584210991) (lf 7584210991)) (node (lf 3178809) (lf 118756651335692) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 6272640659568023879692) (lf 90117)) (node (lf 270351) (lf 119857706909780) (lf 1062970472834891868) (lf 270351)) (node (lf 129207314800843) (lf 1135002771931168814) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 990896931314827284) (lf 16175194343) (lf 16175194343))) (node (node (lf 110511187370119) (lf 3195235) (lf 7748434233061047418900) (lf 110511187370119)) (node (lf 15637733513) (lf 819734303461523472) (lf 15637733513) (lf 15637733513)) (node (lf 12544308438262509879316) (lf 7896134310629814681664) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023543) (lf 891817740988891178) (lf 2023543) (lf 2023543))) (node (node (lf 9731956877) (lf 107212048171024) (lf 1044943972181000228) (lf 9731956877)) (node (lf 31339772796967) (lf 7600878297068635340824) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 119853210615892) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599029) (lf 118761349439570) (lf 16980599029) (lf 16980599029))) (node (node (lf 31337759301653) (lf 107214598209590) (lf 8707809056576439468082) (lf 31337759301653)) (node (lf 1581217) (lf 837755299040804892) (lf 1581217) (lf 1581217)) (node (lf 16577798375) (lf 1062972116733624328) (lf 16577798375) (lf 16577798375)) (node (lf 3227913) (lf 891787497707962376) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3293509) (lf 7305712370893166362636) (lf 1335435)) (node (lf 1564827) (lf 119857706958938) (lf 1564827) (lf 1564827)) (node (lf 43435743043599) (lf 900819986669961270) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192107241) (lf 105015306240036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9597722763) (lf 3482023) (lf 8560235087493820203028) (lf 9597722763)) (node (lf 7315218469) (lf 9298023783451228373008) (lf 7315218469) (lf 7315218469)) (node (lf 135804116164759) (lf 8855419045659984740416) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440295481) (lf 122610043469874) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3422773267) (lf 1135014318682636312) (lf 1099005860212703268) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 864774697781821464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337444088922204) (lf 1117012562409160794) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1007727) (lf 120960775348316) (lf 1007727) (lf 1007727))) (node (node (lf 972865490711134344) (lf 107214866743354) (lf 1044946171204288568) (lf 972865490711134344)) (node (lf 47834057990151) (lf 9298059818845317169180) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196222757368004680) (lf 105012756152332) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326229) (lf 8707628889501600137224) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 8560199054298754662412) (lf 9463472261)) (node (lf 4362346513) (lf 1135043458626453624) (lf 4362346513) (lf 4362346513)) (node (lf 1974473) (lf 1080963973644025910) (lf 1974473) (lf 1974473)) (node (lf 7718199347) (lf 120959097602084) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537279629) (lf 3416479) (lf 945847186716147748) (lf 10537279629)) (node (lf 16040452263) (lf 9298122862643030704144) (lf 16040452263) (lf 16040452263)) (node (lf 136354006106264) (lf 1080973869248577608) (lf 136354006106264) (lf 136354006106264)) (node (lf 1121531563521933528) (lf 127558314950712) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 46731190509573) (lf 981891931620196380) (lf 8707854085975643488294) (lf 46731190509573)) (node (lf 16845856947) (lf 981868287690965016) (lf 16845856947) (lf 16845856947)) (node (lf 1876131) (lf 630578720997998600) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 1098999268176199772) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 981891934036115520) (lf 972888583474593862) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 1116978477548699676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 1044912086343737356) (lf 7315742763) (lf 7315742763)) (node (lf 3178789) (lf 972892977360420872) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 765693303332306964) (lf 13355786375)) (node (lf 1315106069256880132) (lf 702640712344371216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410953375891) (lf 1080966172667183162) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 1004413778718703654) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892722831) (lf 783715955024183312) (lf 945853783786012708) (lf 13892722831)) (node (lf 11289668611578869858322) (lf 702645111196188696) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003407855771) (lf 1080977167783460942) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 1062958370959122502) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 107214061338670) (lf 8117513241818613563434) (lf 3691192343)) (node (lf 16980123805) (lf 6862972507520915324956) (lf 16980123805) (lf 16980123805)) (node (lf 7852630117) (lf 1004411577682149384) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 6567671468958578475016) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361557) (lf 1117002666804314147) (lf 9002956974950468698186) (lf 10537361557)) (node (lf 128107668906121) (lf 864786791604420654) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930667) (lf 860285395295158292) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457327) (lf 7748299120674179547148) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 8560036924712169029644) (lf 155655)) (node (lf 778267) (lf 13087014996) (lf 1099008065946943596) (lf 778267)) (node (lf 1941707) (lf 1135002771931267118) (lf 1941707) (lf 1941707)) (node (lf 16040911055) (lf 1044916484390510612) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268844169) (lf 3211625) (lf 118757188370452) (lf 10268844169)) (node (lf 3959808043) (lf 837748701165731856) (lf 3959808043) (lf 3959808043)) (node (lf 12618104422856248672326) (lf 9150512907644345892928) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130803) (lf 122610043404330) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940489) (lf 1134986279256350736) (lf 118761349333028) (lf 9731940489)) (node (lf 30239992635415) (lf 9297978751853001097240) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 131948912312404) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719069) (lf 1004423677276291154) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330428900450345598996) (lf 1080971125167358006) (lf 1098997068280528946) (lf 10330428900450345598996)) (node (lf 1663171) (lf 864776895999770652) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 860268902083624972) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 1044909887320260616) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 8707664920497642422284) (lf 7158066364012550996100)) (node (lf 1826967) (lf 1135026963804553306) (lf 1826967) (lf 1826967)) (node (lf 13893198023) (lf 9298059833138968330294) (lf 13893198023) (lf 13893198023)) (node (lf 16175177961) (lf 108864469516324) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476787339) (lf 3195253) (lf 1044953870738718740) (lf 11476787339)) (node (lf 164933992267788) (lf 8855337954478412857360) (lf 164933992267788) (lf 164933992267788)) (node (lf 9076798002144061571222) (lf 1116998268757999680) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259515496) (lf 1044957721042681906) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10403094675) (lf 878301993364799516) (lf 7305676356389798494246) (lf 10403094675)) (node (lf 66524816023577) (lf 7600959361861928157208) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585337444088922144) (lf 1135039055815114848) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 909407) (lf 127558315868264) (lf 909407) (lf 909407))) (node (node (lf 1946378251) (lf 1116999922454822970) (lf 1062964968028782648) (lf 1946378251)) (node (lf 12027736550504451858438) (lf 9298086840443081441308) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16712016103) (lf 1004411577950584844) (lf 16712016103) (lf 16712016103)) (node (lf 3522841) (lf 9002812823478508863496) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3539279) (lf 8707809035685718540300) (lf 1105927)) (node (lf 10805813393) (lf 6862873421732043227152) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 9298276005921082507318) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 127550328922148) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973579) (lf 3539325) (lf 801734195516096548) (lf 1140973579)) (node (lf 1581231) (lf 1080943082923098128) (lf 1581231) (lf 1581231)) (node (lf 67626206978123) (lf 981894676372734024) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615731) (lf 909835982755938374) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182981044251920580612) (lf 1080971123422527516) (lf 7305712387385840779306) (lf 10182981044251920580612)) (node (lf 102816351084699) (lf 1134990677303263256) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 1004384089891045384) (lf 1892515) (lf 1892515)) (node (lf 9445859000902036996286) (lf 1062977062656868447) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 1080971125838446656) (lf 9002956972751445442630) (lf 8043618171440365453450)) (node (lf 57729259986953) (lf 9298275991627431346204) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261412394) (lf 1062954524816015372) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3309861) (lf 990910674404868104) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3178845) (lf 118757188206612) (lf 13355901063)) (node (lf 10847144912193109418018) (lf 9150287701274697891856) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1089990970752647314) (lf 1116994970223116346) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724936103172250681428) (lf 990896932522786854) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892706439) (lf 878304191582781456) (lf 1062947375842476068) (lf 13892706439)) (node (lf 12550856883) (lf 6715398552731947221016) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029609626) (lf 981897974907617358) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 1099000917913403462) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 107214061436974) (lf 8560280135584721895466) (lf 5838921751)) (node (lf 532543) (lf 783712102706954268) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 945830694914506760) (lf 7852564517) (lf 7852564517)) (node (lf 1157563659344281792) (lf 8117197971152999383048) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 88521223348365) (lf 113260637093966) (lf 9003074068540780544074) (lf 88521223348365)) (node (lf 50033081278475) (lf 9150449847353957941294) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980517101) (lf 891817739512496148) (lf 16980517101) (lf 16980517101)) (node (lf 3195187) (lf 8707529812508821061644) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 765688906225369100) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 138549404860500) (lf 9003074085033454960744) (lf 86441664369572614215221262)) (node (lf 15906463885) (lf 7379535399074901999670) (lf 15906463885) (lf 15906463885)) (node (lf 1974385) (lf 1062972117538930708) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 3178861) (lf 1098959680723943444) (lf 1138699)) (node (lf 129205167055019) (lf 9297996761853464100880) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311441748167) (lf 105559559405632) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 1062954526829281322) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187977) (lf 878304192119652376) (lf 120960775323684) (lf 1187977)) (node (lf 93696104730988573316399126) (lf 837753100017549336) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 1135039055815114836) (lf 1826911) (lf 1826911)) (node (lf 16980549869) (lf 1062964973599031378) (lf 16980549869) (lf 16980549869))) (node (node (lf 119307280507017) (lf 864793393975787578) (lf 9003056040948131495986) (lf 119307280507017)) (node (lf 178126521434116) (lf 9150449837458353291292) (lf 178126521434116) (lf 178126521434116)) (node (lf 9076870068535266164902) (lf 76972189581324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440913) (lf 7748380183268449107976) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 118756651499532) (lf 2483101701)) (node (lf 1318945) (lf 131954482479200) (lf 1318945) (lf 1318945)) (node (lf 13893165199) (lf 981884780365381686) (lf 13893165199) (lf 13893165199)) (node (lf 17248952553) (lf 111057050353700) (lf 17248952553) (lf 17248952553))) (node (node (lf 1155085) (lf 3252619) (lf 8707854076080038838292) (lf 1155085)) (node (lf 11142328850567594852390) (lf 8855364976076177129488) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311441666201) (lf 9298276011418640646208) (lf 119311441666201) (lf 119311441666201)) (node (lf 136905775554777) (lf 122608834625592) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161207443) (lf 878307490923020316) (lf 972886382303821862) (lf 14161207443)) (node (lf 1405189058732695576) (lf 9150485864056349065240) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 942183) (lf 14965792804) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 134154915668084) (lf 2105583) (lf 2105583))) (node (node (lf 3959644171) (lf 900827140743299136) (lf 129756868476984) (lf 3959644171)) (node (lf 127008023060679) (lf 1080949679992766492) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241481) (lf 945860934504169484) (lf 15638241481) (lf 15638241481)) (node (lf 3473693) (lf 990866690986672136) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3293523) (lf 1062968268711362572) (lf 4764803079)) (node (lf 864779649611399312) (lf 684626314640162832) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 63228026216531) (lf 8855301948771138011194) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 129757338239012) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239499) (lf 3506559) (lf 945849385739436068) (lf 3154239499)) (node (lf 16174817455) (lf 9298239956233342550032) (lf 16174817455) (lf 16174817455)) (node (lf 104576584825608357357961242) (lf 1117002666804510792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332443) (lf 118760544133190) (lf 8255332443) (lf 8255332443))) (node (node (lf 10268876947) (lf 878301994572759086) (lf 990885382684344362) (lf 10268876947)) (node (lf 1581243) (lf 8855419023669752184856) (lf 1581243) (lf 1581243)) (node (lf 1990851) (lf 747672311309844488) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 1099005867393450088) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 1135014321366990912) (lf 1098997069622706246) (lf 51129237020685)) (node (lf 15638012103) (lf 7084387489496965791790) (lf 15638012103) (lf 15638012103)) (node (lf 15906726059) (lf 1099000914021089292) (lf 15906726059) (lf 15906726059)) (node (lf 3260711) (lf 8560280116893024223240) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 1098959680723779604) (lf 40133852274697)) (node (lf 11745419399) (lf 7379481334988652527632) (lf 11745419399) (lf 11745419399)) (node (lf 51132995624981) (lf 900825484228100160) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028083) (lf 1062954526560845862) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9346855575561) (lf 927831143100301328) (lf 115454224302116) (lf 9346855575561)) (node (lf 16308986035) (lf 7600842268271616311320) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057755) (lf 1135020364117311566) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 990902975072010314) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429659287) (lf 1135002774548742190) (lf 9003074050948594499626) (lf 14429659287)) (node (lf 1581247) (lf 9297942725255005323292) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 990896930509520904) (lf 16443613413) (lf 16443613413)) (node (lf 3219847) (lf 666607515399782408) (lf 3219847) (lf 3219847))) (node (node (lf 14832378013) (lf 113260637192270) (lf 1098997070428012626) (lf 14832378013)) (node (lf 1486246156383641610) (lf 900815589428756526) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7584211051) (lf 909808494965243924) (lf 7584211051) (lf 7584211051)) (node (lf 3424567) (lf 76969572335628) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 8117333081340843999244) (lf 1138823)) (node (lf 1564833) (lf 117660831187030) (lf 1564833) (lf 1564833)) (node (lf 15906611341) (lf 864791189650931766) (lf 15906611341) (lf 15906611341)) (node (lf 1657386792662171752) (lf 91265840758820) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5033287691) (lf 3375473) (lf 8560199058696801173524) (lf 5033287691)) (node (lf 1053937981793255562) (lf 7896071233846752313360) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311441649815) (lf 963875879816708160) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 891810589130145842) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 981891931351760920) (lf 1044956066809085988) (lf 3422724115)) (node (lf 855784546461073558) (lf 7600923333064909127704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778319) (lf 1080981565830070358) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 1098993770618060882) (lf 1056891) (lf 1056891))) (node (node (lf 119307817394313) (lf 107214866645050) (lf 1044943972181000248) (lf 119307817394313)) (node (lf 1630279) (lf 8043681221830785957916) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 860280996711710732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178773) (lf 7305676339897124077576) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106501) (lf 3260747) (lf 1098955282677432332) (lf 106501)) (node (lf 6509830173) (lf 1117024662070427760) (lf 6509830173) (lf 6509830173)) (node (lf 1695945) (lf 1135007169977679926) (lf 1695945) (lf 1695945)) (node (lf 7852679251) (lf 122609640030244) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946263557) (lf 3187075) (lf 9003074038853966594068) (lf 1946263557)) (node (lf 11745452199) (lf 1080943082922999824) (lf 11745452199) (lf 11745452199)) (node (lf 119311374549144) (lf 9150512912042392404040) (lf 119311374549144) (lf 119311374549144)) (node (lf 136905641238745) (lf 14967046200) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7748434236364146507923) (lf 89620667334684) (lf 8707809049979369701414) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 8043708241229526974488) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892581) (lf 122609640030271) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 1044956066809110620) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 107215269298240) (lf 1098999263142838328) (lf 10537361547)) (node (lf 8486466157489772093634) (lf 981870487116922908) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016073) (lf 118756651819020) (lf 16712016073) (lf 16712016073)) (node (lf 3408159) (lf 972886380290555912) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 9003001976861882023948) (lf 4765048839)) (node (lf 417827) (lf 6420169578360718196752) (lf 417827) (lf 417827)) (node (lf 12470512451469814947858) (lf 900822186498523194) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 68727597867123) (lf 860280998456541222) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301985295) (lf 13086916643) (lf 1098971775351734308) (lf 5301985295)) (node (lf 1974417) (lf 7084252369413516525592) (lf 1974417) (lf 1974417)) (node (lf 138003542139091) (lf 9298276015816687157320) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 1004423676470984774) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268876933) (lf 878307492130979886) (lf 8560181056392919564330) (lf 10268876933)) (node (lf 2072763) (lf 1134990677303361560) (lf 2072763) (lf 2072763)) (node (lf 7315726437) (lf 105012487716872) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 5460866824533992112136) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478164982626875817996) (lf 109962102308936) (lf 8707908146763358076998) (lf 10478164982626875817996)) (node (lf 128106595147913) (lf 8855274920576303972398) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 860278798225293332) (lf 16846250155) (lf 16846250155)) (node (lf 3391789) (lf 9003074032256896827400) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205143287027277830) (lf 3490145) (lf 8117333085738890510356) (lf 9740205143287027277830)) (node (lf 127005875364007) (lf 9297942718657935556624) (lf 127005875364007) (lf 127005875364007)) (node (lf 7852499029) (lf 8855337980866691924032) (lf 7852499029) (lf 7852499029)) (node (lf 16980582645) (lf 1098969576328912934) (lf 16980582645) (lf 16980582645))) (node (node (lf 1224988445433233416) (lf 963877532305375248) (lf 129749620293668) (lf 1224988445433233416)) (node (lf 16443138197) (lf 9150368770466037219352) (lf 16443138197) (lf 16443138197)) (node (lf 68725718605853) (lf 981902372551442516) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020088513050675347548) (lf 1062960569982378058) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14429642887) (lf 864791194952532022) (lf 9002902918560800620594) (lf 14429642887)) (node (lf 1581121) (lf 8855256896282189807644) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1044909887320743944) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 9002677715489687502856) (lf 3326211) (lf 3326211))) (node (node (lf 14832345229) (lf 1117005970372755534) (lf 8707908153360427843666) (lf 14832345229)) (node (lf 15772278987) (lf 9298086850338686091310) (lf 15772278987) (lf 15772278987)) (node (lf 7449960527) (lf 1004418175557320724) (lf 7449960527) (lf 7449960527)) (node (lf 3211577) (lf 990868890009763852) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 7305658327697637818380) (lf 155653)) (node (lf 778273) (lf 119859854393428) (lf 1098999269853921372) (lf 778273)) (node (lf 120410416439435) (lf 963865984212058158) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 990873288258060308) (lf 16175194319) (lf 16175194319))) (node (node (lf 13490004103) (lf 3309923) (lf 9002812830075578630164) (lf 13490004103)) (node (lf 1908873) (lf 8855256889685120040976) (lf 1908873) (lf 1908873)) (node (lf 1761367) (lf 8043708263219759530048) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1004411579963850794) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187983) (lf 1080953530431176720) (lf 1062958370958917668) (lf 1187983)) (node (lf 31339772796951) (lf 819738700702728216) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839492374438441861204) (lf 1080983764853276756) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599021) (lf 122610043732050) (lf 16980599021) (lf 16980599021))) (node (node (lf 31337759301641) (lf 981891933365026870) (lf 9002956961756329164850) (lf 31337759301641)) (node (lf 2105537) (lf 8855274910680699322396) (lf 2105537) (lf 2105537)) (node (lf 15638257863) (lf 1098983321566609416) (lf 15638257863) (lf 15638257863)) (node (lf 3260681) (lf 945830694041714696) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3342661) (lf 7748434228663000907788) (lf 1597579)) (node (lf 1826971) (lf 119859854442586) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339946054) (lf 900819987475267638) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194349) (lf 122607492284452) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403029131) (lf 3506545) (lf 8707809040083765051412) (lf 10403029131)) (node (lf 7315218445) (lf 900799095949033488) (lf 7315218445) (lf 7315218445)) (node (lf 135804116066455) (lf 9150566950839874437184) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926621122665) (lf 990896933328093234) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570256915) (lf 783715955829489692) (lf 1099008059235991588) (lf 5570256915)) (node (lf 35737953558553) (lf 8855301930079440338968) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585320401457348640) (lf 1135026961187078234) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1007711) (lf 122610312216668) (lf 1007711) (lf 1007711))) (node (node (lf 972865490711117960) (lf 1080966176089964602) (lf 118761349333048) (lf 972865490711117960)) (node (lf 12027736550504854519879) (lf 927827290783072284) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 13282196226605860044872) (lf 122604942196748) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3375385) (lf 972875385174114312) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3440975) (lf 972892977628856332) (lf 10000343173)) (node (lf 6509830161) (lf 5756068777307456864272) (lf 6509830161) (lf 6509830161)) (node (lf 1646737) (lf 1116992771199860790) (lf 1646737) (lf 1646737)) (node (lf 16577896691) (lf 120952655151140) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246853) (lf 3441021) (lf 118758396182564) (lf 10537246853)) (node (lf 96218744414351) (lf 981863890047156240) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 1117002666804412488) (lf 1794139) (lf 1794139)) (node (lf 1153058410315186392) (lf 129755190755384) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10182728842672787832836) (lf 89620667432988) (lf 8707908129171172032550) (lf 10182728842672787832836)) (node (lf 12550758555) (lf 83569326850072) (lf 12550758555) (lf 12550758555)) (node (lf 1925351) (lf 1004379691844468744) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 1098999263142862940) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 105564055797824) (lf 972892981521170502) (lf 12550627467)) (node (lf 1646665) (lf 1134992876326617116) (lf 1646665) (lf 1646665)) (node (lf 7449960523) (lf 1044940126306500620) (lf 7449960523) (lf 7449960523)) (node (lf 3195173) (lf 8117513223126915891208) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 801722100888141844) (lf 11208351879)) (node (lf 1368103) (lf 8043483056850111528976) (lf 1368103) (lf 1368103)) (node (lf 1089990970954113218) (lf 1116994970223018042) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306045013) (lf 1004418176765280294) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11745222795) (lf 878297594512916496) (lf 118759201587236) (lf 11745222795)) (node (lf 11289920815357227327522) (lf 8855139800492854706200) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9224371956933029675210) (lf 1117005965339295822) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 1062972120894373958) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 963877534318641198) (lf 990910676686569514) (lf 5838675991)) (node (lf 2072733) (lf 7084333436405832597532) (lf 2072733) (lf 2072733)) (node (lf 893029) (lf 909801897895477256) (lf 893029) (lf 893029)) (node (lf 17249050817) (lf 630578718380752904) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572230805) (lf 1117002671837872200) (lf 1062968272872112202) (lf 121506572230805)) (node (lf 1044953874296258696) (lf 7896071250339426730030) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8389533805) (lf 1004400583371014164) (lf 8389533805) (lf 8389533805)) (node (lf 3506479) (lf 972858892767887372) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 8707610877302113878028) (lf 155659)) (node (lf 188431) (lf 131952334995540) (lf 8707908158857985982556) (lf 188431)) (node (lf 1663117) (lf 9150666020136072118318) (lf 1663117) (lf 1663117)) (node (lf 16040911023) (lf 1044957719029415956) (lf 16040911023) (lf 16040911023))) (node (node (lf 13490069641) (lf 3309929) (lf 990873288056438804) (lf 13490069641)) (node (lf 32438747488267) (lf 837748701971038224) (lf 32438747488267) (lf 32438747488267)) (node (lf 12617996332616565440534) (lf 9298086860234290741312) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130791) (lf 990896932791222314) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 1134996725959720976) (lf 990907372917112868) (lf 10805715085)) (node (lf 65424633159703) (lf 7084387477402337886232) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103053766813) (lf 136347495694420) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050869) (lf 1044950575089516626) (lf 17249050869) (lf 17249050869))) (node (node (lf 10330428900450345598984) (lf 1116999922186387510) (lf 8560280139982768406578) (lf 10330428900450345598984)) (node (lf 1728707) (lf 8043645193033766928412) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 666609717040283660) (lf 16577781959) (lf 16577781959)) (node (lf 3326221) (lf 1062924286098178056) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3293511) (lf 9002812825677532119052) (lf 1089541)) (node (lf 1564815) (lf 1135026965952036954) (lf 1564815) (lf 1564815)) (node (lf 16040714443) (lf 7896134305132256542774) (lf 16040714443) (lf 16040714443)) (node (lf 16175177961) (lf 108858027065380) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476885643) (lf 3277173) (lf 1062968269248233492) (lf 11476885643)) (node (lf 164933992218636) (lf 9150485859658302554128) (lf 164933992218636) (lf 164933992218636)) (node (lf 9076798002144061472918) (lf 1135012667535917120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872528070710259515448) (lf 1098983324385181746) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013707411) (lf 837759151358033948) (lf 8707628905994274553894) (lf 12013707411)) (node (lf 1405158271937331224) (lf 900803493995544600) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 843877) (lf 1135043453861691488) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 129756869156972) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 1135009371618508858) (lf 1098993765584617528) (lf 3959660571)) (node (lf 12027736550504854511622) (lf 963856087936303132) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15638257865) (lf 909832137485139980) (lf 15638257865) (lf 15638257865)) (node (lf 3375389) (lf 891787497708126216) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3162451) (lf 9002956940865608237068) (lf 1006706695)) (node (lf 12953329821) (lf 7084234350616960499728) (lf 12953329821) (lf 12953329821)) (node (lf 50033618231379) (lf 7379562422871689527354) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 127558314950692) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973575) (lf 3359103) (lf 93462246801444) (lf 1140973575)) (node (lf 1433745) (lf 1116971880478933008) (lf 1433745) (lf 1433745)) (node (lf 51133398212635) (lf 9150566955237920948296) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615723) (lf 1004413780866187334) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182981046450943836164) (lf 1116999920441557020) (lf 8560090984400371990570) (lf 10182981046450943836164)) (node (lf 138001260109995) (lf 963853889584152600) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 105012487553032) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 1062977070374420584) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 1116998271643877440) (lf 990910678565617734) (lf 1286173)) (node (lf 7047028745) (lf 7084369475098456277038) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 1062926485121916940) (lf 16040960235) (lf 16040960235)) (node (lf 3326245) (lf 1044953869933412360) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3244381) (lf 990873288056274964) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 9297861653864642740240) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8929206034056095482002) (lf 1135009369001033786) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316500) (lf 1004423674323501094) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892968591) (lf 864780748316999696) (lf 1098976173398310948) (lf 13892968591)) (node (lf 12282388627) (lf 6862972505321892069400) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956382669815962) (lf 8855419053356566134862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 945866978798223434) (lf 2072701) (lf 2072701))) (node (node (lf 10268893331) (lf 1080959579020197934) (lf 8707854088174666743850) (lf 10268893331)) (node (lf 516155) (lf 783712103512260636) (lf 516155) (lf 516155)) (node (lf 827429) (lf 1004418174752014344) (lf 827429) (lf 827429)) (node (lf 3162371) (lf 8559919828922833928200) (lf 3162371) (lf 3162371))) (node (node (lf 10805813397) (lf 113262784577614) (lf 990910679370924114) (lf 10805813397)) (node (lf 58829174300683) (lf 9298023799943902789678) (lf 58829174300683) (lf 58829174300683)) (node (lf 16980484325) (lf 891794096455729172) (lf 16980484325) (lf 16980484325)) (node (lf 3277107) (lf 9002677717688710758412) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 7305676342096147333132) (lf 1204357)) (node (lf 1319067) (lf 138551552344148) (lf 1319067) (lf 1319067)) (node (lf 1941725) (lf 837769592691966006) (lf 1941725) (lf 1941725)) (node (lf 62129856946281) (lf 1098983322371915796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885787659) (lf 3244397) (lf 972886381095862292) (lf 2885787659)) (node (lf 129204361715851) (lf 7379562399781945344016) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804250415315) (lf 1080969471202066496) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880247) (lf 1062972119015325738) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319057) (lf 864780748853870616) (lf 127557845188644) (lf 1319057)) (node (lf 100617327796375) (lf 8855274908481676066840) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 1135043453861691476) (lf 794719) (lf 794719)) (node (lf 16980549853) (lf 1062964968028889170) (lf 16980549853) (lf 16980549853))) (node (node (lf 88520954912905) (lf 878307492936286266) (lf 9003074055346641010738) (lf 88520954912905)) (node (lf 178127595175940) (lf 9298023790048298139676) (lf 178127595175940) (lf 178127595175940)) (node (lf 1908841) (lf 122604942032908) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 972868788104249352) (lf 3457297) (lf 3457297)))) (node (node (node (lf 73733) (lf 3162443) (lf 990868890009927692) (lf 73733)) (node (lf 2214830105) (lf 136352529055840) (lf 2214830105) (lf 2214830105)) (node (lf 16040714383) (lf 100062001266742) (lf 16040714383) (lf 16040714383)) (node (lf 1974505) (lf 122609103093796) (lf 1974505) (lf 1974505))) (node (node (lf 1140957195) (lf 3424633) (lf 9003001981259928535060) (lf 1140957195)) (node (lf 11142328850567594852366) (lf 9298086833846011674640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 136903762043033) (lf 927851480038883400) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456473) (lf 122609640030264) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013756563) (lf 900827138327379996) (lf 8707755006783841157158) (lf 12013756563)) (node (lf 1531963) (lf 9298059816646293913624) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 12818571300) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 134154915053663) (lf 2105567) (lf 2105567))) (node (node (lf 6107127819) (lf 927847087293972544) (lf 134154915053624) (lf 6107127819)) (node (lf 118210990497927) (lf 1116978477548601372) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803273) (lf 945832893937762316) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490077) (lf 1044909887320424456) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 1098997065730392076) (lf 2617368583)) (node (lf 303139) (lf 8855121781696298680336) (lf 303139) (lf 303139)) (node (lf 50033618214931) (lf 9150449853951027707962) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 134153237332004) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723147) (lf 3539327) (lf 118758664650788) (lf 5301723147)) (node (lf 16174669969) (lf 9298275985030361579536) (lf 16174669969) (lf 16174669969)) (node (lf 104576584825608357357895706) (lf 1135017065582428232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255266907) (lf 122610043633734) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537312403) (lf 837765199141748782) (lf 1044928579018096682) (lf 10537312403)) (node (lf 12953542813) (lf 9298140881439586730008) (lf 12953542813) (lf 12953542813)) (node (lf 1990819) (lf 1004393985495842824) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 1099008064269221996) (lf 8658034801) (lf 8658034801))) (node (node (lf 10477894764999764770828) (lf 109962102210632) (lf 8560280150977884684358) (lf 10477894764999764770828)) (node (lf 13490512009) (lf 837765193840148526) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 105013292859412) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 8707854069482969071624) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3408225) (lf 8707610881700160389140) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 783705505637187600) (lf 15503581351) (lf 15503581351)) (node (lf 7852433491) (lf 7896107289032050409536) (lf 7852433491) (lf 7852433491)) (node (lf 16712114419) (lf 1062940778773078054) (lf 16712114419) (lf 16712114419))) (node (node (lf 18143082815497) (lf 927848735286345744) (lf 14495973412) (lf 18143082815497)) (node (lf 8929061901273685835922) (lf 783709903683698712) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555816989) (lf 9150666037728258162766) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619436) (lf 1004423676739420234) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12282159251) (lf 1135014320159031342) (lf 118759201636402) (lf 12282159251)) (node (lf 1564859) (lf 7084369465202851627036) (lf 1564859) (lf 1564859)) (node (lf 134156258181349) (lf 990866691188293640) (lf 134156258181349) (lf 134156258181349)) (node (lf 3260675) (lf 7748299118475156291592) (lf 3260675) (lf 3260675))) (node (node (lf 10537312397) (lf 113262784675918) (lf 8560280157574954451026) (lf 10537312397)) (node (lf 1486246157188947978) (lf 9150485876150976970798) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 7584211047) (lf 1004413777510744084) (lf 7584211047) (lf 7584211047)) (node (lf 3506487) (lf 891789696731217932) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 8560054939110678544396) (lf 1204359)) (node (lf 1826977) (lf 1080981571400237142) (lf 1826977) (lf 1826977)) (node (lf 129757137682572) (lf 864791190456238134) (lf 129757137682572) (lf 129757137682572)) (node (lf 1657395039200723052) (lf 122606686879780) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2885902347) (lf 3408241) (lf 9002920916466635718676) (lf 2885902347)) (node (lf 1053944578863022218) (lf 864770299735310352) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804250415255) (lf 8855401031261475225664) (lf 135804250415255) (lf 135804250415255)) (node (lf 9150697582724241866934) (lf 1004411580500721714) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570207763) (lf 89620398997528) (lf 1062970465587003428) (lf 5570207763)) (node (lf 1107989974220161190) (lf 864774696976515096) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827035) (lf 1135024762163822678) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 1098993765584724050) (lf 1056879) (lf 1056879))) (node (node (lf 720660063086346376) (lf 963877535123947578) (lf 1062958370958917688) (lf 720660063086346376)) (node (lf 47834058006599) (lf 900805693824106524) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 765688908842614796) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195157) (lf 972870987127537672) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 972886380558991372) (lf 2483200005)) (node (lf 2214797329) (lf 1135039058432458864) (lf 2214797329) (lf 2214797329)) (node (lf 1974479) (lf 963870382258569270) (lf 1974479) (lf 1974479)) (node (lf 7852679219) (lf 14497079332) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 765703198936973348) (lf 9887580933094851559428)) (node (lf 11745452175) (lf 1116971880478834704) (lf 11745452175) (lf 11745452175)) (node (lf 136354006220952) (lf 963880277192114248) (lf 136354006220952) (lf 136354006220952)) (node (lf 141303956185305) (lf 120959097602104) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1220629) (lf 107212853379100) (lf 990910676418134054) (lf 1220629)) (node (lf 11585104751532957843482) (lf 927825092565123096) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925349) (lf 14967046207) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 1044957723861254236) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 963875884313002048) (lf 1062977062656868408) (lf 12550643867)) (node (lf 7896134315035445444742) (lf 9150566931048665137180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063176) (lf 122610043158540) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473695) (lf 8117459179931387346952) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 8707908114877520871436) (lf 9597689991)) (node (lf 1368227) (lf 6862891436130552741904) (lf 1368227) (lf 1368227)) (node (lf 12470512453668838203410) (lf 8855337977568157040698) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 66528306159701) (lf 1004400584578973734) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956875) (lf 878285499884830736) (lf 97860293378084) (lf 9731956875)) (node (lf 131954281660560) (lf 7600761203478323494936) (lf 131954281660560) (lf 131954281660560)) (node (lf 121510733439131) (lf 963883575726997582) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 1044943972181205062) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312389) (lf 900827139535339566) (lf 8707755008982864412714) (lf 10537312389)) (node (lf 16980074653) (lf 9150666008041444212760) (lf 16980074653) (lf 16980074653)) (node (lf 7852597349) (lf 122604673761288) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 630578717038575624) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164980977407000588) (lf 109964249792584) (lf 9003074066341757288518) (lf 10478164980977407000588)) (node (lf 15638143177) (lf 9297996778346138517550) (lf 15638143177) (lf 15638143177)) (node (lf 15772246187) (lf 1004393986301149204) (lf 15772246187) (lf 15772246187)) (node (lf 3457325) (lf 666609713080860684) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205143287027277828) (lf 3514795) (lf 8560054943508725055508) (lf 9740205143287027277828)) (node (lf 8486322024707295297670) (lf 7084369458605781860368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241820693) (lf 9150485886046581620800) (lf 6241820693) (lf 6241820693)) (node (lf 16712114405) (lf 1099000915765919782) (lf 16712114405) (lf 16712114405))) (node (node (lf 1224996691971784716) (lf 981874338628845584) (lf 134148203675684) (lf 1224996691971784716)) (node (lf 2007189) (lf 9297942723055982067736) (lf 2007189) (lf 2007189)) (node (lf 68725987057749) (lf 117654187327572) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025498824900700) (lf 1098989367538212938) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429905047) (lf 878307492667850806) (lf 8560199075189475590194) (lf 14429905047)) (node (lf 1441222253865320504) (lf 9150404801462079504412) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7449927719) (lf 1044957718224109576) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 765686706262540296) (lf 3350935) (lf 3350935))) (node (node (lf 8117288054694580748428) (lf 1135020368882270286) (lf 9003056058540317540434) (lf 8117288054694580748428)) (node (lf 13893197963) (lf 95663954755630) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 118760074805268) (lf 7449927759) (lf 7449927759)) (node (lf 3277113) (lf 1044912086343516172) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 7748380185467472363532) (lf 286725)) (node (lf 221207) (lf 6443139107) (lf 1062977069904658536) (lf 221207)) (node (lf 8634058124478159274122) (lf 1080959575597514798) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 1004423673115541524) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268778629) (lf 3342691) (lf 891794094777892884) (lf 10268778629)) (node (lf 15570616456) (lf 9150404794865009737744) (lf 15570616456) (lf 15570616456)) (node (lf 65426781003847) (lf 927847082797678656) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147447) (lf 1004413778987139114) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520417976457) (lf 1080971122617221136) (lf 1098987168514752548) (lf 88520417976457)) (node (lf 31339772698647) (lf 819738701508034584) (lf 31339772698647) (lf 31339772698647)) (node (lf 12839366271999406669852) (lf 1117012562409111636) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599005) (lf 990907379560972370) (lf 16980599005) (lf 16980599005))) (node (node (lf 31337759285257) (lf 100066497658934) (lf 1044953872751984690) (lf 31337759285257)) (node (lf 17248559265) (lf 7379562406379015110684) (lf 17248559265) (lf 17248559265)) (node (lf 15638257831) (lf 1098953083654496264) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 118756382900232) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3162439) (lf 972875385442549772) (lf 1335443)) (node (lf 1237135) (lf 1080983770423492698) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339945998) (lf 8855337975369133785142) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194345) (lf 12818251812) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476770955) (lf 3539313) (lf 9002956945263654748180) (lf 11476770955)) (node (lf 7315169293) (lf 8043681215233716191248) (lf 7315169293) (lf 7315169293)) (node (lf 9076798002144061571270) (lf 9298140903429819285568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077753) (lf 1004423675128807474) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570453523) (lf 878297595318222876) (lf 6567806593440074252326) (lf 5570453523)) (node (lf 66524816023607) (lf 9150449835259330035736) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450695200) (lf 9298276025712291807322) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974959) (lf 127557845901416) (lf 974959) (lf 974959))) (node (node (lf 1269787) (lf 1080971125435793466) (lf 990907372917112888) (lf 1269787)) (node (lf 12027664488512367419398) (lf 7896134290838605381660) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 13282196226605860028488) (lf 891817738975625228) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3424537) (lf 8117369107938839773192) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 8117513225325939146764) (lf 10000375941)) (node (lf 6510092321) (lf 6420151563962208682000) (lf 6510092321) (lf 6510092321)) (node (lf 1974417) (lf 1135007169977778230) (lf 1974417) (lf 1974417)) (node (lf 16846332147) (lf 122610311200804) (lf 16846332147) (lf 16846332147))) (node (node (lf 702640716170477700) (lf 3473789) (lf 990883183660941348) (lf 702640716170477700)) (node (lf 131403384971431) (lf 8855419019271705673744) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278219) (lf 1135017065582329928) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410180968664) (lf 129757338239032) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 83418980732527781374738436) (lf 107212853477404) (lf 9003074048749571244070) (lf 83418980732527781374738436)) (node (lf 16845856939) (lf 1080947480969510936) (lf 16845856939) (lf 16845856939)) (node (lf 1990887) (lf 860268901815189512) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 1099000919389798492) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 107215269396544) (lf 8117513257211776352326) (lf 14698111115)) (node (lf 7047028807) (lf 9150666010240467468316) (lf 7047028807) (lf 7047028807)) (node (lf 8255266891) (lf 1044912086343999500) (lf 8255266891) (lf 8255266891)) (node (lf 3227941) (lf 8707809033486695284744) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 81367618846740) (lf 13355835527)) (node (lf 56628540137479) (lf 702640713149677584) (lf 56628540137479) (lf 56628540137479)) (node (lf 981902380672499858) (lf 963872581281824826) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389332) (lf 118758396649510) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892706443) (lf 878301992559493136) (lf 990889780730806308) (lf 13892706443)) (node (lf 11289920813158002606098) (lf 9150287705672744402968) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191345281055680184474) (lf 1135020364117213262) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 1098987173548294214) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691175955) (lf 981891932828155950) (lf 1044953872215113770) (lf 3691175955)) (node (lf 138551351525532) (lf 7379481341585722294300) (lf 138551351525532) (lf 138551351525532)) (node (lf 7315693605) (lf 1004413776705437704) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 7305541231908302716936) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361549) (lf 1135017070347386952) (lf 9003002010946742485066) (lf 10537361549)) (node (lf 1663051) (lf 864786792409727022) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 105013293023252) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522863) (lf 8117234002149041668108) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 9518673074317735018500) (lf 3408193) (lf 9002758782482003574796) (lf 9518673074317735018500)) (node (lf 778263) (lf 131954482479188) (lf 9003056064037875679324) (lf 778263)) (node (lf 15906611403) (lf 9298239972726016966702) (lf 15906611403) (lf 15906611403)) (node (lf 16040714415) (lf 1062954525352886292) (lf 16040714415) (lf 16040714415))) (node (node (lf 13490135177) (lf 3342697) (lf 1044916484390191124) (lf 13490135177)) (node (lf 58827831894059) (lf 8855274904083629555728) (lf 58827831894059) (lf 58827831894059)) (node (lf 12618104422856248672278) (lf 963875879145603136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 1044940128319766570) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187981) (lf 1135014318145765392) (lf 1062964968028782628) (lf 1187981)) (node (lf 93696104730989123407855638) (lf 7379535382582227583000) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353181) (lf 138546787385428) (lf 16980353181) (lf 16980353181)) (node (lf 17249050861) (lf 1044950569250971730) (lf 17249050861) (lf 17249050861))) (node (node (lf 84122774184073) (lf 1135007172595253302) (lf 9003001997752602951730) (lf 84122774184073)) (node (lf 5704851461) (lf 864776896805077020) (lf 5704851461) (lf 5704851461)) (node (lf 16577781927) (lf 1004384090159480844) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 1098953083654012936) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3342663) (lf 909804095509299212) (lf 872488965)) (node (lf 1826959) (lf 131948912312355) (lf 1826959) (lf 1826959)) (node (lf 13893197967) (lf 927841585239539766) (lf 13893197967) (lf 13893197967)) (node (lf 17248952557) (lf 122608834625572) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624500363) (lf 3309941) (lf 1098997066267262996) (lf 13624500363)) (node (lf 1433647) (lf 9298059812248247402512) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 9150666030031676768320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 1099000916571226162) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161191059) (lf 878304192388087836) (lf 118758396330022) (lf 14161191059)) (node (lf 1405189058732695606) (lf 900803494800850968) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 942181) (lf 9298276037806919712880) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 129756868477023) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 1135014320964337722) (lf 120960775323704) (lf 6107144219)) (node (lf 118211393167559) (lf 981870486714220572) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835899593) (lf 909804096918732812) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391773) (lf 945830694041878536) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3227987) (lf 990910674673303564) (lf 1543577607)) (node (lf 10805780625) (lf 684626313834856464) (lf 10805780625) (lf 10805780625)) (node (lf 63227757764691) (lf 7600923351756606799930) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880243) (lf 129755190755364) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 3383707) (lf 891806189405683748) (lf 3154255887)) (node (lf 1974447) (lf 1134986279256850448) (lf 1974447) (lf 1974447)) (node (lf 50033349713947) (lf 9298140907827865796680) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615707) (lf 945864779774967878) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981046451145187332) (lf 1134996726765027356) (lf 9002812842170206535722) (lf 10182981046451145187332)) (node (lf 138001260044443) (lf 8855401009271242670104) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 74773166325768) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 1099005865245966440) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237069837) (lf 1116999922857476160) (lf 1044953874094161990) (lf 51129237069837)) (node (lf 1477237857281687560) (lf 819750795330633774) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16846266603) (lf 1098983321835044876) (lf 16846266603) (lf 16846266603)) (node (lf 3162407) (lf 1062968268442927112) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3277149) (lf 1044916484390027284) (lf 7305658333200028598407)) (node (lf 10847144912192639614982) (lf 6862972500923845558288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241820755) (lf 9150666026733141884986) (lf 6241820755) (lf 6241820755)) (node (lf 13724936101522781798484) (lf 1044926379995160614) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7600842263877932630150) (lf 878307490117713936) (lf 108856349229092) (lf 7600842263877932630150)) (node (lf 16308953267) (lf 7084333434206809341976) (lf 16308953267) (lf 16308953267)) (node (lf 1810525) (lf 1080977167783559246) (lf 1810525) (lf 1810525)) (node (lf 68727732084845) (lf 1004418179181199434) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268893319) (lf 1080971124630487086) (lf 9003001993354556440618) (lf 10268893319)) (node (lf 516151) (lf 8855220867485170778140) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 118756383383560) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 8707493781512778776584) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682645) (lf 963883583041880142) (lf 1044953874899468370) (lf 121506840682645)) (node (lf 1486246157188972619) (lf 7600959373956556062766) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1135039063399416036) (lf 1004411578487455764) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3309875) (lf 747674506507878412) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 7748398199865981878284) (lf 1335429)) (node (lf 1319063) (lf 981902379597906006) (lf 1319063) (lf 1319063)) (node (lf 1810573) (lf 7379562420672666271798) (lf 1810573) (lf 1810573)) (node (lf 13577380161132323242088) (lf 1099000914557960212) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033271307) (lf 3342701) (lf 8117459186528457113620) (lf 5033271307)) (node (lf 837765199679471754) (lf 7600923328666862616592) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311441748119) (lf 1116998268757901376) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 1098983323848310826) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 878307490654584856) (lf 129756868476964) (lf 1204243)) (node (lf 135801968418983) (lf 9297996766251510611992) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 981902372954128470) (lf 778331) (lf 778331)) (node (lf 16980484317) (lf 1062972121699680338) (lf 16980484317) (lf 16980484317))) (node (node (lf 119307817394325) (lf 900827140340645946) (lf 945864778902454328) (lf 119307817394325)) (node (lf 1459221260487163908) (lf 7600959364060951412764) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 66528037642343) (lf 860278797688422412) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490065) (lf 6567806576947399835656) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1044912086343680012) (lf 1409392645)) (node (lf 2214830097) (lf 138549404860512) (lf 2214830097) (lf 2214830097)) (node (lf 131405532684431) (lf 1080963973643927606) (lf 131405532684431) (lf 131405532684431)) (node (lf 2105585) (lf 115461539381284) (lf 2105585) (lf 2105585))) (node (node (lf 1946263563) (lf 3449251) (lf 8707908119275567382548) (lf 1946263563)) (node (lf 11142328850567594819598) (lf 981863889644453904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136903761928345) (lf 8043708267617806041160) (lf 136903761928345) (lf 136903761928345)) (node (lf 141303956283625) (lf 14497079352) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161240211) (lf 927831143905607708) (lf 8560199068592405823526) (lf 14161240211)) (node (lf 11584834533905444192282) (lf 927825091759816728) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 876579) (lf 122608834625599) (lf 876579) (lf 876579)) (node (lf 2105535) (lf 134155385634932) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 927848738507571264) (lf 1044956066809086008) (lf 6107389979)) (node (lf 127008023109831) (lf 1134992876326518812) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712081641) (lf 1004418175020449804) (lf 16712081641) (lf 16712081641)) (node (lf 3522845) (lf 1062924286098341896) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 8560280119092047478796) (lf 4764852231)) (node (lf 319523) (lf 9150269686876188377104) (lf 319523) (lf 319523)) (node (lf 12470512453668972429395) (lf 9298023806540972556346) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 9224480056519836713138) (lf 134148203995172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154239495) (lf 107214866432035) (lf 990885382684229668) (lf 3154239495)) (node (lf 1581201) (lf 6420169582758764707864) (lf 1581201) (lf 1581201)) (node (lf 104576584825607806998102042) (lf 9150666034429723279432) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255135803) (lf 990900782491205702) (lf 8255135803) (lf 8255135803))) (node (node (lf 86321931657349) (lf 878304193596047406) (lf 1062942977796014122) (lf 86321931657349)) (node (lf 16980123835) (lf 1080947480969609240) (lf 16980123835) (lf 16980123835)) (node (lf 8929278100447367282850) (lf 860280996443275272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 1099008059235991647) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127537679366701088780) (lf 109964249694280) (lf 8707854103567829532742) (lf 85837127537679366701088780)) (node (lf 128107668906183) (lf 8043618181331607306286) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 81370236092436) (lf 16040943787) (lf 16040943787)) (node (lf 3326247) (lf 9003001974662858768392) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205138888510980100) (lf 3440993) (lf 9002758786880050085908) (lf 9740205138888510980100)) (node (lf 12282290311) (lf 783705506442493968) (lf 12282290311) (lf 12282290311)) (node (lf 5704933397) (lf 8043681241621995257920) (lf 5704933397) (lf 5704933397)) (node (lf 16980549875) (lf 1062972118746890278) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035172900632860393480) (lf 89619862028304) (lf 120952453529636) (lf 10035172900632860393480)) (node (lf 1466517) (lf 783709904489005080) (lf 1466517) (lf 1466517)) (node (lf 68725718605909) (lf 9298239990318203011150) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227619420) (lf 1044946171204460618) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429642899) (lf 837769597188259894) (lf 972886383109128242) (lf 14429642899)) (node (lf 1564855) (lf 7379517370382741323804) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 1004423672310235144) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 972858892499451912) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 1080977171206242382) (lf 8707854110164899299410) (lf 121506572181645)) (node (lf 12175328519692063694858) (lf 9298059828740921819182) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7584211023) (lf 945860935041040404) (lf 7584211023) (lf 7584211023)) (node (lf 3522871) (lf 945832893064970252) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 9002776796880513089548) (lf 1597575)) (node (lf 1269911) (lf 1117010368419266646) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 8855301946572114755638) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 105014769303588) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5033385995) (lf 3441009) (lf 972892978165727252) (lf 5033385995)) (node (lf 8633913991695749628042) (lf 8855301925681393827856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804116164807) (lf 9298122889031309770816) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 1004418177570586674) (lf 2039929) (lf 2039929))) (node (node (lf 3422740499) (lf 107212585041944) (lf 1098999263142838308) (lf 3422740499)) (node (lf 1107989974220161174) (lf 7896071238244798824472) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827031) (lf 9298239994716249522262) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 1099000918718709842) (lf 1056863) (lf 1056863))) (node (node (lf 972865490711134356) (lf 981891933633462330) (lf 1098987168514752568) (lf 972865490711134356)) (node (lf 56630151028807) (lf 8855337961075482624028) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282196226605860044900) (lf 860285394758287372) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277077) (lf 8117333079141820743688) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3342667) (lf 8560181039900245147660) (lf 172037)) (node (lf 4362346521) (lf 1135039060579942512) (lf 4362346521) (lf 4362346521)) (node (lf 1695889) (lf 8855401025763917086774) (lf 1695889) (lf 1695889)) (node (lf 8255332435) (lf 14496292900) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731940491) (lf 3375485) (lf 91263223513124) (lf 9731940491)) (node (lf 16040452267) (lf 1134986279256752144) (lf 16040452267) (lf 16040452267)) (node (lf 1117012018962432152) (lf 981894675970031688) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1153058410315284712) (lf 127556167467064) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 46731190509587) (lf 963877533110681628) (lf 1044953871946678310) (lf 46731190509587)) (node (lf 12550824107) (lf 9150512885654113337368) (lf 12550824107) (lf 12550824107)) (node (lf 1990885) (lf 127558314950719) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 1062970471157170268) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 963877535526600768) (lf 1099005860212703288) (lf 14698127515)) (node (lf 8486430125394151096454) (lf 9298140883638609985564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 990896930777956364) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 8707754990291166740488) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 9003056020057410568204) (lf 10134560903)) (node (lf 1400995) (lf 7084252365015470014480) (lf 1400995) (lf 1400995)) (node (lf 12470512453668972421138) (lf 927843784262795322) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 68727329415253) (lf 122606687027238) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731956871) (lf 734172510832263184) (lf 891810587452260388) (lf 9731956871)) (node (lf 1466419) (lf 702645110390882328) (lf 1466419) (lf 1466419)) (node (lf 138003542139035) (lf 981897974504915022) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980598971) (lf 1044957722384859206) (lf 16980598971) (lf 16980598971))) (node (node (lf 702645114753925252) (lf 927848737299611694) (lf 8560199070791429079082) (lf 702645114753925252)) (node (lf 1581213) (lf 9298239960631389061144) (lf 1581213) (lf 1581213)) (node (lf 860261) (lf 891817738707189768) (lf 860261) (lf 860261)) (node (lf 8657838145) (lf 6124949611188743929864) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164982626875768844) (lf 1080973872671359048) (lf 8117513259410799607882) (lf 10478164982626875768844)) (node (lf 14564270217) (lf 7379562416274619760686) (lf 14564270217) (lf 14564270217)) (node (lf 9224444023324234301610) (lf 860280997248581652) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 6272559594774731063308) (lf 3359023) (lf 3359023)))) (node (node (node (lf 84122371432583) (lf 3539297) (lf 8707628896098669903892) (lf 84122371432583)) (node (lf 1368201) (lf 7379517363785671557136) (lf 1368201) (lf 1368201)) (node (lf 64327672045589) (lf 9298059838636526469184) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549861) (lf 105014769418282) (lf 16980549861) (lf 16980549861))) (node (node (lf 1224996691971784712) (lf 981891930814890000) (lf 118760543928356) (lf 1224996691971784712)) (node (lf 16376021140) (lf 7084369463003828371480) (lf 16376021140) (lf 16376021140)) (node (lf 53332555767837) (lf 1080981565829988436) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245805) (lf 1099000918181838922) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7896026202252887867526) (lf 900827140072210486) (lf 9002920932959310135346) (lf 7896026202252887867526)) (node (lf 11806492703664705568800) (lf 7379535384781250838556) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 1062954524547579912) (lf 6912794663) (lf 6912794663)) (node (lf 3178761) (lf 801715503818375176) (lf 3178761) (lf 3178761))) (node (node (lf 270363) (lf 117660831105108) (lf 9003074072938827055186) (lf 270363)) (node (lf 15772377291) (lf 1080959575597416494) (lf 15772377291) (lf 15772377291)) (node (lf 7449731119) (lf 118757188689940) (lf 7449731119) (lf 7449731119)) (node (lf 3309881) (lf 1062926485121433612) (lf 3309881) (lf 3309881)))))))
set_option maxRecDepth 524288 in
private def p39612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x147c25e52f18a3a147c23252ef8b1e162c3a542e784b60b9a976c24903394bae1c6812f08d14ba6973906908de41b2973c47d08ee4432972c38d08d14b8e2bc80530b464b8603c92df911a1e1e4388786a5bb093c0d1524387120f5c2c283be8fbf490c3ef52db819e0ada96cc5dd015e0a7296bc55f0b454b5630686090aad4b4e90e83e4a5a30f341e491cea59f2b3405c8bc2a59b40cc0c38fe4a5970f342af8396a5931ce439786c4a58f00ec962c5650731208e4388822a587085410f81a28f4321c43d046338c66189c3a552c183a6497441392bf904a1e8e40587a2a57b3f1423a8fd6a57715142a386eaa57317e41b880cf05694ade46088c311394ad63a8838186d6091c1c052b38bf2179430e52b18ea60dfa294c5150eb614a2957c1a50f354ab694887610e951fa61c485210a3e0f0a0d2c8bb0fd106860d0821703494aae09c846c861f0dbc18752a98d8e207290ac36b24294a9e01a8394a54b147c915802b037208c2951c80d2543233c3ef529f8a2a14a40eb929d90ea1ebe46187aea537094494cc17303454a5e3ad85150bee10a494ac61f2527490c42052918db61b642ab528f8baa1842946c20901f94a1e0d784d4a50b17e430f5273902a21ee43e887aa4cb05c412881a2a3431b5c0db833a906b14741ba86e90e95209e240811b0299098e2b082628f0315fc02d83aa8ef301dc3b7c7c50d8f22f43c04111a4e604448d88571236a1f2c3bc88230d8e45d431e87c30ede20d43f4856f236643d402082550ab2150c2a0853f0a7a0e541cc928524ca11d441391a5234211ac2e084c507ea003405082e922a20cd414e46c7822246c42b891b524ba0bdc845411182223ec41e690f504aa4a342ac928707291b0e36387310d854a3601990f4a5171d8c38c528184aa098a937c857119e1e92413c48108f611d484591af234a04bc4135261a47e206a413c5410a7e11d493741118ab204448da882724ca498441187790f9643d412a928104c549861ca803b2066029493052898a8214ec1ea83be904f43d40208255022246d42ac8827008a422c943925c904f43d40208255104e04448da85590a8615040159285250f208c3bc87cb04c54a1692e8399211611d409791a4a50709440cf526b8492067a413c82721ea00e49359032a503010487a527f818e07840f58230a4fb017c02e801124f644be1a28230912b22cc44a4827904e44bc87a526b80be01740088eb71d7649aa93dc1f1020e031a935c109018e07c40f38230a25f0184897825724d5209e00e804b00c6209c8cc527985464542413c7cb0ef2208c3e1876f104e15e408891b50ab2150429f83c707560e5c242847508d24692088c55921ea0104088927324ef1f2c93ac77910460e52939d0f500820954935c55904c5044693590f5008209542b991b30ab2150429d83c5078e0f348cc8fb100c60efc21591a10b8204441315265878a4992088c7cb0ef2208c87a80410ab249cc84583950ae246c42a185410a763adc75d83c5078e0f348cc8fb100c60efc022843300561f3c0ca8111012149ce3e5877910461f0c3b7883521ea01042b891b10ab2150429d927323420e641ca847d078a0f1c1e691af23323ec403183bf083e0fcc04b8417206549ce939847d081246ba939d0f5008215c48d885590a8214ec1cb83c5078e0f348cc8fb10856018c1df47778eee22b433752718d3605f418f5265a4e2468405780a922a249948195271a4e249d493988230ef21f2c40d876f106a156429d8093004a006c1e39199077e107c1f9853704c643d293aceb71d7600ec01f80352066422c7d89263814a498a939d273236a49ae2b9926aa4e715641cc925d08f611d484591af234a49d49399198a4eb009429f802108d6071c234853b0036004c75b8ebb077e1284073823103de057c0ca8fb1079a49c2939c3c724e346c42b7926ba1ea49ac8d9526fa34a1364235526d906a22ec40d526b85460a9c8a880a7206549a61539032a4cf20d445d87c2a4cb0a8487a52638036004c051810b24be0242930d25d211600840098eb71d760e441ca847b007600d48d790331f6207dc051815f24bf06540c78230a4bb15a401f84810731496e23c811d0299496634d817d0955495e11d82130a4e1ee44678872a4ab1f243cfc8990f3d494e26a821310c6230c3dd52518d621adc3a548b98d5e1ea63d4887d1171493e05380c6a49b0f742de924b8d6a1af43a5523d814e0aec14d47cf825604a411840078af6001c2d1923d0f9d4926290860f08711f5e0b8819c8efb1df43eb52478faa20b6438882ca48b1cb430f88cd2487233c44d5241917620d291fc76f104d001e00380010af609b291ec8bb111143462e185c121a148ee4148836911705cc11848518eee21423b9c77311151fb63bb87ec90531dcc41447eb907222cc42747d18fa222f43f54893906a22ec44952398e9e187a91bc8bd0fa120f63bc883ca46b22ec3e752338f9e22ec3fc52318af6168a917c101245b21e43cac8a30f2948ae0bb817b005548a60bc81750055489e0b7816d0055489606780fea447200446788bea4430dac1c0521f817203da162c25d058a0a5a90ec3c108760f0a90dc47b08de46b290cc3c7079a3eea90bc06500d208c27add2171eb600bc0198fdc9eb7485c7b880391eb5485e0188037007a3d7290ac24706fd) (ReplayFast.packedGroup 6 0x18729e4c1c909d54f1e3d787baa78b1be49e1c7b711954f060db86d70679406680c82a722d14efe0ed93bd8f6603f29ddc17106414ee61fc84e6a76f0a6c1a853b58d361d2a9d9d39324414ec63a99220a75f06fc27553ad8bee109a9d5c59107814ea60d784fb09ab1b3c26a53a7901623229d2c3f909d54e1611d9384a7470ff405853978e9e4e5c294536f8da223342fc828b11364a84400936f05694e8695082b4a73f0fe49cec1c90dd213aa310c14103b1186e310871d0c354e6e11c9398a72f21d443c889911424e5a9ccc75d24414e5e37c87230c394e5614582b4a7271e5c40a5391848e4e3e3af9221271b20549c5c87b0a550ab691082ad0fba204a9c4c75f24414e1e05983e708394e16294929d03b54e0e0688426a7031d6c2fb93710c3d4dfe450861ea6fb06b40ed537b83b64de694e9358a6ef1b7427553758bee0e742145373902e229a9b8d3690a554dbe104833ca6db06bc367844d09a54dae9ac936990f622929b3c79901fd4d96420878ea6c717fc15b53618f32187a9afc1010f671e543d9535d90a220829a9c84d26a54d6e36784d2a68b4adc37c5325844e068a991d3590df24c6e44c8874a61714a4971d22d01fd4b6e1ca88230f7d4b2e4418872a5831dec43952b380ba017c118522fa45e14a2958c213110d4a7e07e861d0f331e64453528d8ad24d12451c6cf11454a1e06880fea4ff1d442809358a4fb202443f527b85120cf292bc4f9264948f611b928ca43f011c93f521d8a2a495a46ac01b24f9234e342932291a30f2c97148cf84764a7a293c7570a4d23363a792b2918708dc90f48c18a2e4c6a45ec035259522ee12e930a916f0dc496d48b386d64ac2456c03f2581228e28b928684c70954131487d808649ea413c03f104d21c612f923c85c7096c17142b586e20ad2433c24324490c461b7831084df095c137426b84ae09aa136c25704d909a612b8268856f0dc415b42b186e20ac2189c36f06250ce61b6833885730dc415c42b386e20aca174c25b05d10b9612d82e486ff0dac1bf437d86d60df240cc3892439135628b84d4884f146c21347b990321ee240bc819102d202640c88088fef20643fb47e790321f9a3d5c8190f551e6640c8798842721f410947b590fa1ed2424c87d1091202e43e88668f2f21f43cb400f9016003a3e6c80b0f991e36405878c8f13202c3c447f190161fc2429c87110a5228645188a0908f228c4234833914620ca3f1c8a30fc51f7645187dc90ab22dc42a485b916e216a418c8b71061226646188c090c7230c43148039186200a3edc8c30fb5220e46788828ef7233c3bd4861919e218242bc8cf10ad210646788409003233c4004891913222b2437c89910dd1ff644c87fc90db22cc4364839916620e23c5c8b30f151fee45e87fa910322ec440476d91761db2426c8bb10991cb646a872c910f234c396488591a21cb2441c8cd0e59172e44885ca8a73220c29c4881910214e23e0c8870a711efe442853884271efc10947bd8f7a084a3dcc7c104251dee3dc8212801f1dec00747758eea003a3b8c771001d1db63b6800e866f0db419b433b86da0cea19ec36d0679135e28b84d689a7145c269448b8a32122a247c519091d123628c848c8923146424844258a361092214c51b08514d6628a85268a47145429145258a2a149299ec25f26794d5e1239330a5ef0e3497b4529848a14a290ac75f24294aae32a92aaa513018c94451a186da4682164c379059110e62908438852f097c14b429b84be0a6a14cc25f0531139628e84e4880f0e2c203431d86ee0c72190c37706410c8e1bb832288cb0e34232435186ea0d4213ec25d04f90a7612f829c858b02ac162446d871a11b2233c38d08cd0f061c483c0895f147c25744ad8a3e12b2255c51f09550c6e1bb831a863f0ddc18f42f584c20bd214fc25f053d0efe1c483be87770e241dd43bd87120ef2235c38d08d5129e28f84a68953147c25444ed8a3a13b2274c51d09d1139e28e84e689d7147427543c387120f0a978c38d25e14b6612f92d8a4b3147c92c527186ee49c29aac11b255f0b9c957814ca6a722a4336535183164d3e43b87a7916e1e9a3ddc7bb04254d3627e931ca69700fc1cb5349a606053242fc87d10bd1fce45b87f2a68f019411853458cda4d0e1cb9341904622ba99fc11b26094cf615e80ab05354cee3d088aea673163c2c386bea66f018403683e4878701b42c883c2a66b03a4072802aa6670ddc3488171063d4cc628a875f0a4d4cbe3af84ff02824c3494e9328a65b11d4240909e88d30e34234532b89fe4c72994c239264f06b40ec53238eae146498d844d10c2218c46788c310e621649918526a64b06b428c931b089a218443188cf11861eb442c81d92647080424753218eae13fc986823b263f21fc0ec87b790321eda98ec24725fd4c6e0db86d7089a134a98cc24f03394a3605c928d03ad14ae28a852aa62f147c25c5315a15611f490053138c0618042ab531186ee05c418d530f90ee22d645b88b4a61b145411d84ff0a4d4c2e15d8298a61342d423b91f8a60f1cc439c8718a60b00fc0a59303a57e0e5a234c65508d10ece28f8697076612b2980ce1708ee3c7a234c13908d14bfe28a875f0a4e49cc91052fd808e493a97dc215043e067297cc21d0456067297bc12f08d54bd6237910aa5e7)) (q (ReplayFast.packedGroup 6 0x386414b556f879a4b5aab6c1f902bd55ae13f8d96aad30dd41bb812d05e9559e0859565808a06641ef8090a9df53bc3ef88b6aac71364232533f89024cfaab0c69f2ab30104aac9280aabf014c03c555d9b0a1a9c6ad555b807a061ca71541ba836167aaacc7c50ee654229f8d3f12501555eaa89280aaab014c0c38078aaa7029c14f555187961f2c41192a6aa9f184c16e554d86ea0de42ee80af053d552e41295498f9a098aaa3c85f110d55160198262a8b351642d15543a83616822e1c5c3110155061408d96a71717241f947f5a7161fd2a0ec561283a098aa9fc76f00f154f628d80db0425292652483271499543e08d950eaa77214c3e54f2786ee0de473cc59100da09f2735ceb71e661a9c7934e5b807a061ca874e198a8a006c13e4ddb86f20dcc318810f05b9365e6cb8e6b1cb6376c70c847b05fa39e270cce192a7301042b693f3a7e60e62a9bc7cd2501510ea2181d8aa6b1a7c26143a58af20e92a99c4932a5b018c1e054f7814217241fa4e5baa5a11f472d4e73892612ea72dce6b1b2f38641ba837329ee396c15182a11ce6365ca98c7172a5f07ec1b3552d9c3200f42b6952d0f964a02a96ce190ada00f4a95c823073154a60fd837506e6549e38a8366aa4b1f244488668aa472f341948aeea9ef3864a8a951329ed54863248680aa3f0dd41bb951d8272195417a551b995e0ca460f551986f20dcca8bc63505b954561ba83792a21544e1ba8379281d4cee31e811b26760b9c3f781a50f4222a40a5832b0cd94cee193832502964cec33654f9a9f24a02a88c0a7052d543e0a5925504c554361e5857900a60eaaa85c03d029649549405509878e15e496b550786f20dcc16e550589264baaa81c49307ae54062c283c0a9ff190c093845aa9fb0a1436254fb82260242a7cc66d11221f22a7bce73054e365aa7ac63d0cd953ce32492f6a9e348b4a1654ef8bf21872a76c36d0da2220aa75c75d279f090c9e754e9848e091454b54238ca6508aa73c6d10df153963cd814aa8cf1654a3383e4a84b036ca125481841203fa42ec24501a25204295484781a2217442b884710e610a438e942ca9c701e4a70c76f2501537e028803500f24aa41c954dd83921ba427454778ea251daa6dc0dd01be00aaa6cd39306fd535e0d694d58da20ceaa69c75109e64d62a68c75f28595106122944086231a240b58310a99f0a2ca0854cd8a02076aa65c1650d0a123aa64c5f70c39531e27d84f91a1d531611d81af09ea4dea9fdc32927f5530e194816329831a1c18854bf8bca1bf2a5ec17d095d2ba62798ae8a9771b3c99154b984820632a5bc6850d594fee0b193faa96b04dc0998230a96701140af53fb8eae09049fd54b186ea06f411854af837e0ffc275543780e650daa56c27105914e26123880d271152ae9a08666a747039c9d154a985164f02a53c5bd050d528619e94a124415296123828b0dae06dc9c494a3867a5286401880ea93f515c1ca549d8ba60a6a3ecc5f905160aac3ec87dd2542204c15a82032731526e95182b4a933091c9c453ff8a124ffaa4bc199050d525636b9462a85f220ca17549381a208dc93fd27f292348b407e543f8eb60914a1f5433a86603f29f5c24527d603faa47c043018d4d7e9af81d4a58314540b292c10a555236028826ea917176c14e5489847649faa43c6cf0df152160228090a907033c9b388cca903109ca3fc84710f151f627e824128ed51ee0be84aca8f305cc256539789fa4e5aa3bd35926374c6c37b53238ea24c8aa3ac38d0716139aa31c28b2572518c19e547385164ae2a38c40128df071c275546d8e9e08dc2f2940381724a7a422d403108951ae3dc884aa8d305ac34492b0a8cf01c407f5465a786076aa31c8030fc14f160d686d1278a076a9cbc5e5272d51869e186f6a8bf011c063545d85be0c7aa2dc1af09a551663b98538a8af168ca2ac7731039514e02292b30055514698d9358a89f1e9c408837ea89b16341e053a58dba4e92a25c7af03b54f2614d82970bba4f22a24d3451199511e4318874a88b48840ed94438f6a2052a20c0d101f94fc69f88396a87f17dc068929ea87b215c439852a8eeb1fb43ba543b8fbe1872a1cc1b9037600aaa1bc163031950d61188315059150ce3ca87bc9087218c4215431908250be44d861ca85b0914295542b8a56507e2fc80cf10e621e4950879511424ae4a0f80fca8531d4c9e754278d261d2aa12c5ff084d508e327874aa84317fc15a541f854a1872a0ec5a328371dcc3e25419819e17e494f5417a6ca03f2418c87710620f3aa0ac0cf01f9504e3a89358a82306b4368833ca81f174c14c488b8a3e222aa06c7532817488437c94099132203a419c83310f1501e0ab815100555016145833ca807216c248540180e603fa9ffc6dd27fb06fc9d25371a6e218729fdc52b269e06329fcc5f927994fde05c93e8a79b1d749e653f58f4e1e4a9dac51f27694fce94093f18f9a20929f7c07327db04049f5d22d0a554fa6067828b01fa4ae49f3d2a10f1d4f96113819ca7c7036c21453e1846e02e406785f90e9e4f7e2f2929ea7bb14049c253db8472140497f53d98dd213b29c2c23b017214a49c2887904121e5407e53d7873a1a240b58490a7ab05c418f53838bee4e0a9e9c0d108520f2c30f53d1819e4f3e910939301f94f369cd93cba6e6) (q (ReplayFast.packedGroup 6 0x367c6c5811b051a366c6d1830325021f0c91a81a505ce14cc31c864304de36cc025805100b635046d38db906ea0de41ec849307824b942a28021053d0a3614695389bc74ec46d6c77b10190a3608d856d008211dc23e84811b6636fc6dc8dcf0c92368c6af830325021f0c91a81a524820b9c17185350a6609ac137828d0096014402d8d411b4e0f6424983bd08ca107c26284d907ee36b26a3c37506e654e46a38de308fa1204752951f1d59351ea9c95271a8e379c23e847b08de382470a8df71bfa15c432486bb0d021c4c1518e0e9bcf54e4a938d471bce11dc2408deb1e863ce47838f210ae2192435d8f3f0d0137aea9482fe9bcf382470195291c2a37f423a8df70ada01046af92812aba1f0c29885770afe49046f583d709260eec1e0841f003a119c26284d91be202841fb4d479d7a351c70181fb2a82379aaaec56d0082357c12b863d25021f0c44085c9082237c2aa0cd5f0af615b4020830325021f0c91a81a504de002c173863d2ab9351e6af857b0ada01041bc837308de37dc6fe8de706064a043e1923504de5504025805b1a8e37ac08483d909260ef476bc43d05b93af62b68041023611f424092810f861f2c91a87a12aba07340fd81451e4206046af857b1d7a55041818d7304de010c025805b1dae04241ec8090aabb0dd41b983672aba1c5479fc71305463cfaabac239288955761b9837506ce3d0c38b82a31ea9549ea8a837506e6377c23e84811d1a3a5ca8fc1fb2a4d50a62b695a6a55f049c321845c9a6b0c0c19847c185d21fc43e0411f8bc6047c7134c1b9d7e05321b4c25701320154007411f9b22047c1b482fd1caa11ec20b8e42979f14f4457c54d0d010da66ea848108fa3954a948e42823f388c6af8303023e14bc2b285691c9e0da472a48a9898e11721b4c37506e61c4c1b382fd039a375408d803f255d047e71188af1abe0c0c6c88d351152048c08f810f06d20ddc1bc8373179e306c54080cf048650ca454cdd51b22043c6af830306ee0de41b982fd1caa18f417381a5115219bc5e78a811836033c9f9c243285122be7118d91023600fc08788af1e9f052c75fc79f10420e62457c03f1abe0c0c6c881871a9a010c4578d5f0096018c715857f050a39241e3839704de3ac63be8824915f22bc1ef8e3c9ad309ac3f5c53305cd178e2f187eb1ad122be0c08187012235323f5c5e31d7e36443f595691baa00fc1ba837705ea045ca8f8e3708ea18ec7a7866d24ba20943d1814b2b36389a3f5d51f1c6e11d431d854d1d62387c4578e4f27e6106c2098e431c6202842e484c708ba1fac1fa53f3aaf64fcaa97c475073122be45793f385ee3752457d51f1c6e11d431d9575115e19bc376837506e61bc4a978e429e9f55d44574f01830e3c02786d23504d93c061e693049d7f15a42f18d6985f239522f1c56d05ee178c6b4955d1e023afc02095a29d7f547c7868477023a01041ba83771e9e192c17a8ebf002a007494087cb0f42208c0a583970302061c1e280911af13c06ad280412b460104a8f8f0127e5569e41287cd1e3701049404f0188ee3c0435d8f1aab4b547c747847708fa120478d8f070ae2192c38a8680ab474a04ad0c7cb2aeb208c92e555daa3e0be46fb80411c2a11d49f94d6985ee35a40878d8a9ad3357caae80f10082178ca8f92810f961e1ca9b95751d1e11dc0848d68ab370ddc1b9959386520cac60d55759abe010407892810f961e1ca9b8dc5050a3502aaec10f1b45554e2b79574aa6f01440c380749dcf54dc4584aeb864e0cac5754eb186ea0de4aa94e8f80824fca6edc6350b79361602880788bc7547c16f8d5f04ae15ec020959305f655a431c82630f861f2c3e487c5246a220441188910ee6376c2f18d8500a20f341378e8f04d9178e2f183949b0b35a46c2955d1cd711d43364ddb9b66373cacd8da28bc70f1c2ca8ddb1dce178c3538e6b2b423ac22f1cd5f0af6167c1cc866908ea178c7894ee79dce3cccad0c0632acd566e23a86a70cd9564ea8f95931bee362cacd846f082e380aacfc26500e20a1aaced54b1179566e020959984c6565ea9587caab27010413187cb1046497402082630f96208c3d0951f06ea0ddcac98db31b9e047423b864b117a0e5c0a582f51a820f140c09595802a0074a7d55938082098c3e588232a3e564c1cc847d082e3c1aac9c7cb1046562e23b8398aa8301c4aa0556b821e541aaa0c5951e4f357c13282869d1f1f143b987cb0f0e01dc03c85a3019e08f40b183290d0e03f418787f30f25365e04b84c707e9357e6cb827f2a82365cab58e8f0ac23c9c6af8395104a1f34aa0956b04c63a3aaa0c0412ad53a3eaa0958b1d1e10647a44e8faad655046cb82a31d1d562eaa08dc52ad655046cb82a11d1f55c47475585812e0fcaab5d56b2b0a562aac8c03500763502aa6cd9b2a9a36b2ac7c5790b4156360309564a47748ec1f9558baa8239242af8d971e4e09fc6af8395103a1dcc4128789103648fc7158d4d00a615e4a84955f07561a7c0c08485097a38f2ac4c64925c9561e93b9280ab0b010401a8d4cab07305c1948c7cab03153414f557f8d7616f2abec3c92abd55ee08d811d1c46547c71b5579a5520e5aabbc035072e4aa403b55758c5616f2ab9c035104a20743c4877300f20ca496b4d5f878e0f346af557186ea0ddc1bc8e198532) (ReplayFast.packedGroup 6 0x2d5406c8ec300ae38340c383df1af9015e0a595bb1e22148428f8cdd01b205947958cff16aa0e5c40d8a071b923b7c1208d3f0a2604f404c805700a606243d2877b036b13245708f3c813304f406c85210a3e33740b289e91e5633fc5aa83971036281c1208d3f0a261db40da8f4d03121e943bd809b013221964328ef89e9b148428f8cdd01b2090467f8d3f2aee032c960875b0ebe338c16c8c809ce3016c2bf83a89b930f445aa4a078296147cadd8f110a3a14846818cfd19c2281c22a845307d63b7c1e183d9050d0fae28e852107460e843b6888101260fac2df84071df12d5606c81810a3e2d5267fc0d90302147c1e28b5589763caa570c4cf19fd219648c8e908eef09043ab93590e2f4c3c357464180ae1db21b4c63d0f4615a4413811b0cde19b411a81af0c820ba417384fb09a6058c43288690fe620243dc94c306d250420a5c0d90302508206cd2c71df203642e0814b1e7a1ddc78884c708de213c38b8f530c761174006800507ea294693692c48e2f1ddc788814b1e7a4b1c77c84c708de036442792af1d561c5c17d8e0c909f17044278851107220841fa800325891c5e0a58f3d0eee3c4423780d9007e047438b477782963cf406c851f0a3a0e349558eab2b66383401f847d02361c5e6fe92c48297105c6e495bf01b1051e3bb882081b303646e484191e9903667a692c71df20364115851f0e8614742908147082a3cf401d95bb1e22131c0a5846f1c1a3cac0cc8ec31afa1c5c1e48edf078639c419082fb18660c0c7554717ab763c441c9881b109a0bec9578eaa829702cc10e82250a3a04f40e981fd098e11cc5d741479e9a3d4c5288f3d028e56cc788863b01b2147401d856908ea0e6441088910cde1bb457041479ea6383401b814b1e22574c08e8481006e14740a381cd0e2e14420a5c4810a3e147423381172ba6052a528c03b1ea657445aa8f5308f615a41cc881b109a49049638ef9012e18ec2638d9707e211742e38125258e3be42638f5308f6294469f87350a3e1d0c94b8f2b0d7e12e294bc51d1a06144c22184451a0a2adc3ad824501a2122494b55d19c1a11fc0e988ad24ba3aac41295d70f463c4408e81469bfb37f44124bb78a3a2edc68484f51a1d2b860ac85109233147429080af0bba101a244c489090e108c21092b08f7f006c06340d99e56147c25d87bf1df203641e88ede8f7f102457040d994a2036478895d11b92147c79584bb078a2b843df84151e991efe04b803b0aca17041ca881b1046490475e83f50742113422989190f7d036606c95d11b91036628e92f10a3e119cad98e0d0c923d4c08b8ae101b21bb428881cd006e0514ae9c79f10424972ae8c41715c12d56ad98f1081b32b8406c850f16aa3834aed8f4d09de148420484171df237242e08037012e15943c58399168a2b7c59b8825103e1e3444a85e7270a17dcae840d996aa38343c58b4a81ab035406c876c96ab294428e95b31e22574c5aa844d1695574eae9867b28431cd428f87430d7e5082aedc41515c15026a0486f4abb31474aec55d78a3e1474adb4ae18e6a1d0c57086bf2ba5575613c855695c33cf428e95d52bae2b84aed8b510a022d52aedc4f509f62d6aaebc51f2bad57665a18b4509ea2b7aaead5d51e79575e33d9420abab14741b295d516a22d5427e8b42abab57545ad84f71689575627984f11695574e28f9421897a3caa647c0db28412ce62f5844894a3323c5288f3d167256cc2378f10967311f47064a518a3e13bc79595d30976110c28f8b4d0a422ce45a785f7088a570c52855d3991e1e2c70695b31e2211d47a9851d02b2572e38a8510ab9319ec2884d1987b256ba647cc8f0a3a147c67d8cfd0e7a1cd410e82251e7a572427a8d19175a4b1c77c84c71e224bc4ad9864903fa106438c52c7881a102cae58dc8991f323c67fc4091df1323e277851d0a3e33ec67e852119ba0fac6478cff0bee105420b8f4d1b924b1c01d88250f1a570cae8c75b017a573e11d95cdab824d62647c51f09de33f498e82d9191d572eadf8f4cab93147c28e84f309fa33ea68cc51f0a3a34042788d18ab8f0104726549b81b617fca4d478b890211dc7a995bb1e211e0e3c58782ab8b4dfc1bf55c38eb614a4ae0d3690c3d56fe1538e4ca6ff4dfc40955bd8a3e147431c863b1b6e04bc23655b38a3e1474adc55b1ab6656c46e455bb8c924bc2adcc12f08cd56de1c692aaab6b07e428855b1ab62157c1ca88250f9a4a046ca4dab9b560f0c6cc55b380823652ad8c51f0a420f141e683c71a8a36acad7c063077956b63a886fcab572edcad4c4f3175d502e3a986cf2815190632086d105d14eae03693aa95d3145427e86630a4e4c3c3564ae195c22ba457155a78ece1b12ad2c55f0892184c1c895a3a8aa1682acdd4b525c9557602d826caa830a847d155318b0a0efa429c33f25b11fbe42987eeaa53116c00583aaaa4f0cfc14e551f8dba1392a5ec5d306b60a7291bc1bf09d93cfe261868f09753af604b8ebc9e7315e41e5805307513af62e083f29d4b15eca464e098af20f2c2d14e03830212ea6fec7a3029537de34d94bc9be34d741cc4deba46e1f126f3c56d1e35362e1ba83732a6135a62b5863d25020b9c6a3c1a50f851f466a387c3250214bc29682e70fa209aa6a3d235034a35a2146c11f0bc6357c020856d1a8e)))) (q (q (ReplayFast.packedGroup 6 0xe8cad9803b08aa015c2af8e532a96048222ac1f90a3a572a1f5c3cd2ae50e8e15380570ab6003c07a803b07450ea65da80b915790e8ead980570a3a38ec0fc85110dda1c5472c8121074611d431d94aa87471a9c71441d1882a003a0e7c5d30539048639a87430d7e04820dac57b0af2052e70e83c31c5d04861ca8121078a4c5a092c2470ebe0dfc939935682433cdca978f0481eb003c20a81b480b3147c29083c5079a0ef40318d4a801f02cc02b851f043a089428985210296003c7038df51a6207f470b80970aba00ec23d83991036209440e923524821e243c687731c0203cc02c83f50a6e17142e381211bde0f0c68c8ddd1a9601441e680f50eda4b5c03c826f02ce1a8435386a51b92062a090ce171c0e02cc10e822503fa016470b8e0708f60f1c059821d044a07f428e8baf197e111405c8ab680b303cc23d855d00760e644108891103648fc698851f0a26147426384cb1bf60e349558de504b618f4a7a86a10d4a22042e283e9110e217c090848b091e0f1c02c83a88243147c2908ce909ea2e9a079c51f0a4215ec2bc8ddd078637ba04cc0991a0d035667f80999a1a13d45da404d8e6a1d0c3d2400f8f16052c02b8a072b66157c01d800f009a3bbc77f846f0c760e6440d80991102095471a40998a3e14842bd85791cc60f0c766404d8076015c2af95b30a3e144c290809701e634ec78f80d508f60f3445e804d1036209440e923f246a49043c4878d0ee60fd41f980f50996026476883c31cca15ec0288ea504da537c2d185a10d0e17e40b186a519f502662bc805308420262079c03b08de365c936839881ab015c2af95b30a3e3c7c6b6847b033234641cc8ed1103a1dcc1ef84c1009f1a7ca84400f8f16052c503803b00ae157cad98531001e3bbc78f80970b8217142e3847b1e2e0e644108891009e35b4ad98f1f0a6a1222027c03b0abe11ec1cc881d0ee620943c4881b247e56cc69d85130a420f3402780f10c6211241e88ed100a602661d585a300f21a8435295472995013e23d804d0076157c1cc88250f1a03d41e6881d0ee634ec28980bd039e55bcabb86a10d4a013c958404d879a157c02680f2801f14d43c5814b140e00ec02b855f0a2611bc1cc881b104a48fc426878d013234e477f8d3f1ace0f34007845d001a002c090812501aa17ec07a81d101e703ccabb41d1a8d6109a07ac03b03a203d405e40d58a3a148479c83a3196d003e1e68d390076157c2378399103a1dcc40d9235247e14c428f85130a421b54264800f1e723b341e18e6300a23a9413694df0b4655dc2d086870bf2058c35280f301ea4ac2007c6d5079a34e401d855f08de0e6440d884d247e209429b85131c1a332422a800f01aa02541f54cc98a3e35f466483a387a23b32007c51f0a4211541d1800f1d9a01441e18e6287d702cc1f54e0d8bf61b5401d855f08de0e6441088910a6a13cc33386a10d4a220c44388731c1a080c2954d3f8296026477f878b140e015c29a8d3e87d717ec20e85e107d5383642484269b931eac3964d7d8a6a14c4a9443a388aa0e8c3b64d198a3e148468c4d3f8076157c23783991042224424440998f16052c01d80570abe11bc1cc80991cb234ce41287cd0076098a04cc78b08de00ec02b80990abe5662680c0d127d5026629a878b140e11bc01d80570abe0e6441088910132122633681990a3e1a7c1ef84c081331e2c2378057098e147404c8d51079a32fa04cc78b08de00ec02b855f0732206c426881d0ee614c41e285a300ae1a9435085351a6635442e285130b8e221c42f887b078a131c04b851d0a42115c22e800b02d2049424880990a561224675409983a203d404c80bc99ff14746834cfb899a132c9584a0782961e2c02b855f0076281c1cc88250f9a098c7204cdd9ae22d560298579078e157c29095a501e255da570c51f0a4239a41e18ed4940f11ec79b4a018a3e148473e83c31dd51e2e0a5878a93d3044c224478b8f1600e4723478b9e8e1e2c02b47a58d7e4c5a3c5c78b2b663c2c31d89e90aba3bd404b84750732206c42688810f4a4abc17b8ea68f4b56cc785851f0a421e941f48cdc93d3147c290857b0af239b41e18eda90cb1c4c2f7414b85fa052a3d2c4550eda1e9476d80531e4a1e0c6bb47a58096147c29083c3077a39b41ea80511aed1e2e12a8e468f07147c0cc83df097518fe2e985ee8b971d6c9b84453a6d218721f5c4271092172a0a5d5bb01660874112851d1c0e37d40fe8dfb098e052c2378bae829737d470395bb1bf6131c28e814b1a0614046848713036b384c1538dd8829756ec2378dfa81b3131c957409d8d5622d444240998f0601da02bc14b2b763c4428e80570f1611bc7068f3d0e2a56d202bc0992b8e015a04cc56d1c99015e0a595bb1e22015c08e81271c1a0bec75540579e5633fc5aa83971036281c6e48edf0a3e1474290805719be280467d80d507461db404c809d013e219204cc51d0a3e33ec06c82411a7e4b043ad84431a09015e7958cff072e206c6e48edf029656ec7888057036a03645aa8a070482052c28f8181097a3b0cadd8f111a7e144c04c84c7084614941ef88731afa06143bd409981b20904426923f029656ec7888d3f0a263be448c8e9104b2035404c845b0a660eac1f5863f00b2494a1f5c14b0a3e13cc33d8d008133114c1f540579e56) (q (ReplayFast.packedGroup 6 0xc9c1928b5891a308e405c80d1277a4df2454c757296d1e2e31e82e68f071d5c120943d29950fb61e3934a836b0474454404f81e60e6c2ca81b507da003c02c95b3009e1e0c13f83e48f0736f478283c7009a148420b8f2508de2d54ad2810b1ae1170e08e811b1d3d0fb61f6827f009d0fb60da80f3073616541f283ed036a337407945a1823a542a20dc1f525f9104ead58bb0836b16840da85950f16106c3c18413036a03cc1e3855f07da00fc08e8397104a1e8c3e692810b8605323c1c78300b11e2e079855f0b2a00d43c5800f2aae36523c5c03501e60f1c2af83ed2af2555220dc0f3078e157c2ca8d451aa2003c01b841a8b8714740e695cb1b2a074c72345a1836a03cc1e3855f009a165471480411b4a003c1f68397103a1dcc15382a10b423b1c7408613091315cc227c5d310c9106e1f693f0882706d4add8db70b2a003c01b80f3078e157c1f68397104a1f3401b841a836b03cc1e3855f2b7606d420983ed007e0e5c41287cd08374a0471d44138abe147c2ca80592b6638ec02092812ab2554434f8d6d033212f20dac1b501e60f1c2af848907da00fc1cb881b104a21343e692811ca6104c20d844e89130f1c2af851f0b2a01642448e5300824a04aac87cb0d3e1e1c25e81810332557c6c1444f9c6a391c06c82f91c4906d607983c70abe01342908595036a113c02c803f072e20943c487cd250238a408795a507be55546a8444f878e157c67f844f006a1e0c6a8444f878e157c0268397104a20743c487730b461a7c97987830302557c6a841b581e616541f6846f00b206d428e80350082354472385c303ee57220dac3c70abe01340da878b247e113c440825504b60bec712444f878e157c026844f0c860eac02982fb1ab23894ab085c28f17206c1ca41b58abe16fc2e0878b1c6a5564940869f2aa2170c6b3404f809a1654027800f00b2366470e95b304aa15847328d071a6e0bec72e864311a212249408e770f8606d44404d3788ea39f2683ce1d0ac203cc1e388d127e1013e1f680f3078e23442af8397103a1dcc6838e69260a060402792f29a0f147c28e811d02363994adb8e5c91a3010470e43ed87da341c0798d372b7600f42b0847711a23c1269bc3ed2b76341c2b080f30a3e11dc78295590d3e12f4698c08f09710fb6683803d0ac204f4079804d0a3e1474290848126023cdc23392f1022e008431c854d080e3bfcaac869f097a12e41f6808f1b110fb62b0825500a64a043e1923f0eda22041f68f389a0f341c2408e589a0f11dcadd8e3a91a33ad409e8d6d25f24bcc0c3869f11a128062398f0482971cd428f874325f234ea079c0f30a3e14840a541b58b7e17043c58e6281e703cc0da8d371ac611b6019959c836b16540078d0700b2147c29095b3036a11b41e1846f082e3b6a236c59500b256cc0da800f1a0e11bc20b8e6c81e703cc2368477036911b6add8481140103ce698811d023611b40da865501e534c669b8d631cb634c269bcd371b91352eaa1928088db147c28e8117023a11b40da4d3f83ea517a69bc3d51991346601e928095c311e433640f38a3e1484079479d8a5a4fc429685330b3253e207ac6c70f3901362bc857b009a2b82079ce9d07863972026c57b0af234c429680f52bae03cc6b1804d036a047423b8f00836b147c2908e6507863b42026c04d01ea165417d8058809b15ec2bc80f31ac616540da80331a7e01323f4c51f027a4be425e40f39a9603d4aeb85791a323b443f480f308ee34dc296851f1b561f2c4118397078a12ea6d5cd370a5a4a040da4d558a3e12ea6a5c0f52bae15e468c8ed10fd203cc23b8d37023a14b40c08f4e8fd306646a540f581ea03cc3f48d37807a06d23f4c1b501ea03cc2bd85791a6214b42bb851f0a424a043e587871a6e0f0c68c8d55030e1fa269bc57b0af234c429692810f8a1dcc3e487fd0f961e1c3d087c3034a03d46d580f30a66147c2898d371d3a046c17482e7060a37946b18187028a4bcc25d81ad0d3e0f142d3833300fa556c3ae8239019a36b49104de58af615e46e4c27f1cc136ae07987430af21cd42ca818125f2346474e808f036a543c98b86bf2b7611dc76840f584561d0c18f857b0af214b42bb81b51a9606040cc8d6300664a043e587870fd2398407a83cd0a4201e403e804b01e209f46bec2cf089103d62bd85790aee165409e81b5030206646b180330fd239840078d07078a01e4025827d05763a14151841901e91fa628f852107761fa41e2804b00f1358e28f85211ac60f0c6aa4d4b836a147c25d80411a7f0f1429692810f96208c29683949a771afc25e4d318a3e148475983c31cbd341e28f85211b5533fe02093f0836b147c29081b499f7029c14d4cc98a3e1484ad74cb787860a1a5d3c03300a2538a503c041072901666ec805700b224662b0804124ee098a3d2c0412b0d1e2e28e85210152101a352cdfb2b6e3792350c4c9072117ee122922e8b870664979453584b2156c2e14489801e1064ad84455824e190c3e0400f801e102c24484550a6a003a2e2c4fb0a6f1404681453592320a9471044c9a8aa4b5a244c4551ca503d628f85210af615e407a405980b20f1c6f74455801e246422a82a705423a5222ac40b001d0e8e04981cf012e025474341d1879a4a9a090c1cd0a2103d677283c31ced003e0e8800f01ea) (ReplayFast.packedGroup 6 0xc9c5924c499892546ab25c0692c9559d60298051226559ce123823b04822b6ab38c4f509fe32fab37c4f9194159b62c483baacbb14ecb2e566b82823252b34c06d1c99599e597832b19a532ee1958cbaabff5824aff56658af644cab31cb23046a2e3ab30c55f25e1586e2b7961aacbf1d2439d87470e6639a4b0d965d8a7a1842b2dc56525e1589e2a49626acb30f74b0d564b8e921cec3a387332c9547561e491d4acaf02940518230a25f1d243a396392be244bab2ac011002603bab29c067077d4b46342839d25a21242b28c5d70535593e0568230ac9b12cca3c564ba5de09f2b24c477117958be913962f0055591e0b5963aac8b0f347b456438042057ab20c6a7240958fe12f8261138252fc4c954ef8282140c3a894ee9dbf1b4476f563d80360efa9d2c515274a3832b1dc4f5035e48729bcc50126f23b92b1cc5d7053158de02f817eac6b580c103963382824c82a3dc58928f558c61ce852b28fe4f8ab17c153033958b62308656ac57151c2a68610a4df49bca655625ac4a0c8ab14c3d1095d589e2a78610ac4b087c1a856238b9a17bab10c25d04c20c72a77c23526b221dc43a87a70f5e53bc0c5561fa9da1b44b0ec8bf0ded586e2c085bca6eb036c9ba4dc98c163722b0cc74d0cc61ab29a7c4ff028214949a78188ac2f1d243a387cf02bd58560e48366ac2709cc037560d84e2583297fc59d25fd5846023815eac1f05cc04584b525b95836177831cac171ccc3a086750d7d58261c68389094d581e177831ea5ff0c9c97f560585de4f52b01c24102824d4498656018dae06dc26951038792440a422c0d1108957fe91584acabfb06fc0fe55fb8da257e633186f6abef03bc11855f58476297aaf9c50909d5337666e8524a63f08ec27f931eabe302ac14d55efa5ca13b2af6c4ed2bd7087c25755e9835a1ebc69b55e781b621160b58844a7874f0c0ec47bb90061eeaa28d45129cd4fc619593f0908b0e743448844abcb05040ee55e3837e142c275450d8a1a4ebaaf0c33f0531577e3ab852aa63f4c7c29255dd8042007407755db85d649c2ae8c17d064556b6a2895aca53b05ac24752578282495a66ed29d19b9572e1a982f505fd4ac62ce92b0ab931ccc3a086be8f031e04a9e55c78ea213f49ac4845908a10a2624c32b064a3122adfd095078e42aaad8c163061d01de03b87718d8e1dc29bec23b26f956ae27584e503864b92ad2c6850921568e3ad852aab3b1d6c29152d1841a10a23fac7f529853f369688fcca9c3538403a559b8af25072accc04107310bc617f82f106cd562e3e7817eaaf31674604557799f645c2ab9c68706521abaab7c59d17d555863ad92ab0a55557609a8230aab315fc1d655578392070423547a9831a1ea43564deb9bd64a02aaac17d0641554600e8090aa8f0f248ad51db9fb20f248ed5543a45a03e2a9ec57f2ab954be11c88b2aa53218c407550fa96a11aaa32c1af28ca521aa7ccfcf07924742a7ac3c92269499e213926707e9077e19f82fe83bb07740ff81dea9df081c0ec54e389da1442a6fc33f06cd309e63d8c27064a2cc261bcd11192a0c9c61b482d814a20b2a66c05f095d1c5e3ab8716a98f142438c54bf83920d42a5dd2a900f922e634388b91d99486602892f0987f05940b18c3e9f9b48647e654b780d6126c1e054af9c3a42e2a55c75728fb090429547bf80221efaa1bd4371f0120b60f380c68f031f544168780a8f710c403683bea4ef004c93b546b9f1e0f2488354559f0e0f2487f544587924bc2a1ec2f724e150de1e490eea8431ccc3a0867d0b621afa419c8330a554ac63aa92b0a7fb0d1414e53f1847e4f4a9f7c39d09214fae12393d38ebe4f469c69214a77b1a9c90553a58dae4b2a9b6c021018d1c5e38b852aa60309c49dd52ff8d0e1aba978c03525e10f6e1ed80632a614bc603b92c7a5524a9a960d30f0a554ac634386170d5e4abe45a889ea55721e44508616a52f0b1c308527780360242929c063077d48be31e811b05d13d4ead183949e9f3ac41ca4f4d82361e2a7a3c01d05e93cf60dc813a9e03157c7804f2bab76566a792c24125813c5e11e93ee9a7713c469d479d80821e72788c03f2b152ba63a68ae89e1713cca5d4ef98bf253ba77ac55f2ab13bbe3a794be9dcb08eca664edf8ea251f2766c23d286d3b1e12193d09cb7160472d4e0d847638326dbc2451b6d356627a8d589d870424a4748658ae621920dac47303690fb62af83ec9d5700ec1cc4ea786e254f2752c4f5298d3a7e12194149d3b091497f4e9589f24db2293c5150a4d281e2b68a069c4305e47104e918a1652ba743c23927613a1628493a49d03142c9fe41bd837a0d420e8c55f03a139de2af8f1a9cdb1a6ca3d4e698b02160c3a5430f8d0e0c3a732d35928fe10a2731d1cd238a131c8e14e5d8dc23972730c06b0779397e10f821703f939760df84610a1613a272dc5cd0ade155a729c50b08d539362c483be9c6b019c1184e2184ee0c8270ec47b090242c2709c23f0315383627a93589c0f08e4121823f148937962fb80d1102a204c3cb884911424f4c07f4dc98c0e155a6dbc0cf292214a26d5c23b0ebe51126d2c5e50e9e18726ccc0d10bee10a26c1c0a70539359e399873b0e31358e2fb95c29ab306bc66e4d3b9182511c2924d3784760762683c24529a5337611d81da96ab))) (q (ReplayFast.packedGroup 6 0x4ecc080570781a253aab82c6d129415c0e29d85450bdd4abe957861eae0317dc4225465846e02e4a3256ff8b9e17bab5bc7552d6d5bf613f819ca7a3091c9e854a185161d742fc96fd056a080c10494a0adfb1f849508803101a0cf40ff9398a797323ca1288490fc916860278056829f1d749e5837c829315b423b85a0800b053c0028148ab9f1d6cae756fb8b0255fab7cc75b0ea232c25c6c4ff09e22e32957d2af0d5554de018953691a713c446952978bae4a5ab6ec56d2db959f63ab967c94bf08f452f551b8eaa546ab0dc6232c35581e34a9606ac1b1a54b0655b1865256c29f1c5ff27c5581634a96048a1b1b7428655558d365552748c6e51d211f0612d87c0a86b0de4a1a52d3ad2a4b4aa66c06329995b36b6695a29c9b10c472656f78e260bfab7ac2a721995bce50e8a27089a283aaa0d1212a824172b78c0631c995bbe2c08610addb324c5c584f519215bae27a8c76adaf0e64436c505103f21b440f47a58ada1e92834d0692dae41ca834c475090241a28b4c569007e12049a18670a03340648b444538eb6114cace4c3d82c6059461e536b8eb64dac30e52978b164a5ab13d0f905464552b0bd6a507ba585a8abd0fb20720a848ab4f7dac4e0a941538f7cadd316242188610a6e74dcc9cc56e788f60e627b3cf67078e3db2b72c5cb18f14dce9b99698a71702849c54fc988f611bc7e44f9f9f3e3e22b71c47b25193e7e7b582a11f3d5b862b49122a127424c23a9088a60b047423b9304adbf11d494656dd8aca157c89056d9806a4a328d6c48108ee46b27bad6d91eea11d47bd56d9890211dc7e456d788ee4442b50c63d0cdd5a1640d924107e959a631d866eacc308ec66e565f898612e40b984ae9e8f044c2228f46ac4f3d841518f5c96070c9c5815541854245c27b7cf6f2a823e32a3dc0510ef145a68299117054245a27a3d65f0b160a0416d82cd021e589c7a380f12cd23f34a3d843f0c22175c80cd66105464062b34c43f2cd1597e16d82cd1e8e585c21f965f050d59867fc82a521a9583e028960e858f0b1cb2856178e661d04b50560f8ace1de2af6d06b030e43d23bcc0330ef24a02aaed227034552ee95380352975543e905847523e151ee8e892072cc23f3aa22c05300a24012860c05300a244d27d1c03f09024a327a3d6270dda03c439d87330e820b3416d947b0d3e19ecb5283650e320a0414285810b760d6c28496391e8e093cb0793bb021e10fcb1583bb08ca0414aae8fa32d0a5b7402096d69e8f160425d810f1e8e0bdcaf690c12a1e4bda860c7412aaa03c42578217044e585c01696dd1f473e8c15282a7219e3df41e490c09f475b647d1910f2192449487d8f8d21d611d41e4830318453e8e1508fa300a615b4a2256ddad0a1594b6e96d79eba5b5c86056dda9b61f2444882a3203e405cb6dc63b0cd15b5e1e48ff4ad0b3dbc82083c92dad57b621f8e4d2ca6004408a96169e8f1d04aaa82ff1e8e57b425796598caa5a12af6c217044e5574a87c43f2c553d1e3a09555087e58ac7a38e4ca8f751ec046808b098551ee16d82cd28f610fcb2e9658a9b7159c940547badb60b6c1669627021e0a1c222858b04ba5b740c8815b02a6093c3a084b928f612bc1c694db087e58ac947950f2bda1072b6ec24f088a5afab6dc44509855b668ae82a122095b5e8208fff20c2014c2b592f0adab00d4aa5d54b03a15b4e7cc82a31f0143062b28035254e596c412805300a21f3494090c0ada30c9c09256cf8cfe15d2b49c5d70c21598eb499662ad9b1d6cae056cb84765a02b64c801295157363ad95cca6ff1d749bf939aad8f0f7414356c5851621ccb61d2a1191d51fea3f9424ad8306b4aba55ed8e92222c26e95ecad7f067460cc1a102e612e2573c32918312b6656c8ae6ad7b20143f18c8eace708fc19596b2acc759ccb3156bba96a119a56cc32b15b15ae61458c8ead6f568c2ce95c0988b167430f4b5596aa31141958b06aa1f1d243a3950eacd711d4850531fa63e2c94b358b90ad6b06bc27a8d36a63f2e4464a8ca3195206bc98f566180a6598290cc56d24315ace3ae837ead6356749b4d3690c355abe621832516ad5ab614582b2ad570f2481f56a984ba0a1ab53c303066d589e16d82cd0b9a1d2439d87470e66044c21f962b2c4e59e43088e5b25de0a1ab52c7330e825a8e33d86bead4319ec360569f8eba1864b4ed37327315756b10817d2aaa581caea569b8542444ab4cc75d0c395a5e342848aad2b0e241f25693ace608fc11c8ae296fb1b440d68b7ca7871b3c0d784fb09a52df69e186f895cf2df41928ae6aabb557417a527da91249f4a084c4596aa3112625cb61064a312ab48c4ed18ed5a3e10f82270162489ab46c66309fa51dab45c05b04dd18862818620acfb1d64b3e4a5f847e08d452f5689848e14aab25c8990de54d1e3a487472c964d1c13e5543aa864d62b43c7b301f15a1609c846a9f730f247dc555982b24bb2543c05b2ab1295e02180909493295c524832b065229f252bcaa114ae0c945435683848a1c5aaf6c73b0e8257b2ac7c3c72b1d2b6656d832715b15a060d68cdcacff41ac01c8fe4acfb1d34656567ba3320f1c8d854518a025142aaec7490e8e04c4aae4833898604421e7c833079d59e62a585510c2159de097815eaa371d5c3ac8ca881bf037c0374b099612) (q (ReplayFast.packedGroup 6 0x173c3a554b982c60ca4a5c55f7acae57dac05c85b2b49602617c86c2afaf5f5c835580790824f8ac02c13924b1600e885847720d56006324846aafff1d0439986c48cf319cc33c8556affb44543539118a77b4ef490357d18ed25f429a1d0ad0902482a822d04508ea4152337d3430cdd5fee34784aaaff300fc1ca57f78ad2157c8df42e98c7a0ba2bfac55f0af63d4abf9d11905fa41aa58ecaf5163933fe2b68cfeafe305cc34784b5095520c641895a2abbf0914aef4619a56e186276dc63d1db54c0e9818004aba31a6cae844c9879a13240e857ef84a21f5abf6c59124e209f2bf5c01b002653eabf4c42b2ea95f9e05785dd05355f96ba8846aafc714f46ed57098a8e14fc2de559789b211aa958c4b72f753cce34893ba9e5b02e407e4f21848602e4b844e3d86524ac26c5cd8b1c7a3a2617e828c9c7b5f8c79695131d120a8471e4d8b9c7a3cccbf28d8a9b7311ec7554d8b9c7a01042b697e31e5a36e46c58f211bce11ecacb57e5afc63cb4a8982a11d115f8ebf18e892a2a5f946dc4267834a095c31e811b11021db4133878aafcb0a9c71e57e3854638f2a13c51f284d5f86a1182f486830d0417a57df88de5d92beecc4916b95d962b68eaa82030114bb240fb81f6080c08057338eaa204440988b511425ccc35757db86de058c3dc57d7a22611fc88c54a38ea606bc27d957496234e6c0d694a295eb5f5c16b8a4f06be2b7c1658af5168a4f745a593f706ae2c42becc5e528c9591e3ab9646a6d34da429457d785b22d1abeac2032742226ab27c2970156593abe9c67b0d855f4634886c4af9f17e4ae0c75b2b825ceaa15c75b28554fde11b93f6af9b136c23257cb88ee3f82849d1ad21254436b2c8df6a08f411c8b182a122195f2622694caa5bb049c96e57c78b5616c42ab558bab1608c2b64d6c910195f162b2855f0ad2484ab70c55f2dc15f0e8d2847721155f062a2853d0b795c9e12f9726af7f16dcad357bd8d220c7a176c2ed06355eee04781a0af7310ac1ed57b7a46a09a28f8d0ad08ee47c2bcac23f0486294aaf3c5ff2bcd59a633d97949db715ec18185a3111248d40d2826f00160b9a723c259012a1db2664ccc91c8d35de35d965e99931e941e296691aee332476d83c7050a015ab34c3c50a3e14841e683c900ae5e5c76d534188ea3aac9a096689dcf15ac7739668af6b029cbd9c1f52f63043ca2f57af8ade18b42f755ad8ea256b28e9d1d308ea4712bd6c11d08f218ec22e5083af5a421423a9082af5b120423b9184af57140411d9476a4e75cec93996b2af5313dc460545b89f2516abd3c0cf2865218e34784a690b3218c42c57a586f218343a557a385fa067a9bdc23b26f55e8617c9270af2f16141dd41c7838e5e5abbac0432ee95e7e46586f488075e3c2ab840309d55e762ce86aa9197232cbcdc81724415abe23b8f14a8c35abc65446218a06518431057998ae21a02bcbc1c300555e563b086c091730ca445c5793808a59da9ecc1c927b15e4628b85151a055e3e37086e50aad4d762b4935c802f005c013815eac87004cb21578d8b061a4c2ab578b8a36145467040038a36145c0015789aa0a151ca99578788f63c8a41dc83b2f0b21bc28357838b9e1744272578180765dac9368394aa670f64a9943f78a36145c05085c907ed224e2e0976d1126179abbfc01d02bd5df628b85150a16332abbdc3d92ef301140cc8090800720ac91f883910360fc40018394aed7146c28b976a83ef07dca2f577788f65dc628b85152ee14d7623a839726ba115e28b85190c76115abbac0a90055041e052965724be041c52b5773803a4b92bb7c5170a3211d431d976f25895dc63788504aedf4d7422b576d8a36145c2e083ee874b146c28c83a4aed7025c1f85769a6ba5d9e28b8519023a1162bb2c12f00555d8e02983a6836306c43b652dd8c860b9a03fc07f25b95d862e083f487d715ec028881b07d648d4a4655cf8bee13fcae7575f896a01eabaec6730cf23722badc3770d221d2abacc5f926fd5d560369754aeaf1a3c35f5217a42e09f2aa3c3cd2a8d440e81e83c720a13e0e7c183cd22055d562c883be9f073e2c1e38f82aea71a5c256548b868e522aba8c6510c9a1d2aba7c47522195d3623d848120d9488e911833cae97488c37b57498c8e19143a55747846e02e40ed57458d9e13dc3795743846e500a9b1c15502ba4cd298dd31b0a453aee06d93629d6f3aec75b8230ae83205443d942cae7f15bc2de53d18eba4f42b9ec68d0d16155aa27c243064a513c76654d98486536407f55a582ca5692b9cc5a92e711d963b296a2ae771d6ca164405880a10e2b9cc5af25215cde3b08718ae6b1d54a16887710f222d445086ab2e671c9c30f407d894201ac1e0407b8d1e12b2000c07d000201eab98c3bb2cda5cbe2c6874aae5b036c3ef572b9cd216f27dccfb9233d47f6237847b23f95ca60ab815106f24cd411881bb280d5c9e12e82c8ae4b4b6416456138102584ab91c06707795c8672f819eae3f090c910571d8b3a4a12b8dc2430eba379491047df8bf218743ef82b6988b1d54622571985164f2ab8bc5ef08395c56a6c80fca55f16749575255807a4a0492a8144ae270a140ce54a784ba152c2a194a681ef090c9d980f6915f15cc45785eeae231d649e7570f8a8e16f2b86c5f726e55c2e2f294c8ae13) (ReplayFast.packedGroup 6 0xd40208f869d2b11d467f4cdd8aca4a9a4e9c5f90bee27ec4e7d1bb12e1272e9638078936f1ce439786c0936726dc1c483e5004a153c14089b305360f144db87a5137d271e26394f6938715fcb4549bf87160e34885910922263e1c97a90d5098e00d41c980a10b925a124d9c3c507120e3415789b3137643fc8628f8725ea54f401a8eb1072526ee1e287a493670e248e69113136644f24dbc389078a00942a78417082a406414d82bb055e26dc8a091d11366445a4dbc3c507121e9487f90c51f0e15949538eb12a7926cea9e8eb1140d26561c6897da65a42bc23b91f292b705640d049178486245c07f80c93079245e4338916926726446fb8a20922f4a1c4af48efa63a2366277850109e661923c0c3c506121124228c2d901f10c2616b80f98612274c07c86f3138503e6017895b11de26dc06d85ff138e2364499823b0f02145407c837107120e340d784f50a4a21cc42093e30ef60e740b089bf088e12bc4e5868f08a123be21f80f891b303e49a7830913a623641ae899491b300bc4ad80db0bfe0c244e989c701f2111cc3e89cb0bc21d6c145943b05691e0607c844513651bce284985a81f300bc16e802f12b623bc067830913a6511c379850f1266271c11b843d088626dc4d9878110e621e44208795085202e41e480f88de726ec18489d30bd623bcc2d9833138602cc4e3843d048a13c44db86f3126606bc66e46f3816623bc18489d3005e256c1ae983105162652213c24501f90c263799717088e236421389c70ea20c2246cc6f311b2109e4e38e95126613bc2799846861323bc122935910ee1e9c43f887330f221044e388ef048a00bc4ad80cf0ea2145474a893327ae0dc400f854900320e241c694470a16220c4e1843d088661344db89b3139e109cb1889bf1bee5fc413e897d122e024476697db00e60c242678f92b0f31bccb8bc5e5139523662f089c70ea200bc4ad983301662364b8b88ee91b33a5406189328de7271c74a893311b251d44e184f3288e1d4428a93d7005e256c1b886f328ef617444346f3938e3a5449988d928ea270c279947713961d449eb984d139e148c43a88990de61964c4148d9a88e51dc4e589c70ea2145474a893327ae00bc4ad837109de61e446c86f3139e1964c4088731106620e341983ab10313bc4e3875128ee272c9ac8245088e23bac3cc4ef138e1d44464985d90f6148ab8bc0cf29230914a489358a8ef271ca3b84ef005e256cb04c5f908a551de30989c71d2a24cca3a89c309e651dc3768e95126615042a7838b01865c5aa3bc02f12b617e4c3c88ee9d2b3a544e346f989de1be29ebc38b071a1b449eb4e95a88e3a544e7874d309a00bc4ad837107160e3428a823b0a024d64439887b110e53b49eb5447805e256c2fc85ff139610f44db534f887e26da74ac9c70a0208ec3a8838b071a26ec74a93d9132a06b4368935928ee21d43d784811a6d3a564dd89c70a0208ec0e686ed005200641c4838d1386144474a89bf1bee1a3cbf8897d2c12245c0af81630962050484b89b307924d3a74ac50104761d4474a944726b16156c2a985d12a161fe25d8f3f095d00be166802eb0fb0e2c061987b8a1e1072c3cc24526d55a562dd9694b0ef145428d89f493b30e2c1c6899727b22762becca33147228943a797d88f671ecc6ac587587120e340b1816530e726246fb8a1ab0e31a0c441586f8bc21872c36c5e529cd61ae4738df711f561a63ab8522b0cf23e427f84f130cb2384a3a88feb0c7618c51a875b1475618e3aa87571465618612285ca805f0b2c017585db0ba28e2c2fc92b1bee24fac2ec4f51459616e1c5838d2a3d61663689816b0af17dc2e55855b0aa13ec2808a24b0ab251c2798942b0a7614c28185011415614e49e84fd128d6146258984f8d1e5822c26c389071a1a1c342897d1bee26fac25c2450a4a612643c87952881611ea3a89c291b3142c4e189bb0cc65d123c0c4ef0a4900be167802e88a35adc4e7402f939646ec4db88ef055e611c22489c70eb6091403885f7005e1a7c2dd9695096214ac4df887310f221044508d990c3e0e84264402f878a271c3ad82450bee23644e7878103021fd44df86850a56217443b887310f2216c42087951b3251040298097005e01e43bf89bb0eda05a4228848e8feb0e241c68173096612a23c0c9cf078a271c3ad82450bee03441c4838d122e52ac439887910821e544508d990c3e519c25e84851bee1e043fa897cb08f23bc4e591bb136e03444e38245308b03fc3ca88792e75610e2859474a377183c8dd53d7932a1b3c9ec89c2908f0e7442393d6a3770e241c580ed0871469e1c691a708ea46eac20c38d23d960fe8fa8477216160f61c4838b0c0a10e2c1dc7670b6e1afa8f6d1ed08ea4812c1cc28b306160de3af9740a8eb06fca3a583587120e2c2f885f7087227b2c19c38b083960c6a2093e7191d60be1af89bab05b0e241c6816302ca60a2924c0ed249160ae17597bca68315a49a05741ae825c7ac14c9831bee27fac13c2cf053552c612494b0abfb0924afe58258d721daac11c173096a067ac10c015002607a40e5581f8e961384bf2581d8482091c592581b8cfa1b0ab2ac4332ca960662c6869b2a590f3e3ad859d079d605e280823b264560563b084bb0d89604e2c6868f2a59604620f83f2b01f1814b78580d8b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x27bc8dd89648d475cec439824513a6220cae186a324e650ac01798488f735cec43f8873048a0e241c689ab13a6220c34184af02c21ee406780d1139d274e2fb85f9139f617c8dd984893575cec43982450d0e220c2fb85f9135600bc193927293575cec43b88b527ae4bfc683498da65603e24b8c5f70bfe25ba4a6c389071a1a14343983c9213597c089845c891b28d42468a3b135625c44a6942b121125364d58971139e21e4450887325422634514848d1476274cc318a35087e27ec30e8c8f0bc217941528a43298a61f44a649ab939e1234c318a3b13a621e4450861d091a28ec4e7887f102e00bc2f28a431422143c4d54a11a73625324e7ca351422263451484f1091a618c29149ab946a28444c68a2909e21234c318523135621e445085e1091a28ec4e998630c3926ae51a8a11131a28a4278848d14760e2c20e80b3018656744848879048a1e5407e9441139d26364c698431299263651a86f314860e341c593d91356123451d986304761794a28448d946a28441c5838d091a4f6437989ab14861d444c6850b129a08ec98681ad10e651449bc8801054a50424c6ca35091a1bcc5218a1109fa154c2a08681071a0e2c1c484e5131a6102246c43d13f63f4c01789710bfe0dc45148a1f14861b3c51a8751091a284427885530a821a04c20851507120e3422185232cbe61c44394fd3943e290c51a938d088e242250fc48d146a284451484f1087a27ec1c585eb083a111c059984b12111236514848d143e341e1b080f8943f28d450889e589e24c724c6c7390886597a246ca35142228a4278843d13f6154c2a08681148614443678447121226346838a1f10ee21cc226885b10c2134c103848d073a110c4f2498d87120e346fb898d0d9e28d450884f11212341c43988611fa6134c0db835913553f4e51a8d0710e60dbc367875103f2284423b8a11132a10f44fd8a350a2a0e241c5838d1fa6110cb2f86831106108423a909c9fa70e2423a90989f7b3ef41e38fd292ff25fc03988e6ae23240ca1d971101f162464a5942b124d038e1c4838b01c5623e3ab8e0cb11b0db41b889568ef721cc470988d311e1dec06880cf127246ec493588f836e0d6c497588d86d60dc40178926b11725bc4c589f92bce2782c44c235047a2382c26c389071a1a14c26588785b228fc1bd802f12ea0b5c51c890f28570914a15588587160e3444194ed0d9e519abecc74108715d06c2a89032fb2251a9c6c7512e814ad61238751271a4ad2c41c38b071a220ca7686cf12ae4f644b354e78ea21794466892712ae1404a735285805e03e44ba82d9250a28fab18c5ff2c6162060d79094813b61ccb4594430b3a0272c3cc35f01f11ea651a9873123e61d41c4838d088e110c48189dd098208f40398df70f520ca44c4587387120e34342868730e5273e48489fb019e273ac35c5190a2e285ac32c32b2a5d50ee06880cf2875617e1c4838d130237dc4f7585b87120e34c35493387120e340b28163126522a63ab8389071a1ab4454984d8d0e24ca48dc8b322720cac48d584987120e344a98df712c9611e1c4838d0d0a1a1cc2f4fc188ba00947e0583d942e37dc4c257c3a63a03e2b25d64b10e95efe2db8286ae2f1d7c3a98a3881c7038c21c56958ea65362b45c36b06e200bc4b55687888a10fc4ee967b93ea54261ce93e2a8cf28949ec89a2a88f1d7430f54438bee17e4a1dc9f5237625aa9ebc95f087625729a7c38928ce187a99dc08f2d294bd62878946a58f46ec4b152a78cb21bda8f7d4432e3d47162fc89f8a3871a44360513da1fa4564150903aa2731b3c3a986f6a12b02e4aba4fc19d8640626a3c2250e950366020856d01b122266a38889071a43d48d291b50ada190c23a8e6b8cda22c46f8c7cd1bcd351e17e8889071a1174be1828521ea0e24b3d8cfe81b337c406c488988ba39ac444827f1a8d2226735845d07120a147e087c31112379c87f950922293f061c4838d246a06944e192dd238939ae22e830304fe3f04142913e9a8f0e3486291390ada4b746a38f1a8fe315a431e92dd0fe222c47354fc38d220c727e0c389218a3bd48994fbb805e258a7cac03726753ac6c24973a9cc7047492a464187120e348e983c723de11d4904409b8136190222fc5190a2e117a6f5c1dd046e5a1a4dfc69f1a6926ce3a8963a909f1d449bc445d87120e344d98fcd0502515422e884f1f7646648e29133006615b4181917725021f2c411839923a611dc17d9094909f1174180838913663f34140884f29f20f247d88f9506063e94014855305ea153c1ad97ae909f26cc1e4838913663f34a2a856708ba0954140838b071a3f0c7e08fb11f2a3ac42e083030afe3e94a6d87c30f962204411863b07323f4423b82fb1eed117622e89b307920e244d9845d1f9a51541408f951d6215b46f589c288bb0e244d98fcd28aa0a047dd91330ada26fc8e882a7207a105c1c4838b2386170401a838d238a4734731846f109e0e6440d9235248252341fa8533001a11724dfc38922660e348e2838b2386105420c91cd207a11bc755881b246a4904a4685311b2d26ce3d2838b221226cc89e92a7136600942a7838d2216444c4df84c7053a0cd44ec52a7804a153c1c48415082e43fc88b8ff92032014cb2d80b9053a0d6449a513d8f4a3e1a7c9c3eb03a13b3634897be9d63) (ReplayFast.packedGroup 6 0x2744cd93d9140a0fa427988db091a0e242fe842123b2198432d88812d6a206c92e411987120e346fb899102b228e44919869048224cc194935081c30e241c6899d1bee25e204ec09d01c2123408c8947127a198cc29874d0da20804b4686f703fe488a100c0e1091a04644a3893d040200bc1458926813b0464147947504ce282c51284f70139099e1479475023212343d48a0509e6099c4c196d130f11ea624681190e9a1b4433184fd26350a3e277848d02321d34368836d0a16099c3d484231416260c28a828e8f5313bc285848d0232027433184ef0e9a1b4498d44d592e247144af42018da2091cb46409d8232123433187b704ce1d3436885530a820804340836d07120e34c398a251312145c0db88d109a6135404e8a33087a27d4442842123a61ea423b8159213122163a686d106da220c45f95fa813b61cc331874d2886027444289dd116a1fd4b0c8329123d2346331874d0da22184b0e47b784ce046424687b711a2286cc398a251312234e4d588592f51234608c848d04ce1edc368968d048e61e23dbd86b091a04643a686d106da108c5058983051f0b544f6985d102a221c2ff828f12c5099e24681190e9a1b441b68389071a37dcc3582670846282c16a89ed30ba221c2ff8963263a00ba16ad1bb087e10f44b188f9141e5cec2fc92ca84cf0e241c68df730d6123408c874d0da2154c2a082010d020db41c5866304ce286cc398a252f52113440591e32396221c210944313ea10f45194267823212343318389071a37dc180874d0da2099c50b81b72d1a1bdc12388bf005e2004a02984884cf61ac08c848d11a61a14331874d0da25a3437b8245048e22fc47f802f29da10fc4b385ff13e104660708201091a0e241c68a1512a204646fb8a211472234cc218a2c8233046410080e13086254208cc2011472080451681b7132203844a88119091a2854278986910e621fc400833d04ce205c147c02f064e4852133c28b12e904661c5838d0d921b5c91b8a2c81c3154c2a082010d020cd42468029035a038450a811914721d5c11d935910ea1ebc13382f503b204f417f426784ce03e40708201091a285408c8a3904761d5c9ac88750f5e0e241c68df7035a154c2a0868103b258cc09e8923132a34c4bf74267891a08040708a3904761d5c50a811926b221cc43f881704ce1b241c5838d0dae28b4276821f042a21d43d78389265e48549948327124604f44c8819f25f637dc698426784761d5c28a984d06da220c1338975244200ba133c5ff0bf227f421e8a3e823313fc51c40e1839a614c46880e10476282a070c0e130ee23444f68423091a1d3408c8963005e099c2fb88d1141e00bc246874d035a0b5484a88f884cf1d3436881ad06da1cb4b0f87b7102e202433081db264e54bc7ca94d682331b441b685ff0e5a2024a6740e181c22344211848d0e9a1b440d6836d237610fc21e896311f2283c11b80cf0bf22424107872d2c3e1edc3f388090cc2076c99392b9056e535c04a803702320a3c13394e49213487450540e191a2108c246874d0da206b41b6890912c646ec01789ed30ca425428d880d11f2220c070983505aa283a484d82d046a06b4a6788070f6a3a9cba389ed087e23e2468c201091a198c3a686d10dee22fc40097ab039a0cd4468837b06cd234601794cf12d5217e150911e8ee31dc403c42018de60802351c23f2d65108e2468389071a273a100c48d0402108c5128757087a27c4351844711fd1a8ea16887310fe4a8440b971f005e5ae44b3442384020cd4014801f004a153c2f5843d088e110c211802f01f20a7c077837306be3f040e584b90986094444544238846111c481843d13ea17ac1c586a3083a13bc46892f48d47111c1bd848d01665c42211c43d08461a8c221893d09ea275c98e87808d4717acc3e88f906c660dc07c442386ca108a30bd16522260a8c901442389e212344698757087a1b5c28b836d07120e342119847127224fc6fb892b2da200bc49385ff28ed108e1b0898c840312341c4838d0402283c5198a2711a613c450e8df713165b446834201b0c608045028a25084627c48dd843f12ce50ac47f442388464a842fb861707035a2443f88170701185e017896701b64e52211c5f710e6226c986973b128623fcc37987c8403618c1b6848d07120e3428b86d7036e1a8cc398a0b2886220c443878f1136217c405896513ea24244c48df714361134a65969728b6135c247891f08460e744a381610402277430b8903269e0f7caac49098a2e618ca21848d30e6221c42f888311361cb450589ab1436510c4e984451211274e481844928761fd448f823d2fb5185ea21987d088a17844ee859d0c2d26ae226929c92cb510c21d8909988a2772351d863091a1a8c4b2843f121217dc2fc89ed12be234c278802f2da2617a484d863091a0e241c689091356273e3428687305126ae36b851706da220c9d28873127a5a24c174909b0c61a8c4b286d70a2e0db4278852310e6220c3418389071a111448449658dae145c1b6848d11f2234c278985b0d0e1ee4441887330d11ee62fb85f911ea46ec47246a3836e1b5c28b836d091a0914b9d88730d461a1469d87b88d475cec4398517091a0e241c686a313fe37dc4c186870f73220c2fb85f9258e27b2351d73b10e6145c27887b90d461a1c44185f70bf2)) (q (ReplayFast.packedGroup 6 0x22d4356932d098612f46fb892b02c611143bd409d81c2046404e8365125d038624684230eae05a408c809d05aa266c98686f310ee267c42d83e92c060ca4be480e087d305a404e816302ca038216ac38d07164f6424684230eae05a4103832b2c6a12340b4832b0846281427a8124840f04640ffc35701f105a60ff844502321bcc0ff83c5013a1234012854f07120e2c1c681690a1e108422a88d71346267c475891307d20a743ab84f1048a1fd48ef91c722c6149c4ce85c910ee21cc342885b10c2123c10384d30da60b542408159214111560b4835d0231108608c809d06ba266a0b4c1190de605a41d08a05127a13d450543a1874213c427f89428743251c27c8a2482d30464379848d02d20e842108423823202741ad89a288431d5c293930d048a23821d0c48d140a24f4c478a0a82d30e840b483e982321bcc0ff809d1336267c489844d0fea26721d0c8750f5e21cc430887710b6046437981ff078a027424681691336235c4d1892f133e244c3ab945b0fea1c8436986d5133a122c16a84812d690b5645a8855091a1aac24185790abe00fc96d42b9806a272a0ffc1ff057205a421f81190de6027424689a3125e267c4cb8999311e21dc439885b116a21043c082d505b6269a16ac09d134612343ab85f725fe4b4407042b983fe046404e848d0716143421f835d30fa111c4cd89a3133e265c4d389990bc2618c278959d0b3a17dc95541ff83fe0a3e1b2811883ff07fc08c8947013a24bc49e86f3128613c41ab97c284cf46ec224420186ae0b720ffc119040211248dd835b03fd080610081190de61144277848d0eb24c7448198811449080608c802500320e2c10085eb018e1072100c449237605a40ffc09d091a268c4cb89a711d60b544ab416986b6046608c8a39023207fc04e838b071a05a427b946682d307fc24686630e9a0464100851b013a0e2c1c689a32d1661cc9ec8a250d9e1bdc46288bf116a6214b0c85ff12d600bc193832b1312247c1758271262104660b48119005e4d340ff4119891a1d5c0ff816909fa61a443b88b50232154c2a0868110ea226413383a105721aac147832b06d621fc40b8873254221ec100809d07160e341f4826509a24f6417584230a360e241c5838d23b247e48f3918f0abe15e4210825b08aa171c44344d19d76255a1f4c48d0eae1aac2ca8247060202741f480e112ae244cb188997011e0a1a1f4c38b071a4f64175931112350e8614781ff02d213f4092428f891a07fc0b484fd30d221d444c8877116a04643ab828f05725862147c48d0eae04640b481ff09fa61a443a8899057203e416c828e85731c8437b428f87120e341338df7060212340ff816909fa61a443b88b502321d5c2a985410d021aac2ca828f065a060425e91190c821e92147c48d0eae07fc0b484fd30d221dc45a81190d56080420f84d504ce0c044398841254221ec28d85530a821a041c5838d0ff21fec91a9241051e4f641d09883110e036ca1293e30d9e53dc4e182b887430e341b88f1912ce1134c24428f813a123446b988d134e221c2cd85970d9a1b2c29c4267891a07fc0b484fd30d221e44508877116a027413389790d0e5864193802f01f2255c16c88cd134d099e24681ff02d213f4c348879114221dc45a887b0eae080428d838b071a4f64133836f0d0e5864193802f01f20a3c44386cf05b23694513428f85b225c2133c38d07164f6424681ff02d213f4c348875113204643ab8267130905a608c848d03fe0e341c5809d135e4f6451684f130d221dc45a88a910b661342a985410d020e240b489911bee28842fe844d23f247cc247851107be12f40b0955882d30c9cc4380f8823312340ff8663071a0e2c04e89af27b228b4278986910e6210443b885b10fe613432e86650eae080428d838902321114221890f147e09140688d990bee4eb41f4828f132237dc1758a21089a0e8424781690f824604211c3590a210a3e1b789ab1106288426887f52fb6248a08cc48d03fe198c1c6838b013a26bc9ec8a2d09e261a443c88a10aa615043408389051e111c48785fd1bee264421186a7234e424c8d681190a2117f64f3820103fe154c2a0868107120e3451084b9073a474a211d84d2d061d5c1939284851f279c24681ff071a0e2c04e89af27b228b4278986910f222841008a3f0bee3112100c1ff091a080433189fd084628e2100c09d091a0e2c1c68201051e268cb459873147210f421d93d90e9a28cc4ee8a252886167428b86cf24890a3e100828f084746ec2468975087e10f421d890f147e279c16ac59d2f9d0a3e2468757040246ec0ff809d07160e3427e986910ee21e445a88a1051e10f421d89d905aa4f644a6979d144d0b5604e848d134e5c744ab428f891a07fc27e986910ea22643ab82678d9e1bda100c1ff013a12341c5838d13fa26644fa874d27b2145427e986913e221dc439887510f61b3c42d88b510c22264ba2820130be1a14226848f040e4d6a100c74d06de1a1c35588872c321854193845113f107fe04e848d07160e34211899b142a4f643a68a050a2e1b3c10081ff13da0b5450541ff813a266c0ff8359127907fe1c6838b013a266c9ec8a050a2e123450a874d141613ccc3488730d9e108c100888310ea1ebc43085530a821a040e688a30a2207fa100c36b06e23eea0ffc38d0716) (q (ReplayFast.packedGroup 6 0x5c429c80e1004a00641c5827f05b60c24147863105f64bb4063841d09de04945058947120602e4be5453981f2134e12882f72df90fa69c88a32851f03841c4838d232e0f247d742678d1226aa070c1ff06d6038404e85410a9e0e341f49717051e17bc133853909a6247c51997f12886179450d8da50a32226c44e810f310a2264c1987210df114e629c81fe84cf099c147c2db07d207fc1478539a72228e2147c1ff051e23bc481428f813a0e3429c97f103fe0fa4b8b828f2e3e205443d884929a2286c21e89f5073a4f8c167896a8a730fa40ff80e1123e4ad449143e987d214e404e81ff051e03841c685c711ba241c48197f1087a091c3af88fb11ea58c416788e48b8f14e407085c705b624822e3c2db013a0e34bf8843f0a7207fc1478a3313f20b3450e82470ebe58c44b743e983fe090c29c83e9089b4e3c51943e983fe090c070809d0b6e0b3c1f4938f123d0fa6012854f053617ac21e86f303fe0274147838d2fe2171c48b83e9306e07fc121828f07120e34a1d8a1b141628944fa80fd089a0e7415291c88b8f07fc147878f0f2a210443c94d1143659ec4b54549943625ac4c495e713e914e62a485388b3710e42244597a3760b722a4c0f10c26099e0ff837b051e0f1413382dc8a7307fc14780e1013a0e34269891f1206510cbf88a1b059a25ac29c85e12d3210fc45289f510924dd229cc0e1123e0b344b5809d071a5fc450d81ff021e60ccb4392f51096205c9cd44d3a72207fe07c82d709a607fc481853906c2243a29cc7b911b2179422944d381f200bc16b8451120e283c247ca33048a25bc2418a3f2b8e21e43ca9415017212361af894a890709141ab835f134e624405c84ff2d0107fe22880f9005e0b5c0ff942b12c64e5c1b0897483ff03e4017838b071a123c9ec81ff06aa5d02147c28f088a0a3c22ac2d701f24e444ee428f851e23c44ee8309005e03e44ae82d928562782184c9dd306e23c2147c09d051e12dc99d428f81c2247c46e824508862484a158911271e00ba070c0e1051e0c2412082d7271e03e2147c483051e11740c08389071a1152184c0e113120c941844483888a0382147c11301c3120c142828f01c212342a9802905ea0f7c04e869f0712222487291871dea45da268d85101391236012854f053a09fc142809d040e3f0c10f82170456089c2468733286a0a7a246c09d0d220f7c362448389a20d84246848301f1134624684d101c2120c07c82d906be123c26989af12a225d451f93f7121d134ec4487510a5621cc43a88791002226445094e712de269ca67894a89a312340178483864a08fc241448d813a0a3c2dd83c503021a7c0148541004a153c00c83010d22123407c82d909a217bc1af832f02be031c3ff88232dba3d6c1ca44d1813a0a3c2dd86910eca03e2247c9a3120625ac51993f706be251a246c28f013a11742dd84b101c208fc24784d1091a134c4818947091606b40a097171472614c8f744d3847e4e3a268d38f1415123e9c789a285ab17e416a448d847e12349c78a1a891b08fc1b5809d07160e3428c8165271e240ca1d848b2e2e28e4368971f102a203c405821311325ea40d38a2509da51d439784ef254e1afa245c7612d45120e9c78988851f0a3c8dd8d7c88ab37dc25d44239efa3dba210c7fb0f890fa61c4954687030f348ad428f87120e341478df7003e00640c080910976117214fc7690ece0b72147c02501c2153c14f801f003206040488553005215241c482f504fa0a3c07c8381084223ac47888e505160fa42118303079244aa211c3890792452a210c0e1051e03e41c0801f0a9209f4014855305ea00640c08091004a108c4ae835f00e6249c06384208847038414780f90702007c2a4827d0052154c17a80250a9e0a7c00c81810122108c039899706be24d4063828b017240441819002884700942a7829f07d20d7c0128019018e0a2c497842181723d7c1818f6287d33e5c1818f908703007c012854f053e00640c0809112f225fc473895306be24ac063828b01723d82147c32512fe239c4a988670f2a21e4a68898881c30384192828f13120e341c593d9130a27944c1428f81c20a3c1ad838d07164f641c08a2506b2615498e4381813a0d6cc158161071a0e2c9ec83891bee61ac11f838114720d64163894687030d6cb8b8380874321fc40b949885ab099415b42c786d606bc6f1428f81c208fc192809d051e46ec16a80d1058e260216ac0e1064a08fc14782d5059a239a16ac0e1064a08fc147809d058f0bac1388fc2851f0a3c16a835b058d0b56064809d004a153c1c4838b019e03444af982b05d61082163c28f058e0a3c064809d004a153c1c4838b05aa0fa4472982b05d60e84210c21f08721cec9db43e9887e25ac1d0c75304120e341c593d901b627c4c2f89ed09ee11349ad979b10d10b1e04e802512ea243c06d982b05d627f410f82c71f850b5616a88ee858f038c39d82c706a10b56104838d07164f6416a8967309213cc9ab887310c24d6c226896285ab036c1c6838b27b210fc4f884f326390a3e4a980cf01b6239c21f8980840f1a441904169819e4f1cba341199dea41b2070c35301f102762468169013a0384195820681c30e341c5809d27b203840b48423048212343ab851503020464014801907120a3c0af893d308e250c1d0852710ee) (ReplayFast.packedGroup 6 0x489a470c019245500ae00c802a8aaf00642ab48dd85460a9c80148db9fde0a9485e48d989ea36aa46bd12d0542403246ac03b0725234e01d8ffa91a3088c6a3484f8476213a462c24306fd036623780d8916f17e4a2348b180da5fb2455c0e92c2522a62b896fa900b0afc40248a38ebe5a22328c6512f990d0609a834091131b74af948878ad236e2442c56d2dc121a62b08d1880ff05bc03f42ed848e5e520bac17505d921863af96f890b3029ca45485780320abc0e4933486d3145c1b4485586f62b62402c5d7225d1fee3248f2a8feb545446a47dd8b164d1a3e0c1b729291ee62fc93728f6f07243d4c2af05b91e7616d89c88f0325dc37c89a88ef71b2436786d12c7d0c3640692a1102a0dc40678243116e0c3410946f984c209747e145538e9e154a30cc4f71275154e30c94868393072437c8553059627122a9c1c9059e072416686f9146207242a989f30bee2404121970726e602e42f2894506ca28da37cc1c9059a1be237ec1732ebd1bee3ad85f726c2510237cd3910df207242a982cb11da26d437d85f7048a1d6c12f95a326e221e42f08795203202cca2046fb8392154c167844905961be447689b50df61bf44e685bb04ba1d961ef82868dfb17dc122875b295621749b8887907ce17842f2879513a2510405980b930f624c237dc1c9059624540478553136a0974143859507ba358c0d089b902b213fc49846f983920b3c48281c9059e0b2cc1b89c88cbb19749ac46f389fa23da36ac7532e3d1b4e2f2943e8d5b4c7427f8a0c8ccb13fc47b465d89fa26e2320d31d09fa28320dec26104be06f2317c641144618bc4a246418c822504278893a8c8313d427f8a028c5f13e4504462584865aca2feca03127626e450980b92945165e121970c8aa703b430797268a9f216446045498d12234a0e4c9690a9207249c789588a9307244ac824712d114e62fb84d5848e4dca247c10f018d120e2dd8286839307241a9895506c20d7c4b989250da206b416b88e309061ed4464848f09a31d3c2f286f4890702e47728968839307241af8924839307241b0897283930d4c4aa81ad0cb209844b0850305fe04f40e487b51192120c247c2d912d9120e3a7986c839334dc4b4409d8392027222ec6090591115637e871b0df511461ce884110ae10a439393ee855706dc36b833d05561f7440242e584de14cc172444d879215a401a8303088f3d3c4e143e989264eaa1c6c5db19f50e2e35986b90e950e26ab3810b24c6017c02e921e861318943179748851f33545ce84fb199507fe9d5814fb0324eea07cc68d0b25038e27c850309fe3492070c23b047208dc54e409d84c2097c3748350804b1d74ae2401983fe0094071830901c614e400c875d06f6184c070890304865acc6f2859713e90096012809d096e03e429c891e81f3027400c875d06f6038c30980e1071a08fcb59881110261e9c45080f9141661d470982dd235a46ec33d89f52e1628e207cc01901c20494939864081c70094071809d0b761aec08982d701f20064070838908aa0a3c9e88fb908ea282a071c445059a027416b80f9029e122c1c58f470d1e038c29c854913b9053e00c861301c210fc26a8539147217940a7438b813a00be348848a805315a41cb402588ba038404e869f07120a14268401fa1ea49e48d94019803200942a940198032283c00f890707d200bc24780f8803f038416b80f927d628ca00cc0e1087a111c0148019003e27d2014c0e11206007e9f58450803300a42a780190dda034407082d90bfa03e200cc029013a0094226801f00320e3432e838b0cf625d44f38a3f1322153c21e89fd2bce111c51097f10122120a1c5c0250716154e2a989e087171974014809d089a0e2c4ba8a3f13221d9c21e975713fa579c510438b813a00a432e8025089a1d84b52975707162874c4580e30cc30d8416e438b88a20384014854f0716007c1c6853909060b6cab2909314151976014809d01c21a7c1c6866123521974bfb91bf0cca5b6a32ec09d0cf61972332c0e111621f3478d90f88cc3198401283c7059e2782330c029013a038434f8389071a466c8cb855f0cba19ec8cf863b0cd222ac3b9859f071203841c6919708ea1e74877465d859e28fa30ac19929f5154e16c82db061203e2014c025013a16dc4f0838b0d7603840148019071a154c849921b234e18540cc956c8c2b03841c48fb908ea0a3a2a9c09d0b6e283a1c5c44d01c202742a9802907160e34c27865d05ea4f6430a91a50b6e5bca32ec09d0d3e22240709174804b02742dd80250c2b038404e869f0712134687a91991dea46c2012c025088628ca012c09d096e1344012853908a1009622680e10716262c50e8a0f124205ac01280f90ebe0494b0184fd09e2252c51f850d144d00964908a0f01c200a4012801905ae0d7c48380c71296057c0a080b91fc114e607093ea890703841c48fad078e18d47da444d890614e422682db0c2a240c07081250c8313bcc33461581c2090c9e9809d0d2216dc1c4838d1bee110c070809d123e50ec4ee981500e617f6b8b94d8889b120c29c8921047e11322e3cfad078e3ed22a7c0e1071212361e483cd2335120e01780f90a72038416b82d91242241c5198a0f090628fca77848c8a835b4c7db4539813a4ccc79981710a720fa4766809d0d2260ec25b93331e66)))) (q (q (ReplayFast.packedGroup 6 0x11f423d8e1690cf15b41cc45c38a3e147408b84670b8511fe40381cd1e6e380423f851f0a3a0bfc72095b70ad600f47828ebf24b5201e09e81f506ca056417e880710ce230c72082a705423cc474585d32f5d230e28f83dd0975219e28f8d951ba656f46de84bd09761a7c1e280412dc5201e39a8743001e1afc9798dbc8f771aec1ee93168f6f2adc27e8ac88ef71eeca0240f385920994079460b80a2014c07946078e821ccc305860708b61b02337d061054245ca30cc51d1e8e19ec3b086dd0e321d2c2fec5e90bda246a22dc67d0cea155a185d35329fd0c1e08e847708b5076e2b6804108ea19ba0dec56908f61bc40a392c4813b027430c81bd1219027604e81bd86c207240de82af1dad027630c809d048608dc4e8835f129d027630c81c9055e0c1c4d6809d06b20d4c16e8a2b129e06bc05c89d10392033c18588c300e217f440a87b503b517f612e971f0eb25efc520430b9456253c0d780b90f221ebc0edc1db09f217f2183c619037a0c1c0d6894f06be10f43db430783920a2c067877b060e145451b430783920dc4130825d04260584183831b131d0c1e12e825f060e0c1418591288ef7072414587e5100e0cde15a872328090c1e0e4837104c2097412f8337224e201c109830722911976047895a8c3306f421d81bd039210f430c8905120217e432e82470bca4dca30cc6ed0ef6091412182370c32219a3bdc1c9019e0abc3bd8a310f0224e44a44781817249fa3bdc5430aa21bb42f7874f0392098412f936f0bca2334a0c8ef9114a226c05987972542489495c80710542455ca5390eb06061a7c37c877b0f01219e12289c48f671b74a6347a98d1e1b023bec2a522491dee0e482af01720b741aa89288de708dc05c93be8dbf02e4b6546ada5361a3ca7e46198c3228c2320c75b0c3d0806067893a837b19040de820128560722320c6ad121a19041b088ec8c831ab44798201039206f4a4c880d2542323c320828b11d11ab60de82010d5a1974379931c8cbb0724476865d11be522443c88a111991ab60de8201039217e4122830d8bca172a100c201061918660e48a37128a0d544aa42018d5a06f4100835f129e1d3c0e4936f0bca2334496889d013a22644a08619290d1ab6100830d06c62512186c1c9061a06f232ec1c906aa255a186c6130f5108064808201037a08dc18680b912a50c360de8201061a08dc0e480cf017203f43c792a125720d841458992861b0724067875d129508060de830d0c8207240678613017253ac100835313a108060e482af0401190630981c9055e0804486430d813a06f418681c927c206f2186c74f039223f436784fb0bca51220dec65d0c8206f4186877b0d5a4e4449846ad848a072435680b9282a1e5443c8813291252644e889930dbe58fa3bdc1c91342251405c809d046e50545118791035e1ebc31781da8e371ebcba346ad848a072405c87b32829197632081bd11be2404474809d11fa13d41a9931d11d91906320865c8ccb0a2cb5e94ce8cbb06f40e488df11e6240411d81ad0516323c3f287e110f6200ca02871b0cca4d62320c1bd039219044f98945051608dc05c8c8f27ce5052320c1c9019e06f432082d90cba24dc4da875f129519760e4828b3062323c05c92a1271224c20dec1bd061b0b6432041bd8c8207240de88f3120223b4a4c931d102a2124a1283e7061a1bcc486430d83920d7428688e9294a23f20dec1c9037a0c349c88a3713e60d744d0828b2796323c1f387e10a1a200ca548a22861b07244da89d106ba264c14593cb191e0f9c3f0850d100652a44e041bd839206f418685150ea219744da877b12f617fc356465da9324c7440a880d09fa13cc42492a113d60724a1293e3191e3aeca7b883f0efa270a186c1c9138a27cc3a9971f102a1e5c424886727c6097413089872ba228641ce89db00e216e414341bd83920dc432e89c513e61d4c28d85ff1d8e5c7c40a880d101e21249508899284a323c4ae89a1037a02743648a23054a220ca4384cd0619257614581c88cbb4e4412281c9136a19744c9809d1382534c785887310f24a843ca8c8f054a510232ec751048a1974b6281c892b34a84b5c46ad83920dc4130825d2ba21be44de89cd0d0a4b2caef46418d5a2524320835f1391190651889f712b2190451e495983920d8c1ae89c9134a5264145949a8d5b241451889f712b228f44ae86ad139125760e48357134a02e4c1c49598172524a4abd36f11d125569b789a092a70724a0a93e90f2e26b445288cc92a315bc2f745af80d638d22d4c5af0b52155a4a6c4fb28c9252e05c93ce928f24840fe494381d600aa49fc51d0a124944983874a927b0914b46493b848a4c2a49cc35f05b924d6020953f1bcd24ce037802a925f321c5f38c1d2bce326a2d3c23d00e64d9c62245a58b4e14b42d245898b125cba33cd2472a79153e14082c884cf153c1334019803219e2080c019020124ae00c97c6924f0064bba44038032100a492c0192f1d248e00c978c838f00640e34921803250e248fc0192e71246e00c973c922f00649b1491380325ca2488c0192eb9243e00c955c92130064b47490780325752481c0192c5d23fe00c8dc891f7006472d48f98032501a47bc01925a923d600c945291e3006498948ef80324ab2475c0192549239e00c929091cb006491448e38032) (q (ReplayFast.packedGroup 6 0x363c3c5803b02950b9e290851f009e56bc01f8fa31dd63b247578e7d1dfe168412d830300b6374c173814b812e1dd2090c0831992147478f8dfb0ad245a401f84810dda0484981404d84561a7c02787350e86052c02b86c5009a157c0cc8059007e527a0a5c6bb029508ae02787350e863554a7e421d9b1e00ec946414b81063324115821d0e861474b34851102b2067a027c3a3009e147c1e2814b07260fac25c92f90d7604f400785a11a89052e0278d71009e36241e2814b0a3e0cecad98d6d0a6a12e431d869f11d10cee1e2822b0a3e08740ce84ba809f0e8c1e28393009e052c019808319921cd428f87430a3a12e425d869f0d7e4be424395b309ae15ac94087c911220cec33486ed2b690cee31d83c91da108be005925483b718ec0ed404f8296013c11787a4809f013c3dd833a87d7147c1e284bb045d0e8e3d2814b9c823544027876f0296061c34f83eb00ae121c35d8e2f1cb20f241d18fa282971dbc34f8d5102961a9402b84870d7638bc72c83a308ea0f24b6c476f8e861a9402b84870fd23764ad983dd2cbd1a966a8804f009a1654264833b0d4e39622d0c083082e33221f5c55f079a4c1471d95bb2bae39643a38e24872739040418cc9082e10546de82a71e6108be6b88393079a015a112c51f0a3a1a920a5ce3b2b663762027c22f0456087411285a1027a067402783c51aaa3ada027c21d0456168409e819d045e147c112851d1d6e013c3cf8ec925e61a7c1f5404f827a015c027814a8b4338a46ae8033045e08ac28f821d044a37a475b878d097212f41e28181100e3b242d084871d66557c36387c51bcd168602b85a10ede5512403d5b31d6a0f1474a478d9bd256cc75a80330d3e1e3435d84871d923acc31d83c92dbd1e360198057009a0f34a0e47478ad24cfa305c5ad0aad14d66c484751ad90fae7d186390c76119475a404f843a08ac0ce804f009a56ec28f803f0abe0fac6b68d7108ee12ec25e83c50e8d0fae01f821d04560674026851f0c160f341f584bd0d3e4b5c4468787104601e445e818708ee3ad21f5c22f045608741128eb71e0a0facb2444cb8c7614d21c9c3c50726132c76a476f8ede1cf23a3c69f28ae0e5a39ec0331b0917162af8f108b870b2c14b451380420a7226bcd8907923baa26ac0331dcd133618192dc89970f246b843938a3e1484bcb414d807e053495f8392890f147c29083d72f2d11fe2b596a0874718ec31e8e3b2bae3892079ca6d14ca13cc53340d58abe00fc1cc40bda4ba00fc6fe4083810602f423f85a104ca0354a4b80bd01aa020c079851f25f2023c33d84b881ab02f404180f30a3e19ec25e4083817a11fc26a822b00ae0e8c117851f043a08942908eb70106132c040808f077a390476a83c719fd020e26680d5074603cc041851d090d1356117822b043a089475b833b1ae1133623f87350e861b1223fc3a308fe54e472040d58746020c06a44cb8746020caec448786560d84b7643a388de0e8a23fc7bb01790e8e05e95bb08fa0bf46fd433b80ae3e4c2d040bd8e6a1cf427780f30e32102c05e40f3810603cc1d18bb681e7147407180f309e213dc5e240f38a3a038c5df84fd177502f605e846f01e656cc46140f388f63c7a05ec5e10106147429083a3176e17ac05e80f317622e945d78bb3099613342fb84d52dda0d5c5c0836d0a422e942fb8bb10eb6147c5d6822b0a261d0c30e942f11361a244008b7928ba0cea079c08307462edc2f585e10a3a148407984f50476337cc2b8d0481e7020c1d18bb70bd6178428e852119c2340c68584cb099a17dc07993cd192503ce079808307462edc1ab8c610bd6342ca3182cb17f903ce16b8ab8817b020c1d18bb70bd617843a3822f0a3e144c28e85211dfe34e405e836106b62ec46708d0319fa342c6498c61035e17dc9cd82390eba1b5c588969f102a2034a5082891016220c5fe84d7090e03ca1d1c0830a3a0e8cad48bb0874714742e240bd8bd6178428e8521017a13d411d8cdf1a0a17dc20c8db103a6003c2ca9560817b17ac2f080830a3a14845d98ba5083236c4443803b104a1e3423f80bd07460d5c9c896ec88ff17dc3ad94312705030e06885f727bd020e403847f2b76020c0618a011c01030e10e835f06ca13bc112880703fa030c28e88670b86340c648938d0f6d219e1af83651a1e4e4464c45c388fe08ac10e80832f461d0c17c831f06b20d7c2778225100e07f4061851f0a2614842798ab9192631846708cfd186a2d1411e836b0ea65c7c0db80d102d636b2041c4ef044a087440381fd018a030c04e80c1045611fc17c95bb027600ac1b281cd0a3e1e7c02b80590b4201342e180830d3e237c2b0886724aa0f1470148df84561d0c18f851d1c4a38ec7148473060630ec61984f31869219e01e941c810708ac10e92f3262e020c0ce479f8456087435d92f3262e0f8c0ce447f900e147c28e847f11be1e7c70b886709721a7c6ec82ff2b6e37ec31d88e98ad239aa433c8070f3e01641ee847e8f3f00fc433879f08fe237c0e683c50e6a147c3a1851d24ba15a441293030f4606040a6925b097a045c23386bf1d6a0f8c0c38d6c90cf1e7c23f88df039a147c25d81812ba600123cfc8df11d21e7c41088ed10ce3962476c03d1cb123a647488df039a00fc0a648e98a3e147408b811d08ce3c7a46fc8071187) (ReplayFast.packedGroup 6 0xf248ce49e193c21d1a69bc98724ed34c61a484df3041341e2e880b099931e7c2f74ca7a6721afc348827c9863176c6184c498bbe1a52619c6e9297d1fd63b487f497cb15442a185ee979b2f344238be498630d1c14c4bd18b424b925dbc35106cd2ebe82886a720a9209e3b48826975b003c1e04b81804203ba584c24b03f9283e3838a0e95f71a5410e4af19e8e0d9a574cf67079a5aaa56cc54725c92a063b0851c931315b44c448c388fa230a532c8c309024c22521c13b0055290654c8a4f064a2a0251fd4270d2e155a51eca83064e2a7251dc74d129928e62409054946f130cbab84ba934f269c6594721848a24f43908ae8946b13dc6504a3395322af41938a8093a330744e88caa94630dbc0689646945b31e40398b22945712840c64a2989e213f465347b78f6e13c42798abe944f09045264a2589fa4c8a511d5630bbd288637385569347268c7e74a1fa59a3da250ec9252c59286e85b83cd1ef1286623b84812099285e2d08a1587c24b92509d0a508ea42ea508cfed08ea3f8a507c7110439282e0f98252941307ec9274a05868a079c1b34a039a1a34542808bb494032f2c27e8bc293ff16241df46958d321a542ab49fd855e07241bc8291068a238c0c649fb8af640124fccfd91f420a8c7c549f7924a27d60e384ea93e30a7431ec54d05e917662ec821c861718f418549efa22a0f1c87f49ed9f0e0f3488a49eba0d611f488949e9a1ee11f4833449d893a13024f3c345015a073a4f0c3450319277615781c906f21c3c2f485ed0b42155a4edc35b25b12766382870f0439194e32986ea93af126410e49d3aeaa26f24b5c96b031927461948b22926308641138931033925263048359053901ae0358948939f02ac07749cdaaaa13024e4cbd1064a2bea4e0c3cd1f3926f68ed83cd078e3efa1c0c9bd07023e6a4dec3c707923e824dcc91b0d7d26d605c8b86935f06440cb818c935b591482849ab8d4e157476d49a9814a031a4d3cc2106522ca24d2c9910bdd268e0c390ac933f09946af83eb062e1e7c2ab499d84ca357c0c688e50a3d266e3c4800093331ce439786be932f431c23790c28a5b1dfc2968f0c82ff05fc0c64995890233fa4c9c249111526362bc898c9323246c17347758086295ca4788e30ee9263e24d83bc931b157c7a9498bac5623ea4c4c47d1d1d261e0c9819b031926165ef8af106562fd24c1c33b04f92606490818c82070434081818c92ff25fc7ff855b1ff925fe2b0856720b925ee473871892f3238c935497794fe2ab41938a9492eb537c17f497391c212ba4b8cf4705cd25be08d896d86061f424b5c13102fd25a66248b092fb9259e6458325186125962b58d1892c731e41938c2492c32384254495592aa258482082a122b9258615182a72029138e27188d092bf2494275495d838e100405849579fe643dc0e9906692ab3fd488282a5219d254e86b8ffb054a44724a7c50109e62e6a0e0c1c5038200aa32dc5330cb6167a4a4c4a528992516a3f9488928308649f2493b86ee05c40c649378bf25ab206ec0e701ba1122319c37902e60924319888b033a021c490493182a6056c42b492d843a003c72649298a06052a489c56d2b31243642b82c8920b0aecbf3490187a20fa2034c06900ca063247ac053079623d247ec55d246123d60c3803100f123ceaaa846891df15a49a548ed83c20632474cc2506522cba46fc68f096a1b02461c8c308de11ec85348c3acd642d2433c0ad0319209e34886be900f1b44bd547f58d1e12c436247e9abda3e1a3e7c6810b5e191432384068b5f5c3c340400f801e16ba2c4c00f0b110e2600783888613003c184438b801e0e2a3ddc00f2bed1e7e007980c8f1b003cc0f478b801e5f923bac00f29611dbe007958a8e97003c9254747801e593a3a1c00f2fc11cd600797a4820f003c08346a5801e5aea334c00f2e5518ce00789128b8b003cb2b45a1801e5d4229ac00f2e91148600797308a3f003c90b451d801e5d6a26bc00f24bd121e0078e68880f003c31943eb801e508a1f0c00f29690e8e00788f48727003c9594369801e487a19dc00f25dd0b9e00788ee84b7003c9284231801e1fd2115c00f2499089600787ce843b003c3a5418d801e08c20a5c74d2bf104861249720823b246c3604083a1ca0c0c8624059801e16bc1df4057801e097437f87090bd24bbc2ab4039807200dc833404f86b61a02026c5852a65003e02680830726148428f804f001e0f14ad787350e86016402b803f078e12ec98b81810d7e56ec7688477023a37f42e240838726003c1e2804f0a3e066425d404d801e0f1402785210c6a27a2007c04f009a052c1f081211e0a003c23b8cff1c81003e0418cc9001e105c6de4121809a013c0a583e100ae0f5476a8d3d00e2147c28e844b2b7656ccaeb8f371c023a8c01f848107da048431e881b104a20847d181a50f46224435383691e9a209c9fd8163046a345c937818c829701341ef804e809b013428f84b90f4a3902090d5bb2bae3cdc3a38ea2809b08ac0c0869f009e020c66487350e86013436081990242052c98285650ad210547ac414b9c2e11d431d85a104390486027822b0e861cd402686c103321afc0c0869f0a42147cad7851d0242575c2338465022e008431c854d0506101c1738e171bd237bc1128ddd1bea168412d830300b6))) (q (ReplayFast.packedGroup 6 0x5e7a7b0cf61195923c634688f0a3f35f9c20e51f38ea2269a8cccf7709023f4251cca391fc939c61e491988eef1a1c3bb46798cf239c28f7d5151c82360a8f3d66718f12dd605c885590aa2dd456d832917252cb66628b2d065631ca8f1c635050d477eb1391bc918b23149c98e9e9dd7089c77551db859e5f9a8ecc23714a5474e122823b1489473627d8d22a3971e9487b49c19382459a8e4c9210f75471e2d084648fe30c0c3f849338162242449951c581de0892210c33308424a02251c4a314290eeebaa83baa37701ac21c50db84be436a6b8cd71054e53e2478c7390d1623c21b4c25f008e029ca8a88e306d146ce1c28c31043946c610c9324a35b1d84b8151a78b0a2eb28cfcc7d2722334a869c381054626f27fbd0d31fee0a948874295852a0b228cec60f249203b4b92519b819e4b8a8cbc4e303193e761508f9ca30f121c2ab51818d2a0c821ddd555077639842c68320a2bb183c8ae517582360b8a8b4c68f0781458e16d87bf087a0efa8aec0ed0591456e21e83baa2af1e943f4514b955202e45ce512fa5ee596417f512b80225dfa894c6950639436e893845aa00310fc08a80588efb40043be90da96c317945b051278bae176c12d48f391e65472227c25f089d04a60fc964282075844b21812b0252040ca2f42c5870a0e0c6188e192c720b1410e831913c1441653282f4801f072c00750ef86a60a5a338c5e519a919ae338852f0cd503d607a80049b3353249498d98a1b31ff419950cf9026228485250c79b320344a0b50c3857e594285ec4fb158942ae34795a6a14342846d250a58bca186a850c72309a1427e2fc85ca9ab302e46ac437fad660dfc82ed51b1a51413eb768bbf01c62e3a5dfc0e309fa2efa820d0411981413684f846f215138be8288e2f240d3e5e2a68f969fff3ffc1e05041824a31ca667c4f109fa333a6a5c5610af6352a81ecc1d1942326c1338c50a03b12c403d5015a216190c87250118ad6484a5b4c5f90bee2da2801c75b0e9e343a7ffd2bb0b113ff60f981e903193fee0e384ec9feb07d400b4fef83e2079c0c64c498e8231227a9c03f269129960988f529187230c5324fe38e8a1cdc35f4fd78ae61e7c37f85ee89c7138c7a74fd38ec21afa2ecd62b0a6917562ea85d89f831da43d44e1da95e387423e920e9f7f1d844dc4afb86ee2bea7ddd2e512f93ee6ac082f49f6b176c1c54faf88b6351a6aacd5505fd3eb6855848124113ea627f84fd17453ad601d8eb49f470d641294f9b88de47ca7cbc53f0bdd3e5690083c723992df611a81410a062df27c9ccb130b2314a7c8cf4713b100deb3f80371ff136161418d848cb7157432d4f7d80664a0202bc5ed00ad0e261ef8388858f08e416341078146041a4c5c6231315153e307854e920f1a6c4834d8f8eaa363a7b7c1712ab13d9e3ab930c915705bc455408d81120214046809d00550cee132833a82d308dc0b44f638a3251a2310c2350c410b1e28b82c6820f006c0834f31ac2a3a8a478c2db013a23c2659c34105fd192e3258f30863f0c7cb1088e496ab1d5c6594b0b86560c9c58549d196aa27427b0cb5b064a311a7afc325186930966128b2f064a31e27acc0190d813d4e09a818c9b63054c0cf48b38ea6502445948f191e236c27a7c3e10f153d363a8964b26b13cde1cd9806947f28fc10e4f318c9204ea795c2ff06b60bd278fc23906fd3c6e14496c29e3305540ae802a9d17056c0a9802a9367036c4d944118822177a301c9211d151806300860308b6572219dcd5f06753c362c48bac9e0b071c2734eff971a5bb2775c21f01622392772c46912f93afe2b98ebe9db714045cc4c2198fe32346108c9f2bce2fb276ad41b04c525ae1a0896a9da308940af417f872605fa764c7592d813afe29a86809d6f1404ad64eb5807e3f72759d1652d36413a757c0b1124207141b34bb7806653824a7c1f5176d0a3e147894f2ce22e8a5dfc4f1177d235e46b90c89d470d9c17583509d2b0104bfa4e8f85460a9c80e4bb785ee2eda745c1c106cd39f629d85470d01137e26f85109cd711d4a9c4e6991c600ac112819e9cb7176c14c4e59854a0a9c70f4e418bb6087271dcf651f020a9c7db4e3598e64e446604e2f854e4452714cffd054a43624c7c00f131e0632712ccd5272231fa70bcae907020a944de4e1389864062701cf871c030a9c7b44dfda2ae37f415296f49bfb3fcc15190129bf746cc93490f49beb05cc34e4def98622ccc1ba858916660d1402c4de99f0626f41538ae89bcb0d3c468432382fa1a6c17583229afb093c6be931896670a6414b85452c792c066148b3316020c9c58c4c29ab060c941958c289bc733cca128c0a99772c8c65595a519352cae65d8b2a9bbb08f45334dd98b9e1baa6e9c0ad27f937260c3847d1fad3616128837324ca4b0c6c240bd890202f26dec021052d36e624f821c9b63177c2ab4dad843608a40ce4dab815a0a726cac56f19911abe3aa86ae9b1f1d5c3a68d2a9b133ea41e49178944315a42b68565224919a62b887030cd11b8e1a886e3144136162c3851e9afb056c481444f8ba618fc227891b0e1e1b026b8cf69079240f26b6c56f2e7e5c0c38787050cd135760c381489aab0bac1b34d518d1e59a26a3c7410e661b026a2c6e30dce24aa69ed80524e134ee2c2975298931ce46244d399f6e) (q (ReplayFast.packedGroup 6 0x12e42498181133610fc921499b81e2012c03a86c70f8a4aa46f391f486df12e41b7833292c7069c71a919f12c64c844b8d391170d0dbe24282cd030203c417b8287116238a421189551c2e266ca864333859a093c16d87d7033a4bec6d696bf02de0ccc1b7856f0d6a1af47c88cc886df46b41434333849e5afc34f819d02e605bc0b08dad25f61f5c16682d703024edc2ca95010b6216ac35a8f5b05fe0984234897106ce0bcc1a1874b09da17c447f836f05b603c46fe842312aa014c03a87850ffa0ccc9c88e8f26ea4dfc1ce8ba8a76f093cb5f8999033a05cc0b781611b5a4bec3eb938f050e0bfc65384690ec20d9c276843f25bd13b6a6e840909d94b7e70b836ea35b329c8d6851e93e30124484434b815a29941a589f0a31b59bc5c74001a5be00027d3d18d079a3e9a954c03507324aa403a5379887e3982610d37919a126ce14c8545296d0dbe1639391182e30846388bdf18ee2e1c1b789b2858f31e465c8bf3173a332c1638cd4a76b108c1e4895495d33e0c1c082a115d14e964e082a113d94e569d582c922ba59b20a3c569028d3f5e39c872f1fad4e3e8d3938da7560a1a31ec33f0c7a5782163c0db058d2c4636b8b108ab715842ae855b2249266e4cd882ea7131674b994e8f99de301c62195e71a3538a6aa08e291d1e5502808d28129b640429bccb9d17e65d6463c537599362ee4bac8c04944f0bb4513536d85da4db411e8a9ca6e3089c09d8942a3b308d48ec501f8546407a9b6c2ed144e2c8a9b3c7510a554d8e6498a271a4d4d867e8847b1f953e767ce8f869477325c64c8a99192228ec5c54a27848a289a9adc0a301dd2f2e05c8bcaa6471b4499153538d321cd2581cb03163502c696191b101610c7e18f87391ff526568549205132a444a674c5150a32146c6745351867609f28fec13b042a067a521c92114853e6e8fe8f9aa69f1d543a78bcaa697105420584e6a69349e428852938b761b0a8e2d643238a057a573c9d10b9625a24b3cae712cd030e3a780c29efb15ac7be429581ca0a522a7c0ed0a9d1e763ce809c93bf027416d89de941b027416d8a0c9d5f006c7574775813a1dd249fc761127d3d8e11b93be82d30dc40b446698e1a19a26e4c4811b9125264a49650933b09744ce499f84c2267a3e7c5710f9d18662848618977f0dbc7b1441388262efc94947b78f6e104c75280b919be3424a498d02a68f430c1a6533fa81e0d5c31f533b912219aa99cc5f7266b2cdc67093f119c94cbe9ce86dd28e2073a693cc81192a615c6494bbd9a4e2f0c5e584f317792b9e1958ae6939327245f5532d8bee2fe2994d36f170536ce8e9852a98cb087c1138db2980330046328d1526de3442992cf8908f63e3a98dc27505914c661ef96c6a39b430c10e4d27a39a140427a8d26a62f17444a8531386ee4ed2985c2bf0c211296252818c869b0d3410e53098b96474e12091d2a60709c416e52ff99fe3fca97cc2712aa923f635388fca4ff1cc493f52f587a610e295ec2452be92de65bc8bb5064e2e2a7e4cfc925794bce40d924107e146d614091a5a66e09f20edd0f5236a076c8d2503d850255520ddc1bb0161280e81e8c928f6f1edc5014961825e2582977cbed284a3232971c1ed03c60e4a96dc0152aa1465e24b8495232d1a862af86a0a5ab0f642605291838e49e2726c06307aa3932271c3e109c545de39892910b1a20627d2cfa5079245da968c47b2a71248e4919478a59b34ec03d973e80cf019c077406f80de00aa07ac0f500f14b2e391936a9407280c55c51cda39a34b2963c23b0a55280e56784f7158928065018a0109fe140c6964db98b4236e27b8c035007e3dc258fcb1f198d4b16075827ca5834eac92c8e78a57f4bacadc854712bd2ade66f8ab71922165c68252b39b1e1d443ad8d2ea5574aac10e494381ce250a352ca650e8508b6328822d1e1a137435252ada21611d488c52ab867618426dcd2f709b636e48f652a7831a36ce05888e0945736cc23a8dce89c7138c3a0849f17a1138e3cf96e917a2138c5154ba597662e2c531859717494a96b9986a2a51b32646898ce70b2e2afa907d5eb09cd47d694691f4a3db16849754b21964247b28fad74f223d3e6e907847523e92c8623d8f9a963f13cc65f4aff8e624a42133caff161a2c841338b1ea53b2c1c5a88b1304ce2d3251aca3519594a4e5e284f71775166e205859aa5231ce43a08a3ea51b11ec2379110a50b0dc4bd3527f8e721d043a28a3ea49702749254513976202e455c434d8bb60d342898742a4f324942765273a4524bb24e5c03500a2272a50cc96319a5284650c8a10a4df4e4464b422d844208b4786526b85325f9c14b854d004257ba007cfff00360074007526996ee0c9c5d052638a22230a3c0c2450f01452e4da931d2295497e91695dea4a3324c61a83271a1939767488e5d0aad49363ab92c10eae1aaa02cc43300b1238ea8e86e92cb101be471806e8d2b1a549dd524ba4525562923c36705ee30ca922c8e325d9219e0558866a46f24c41645231802a4db2915d5f113c148a606280c111c5489e0c88fb18b8a517a703ce072819171e1e08bad0036072a246c48d0b8d30e661c8325192d39c67388fb0a44726f41c082a31f0545a63469168a43f4b9484943b187620edc25d49b5936a2a5290dc073048a4b8ca3e52178ea6) (ReplayFast.packedGroup 6 0x150c29d85e1050e0aec1618273058209c4730843b07ca4b4c1cd8633022229244b489d10eb636644b38b41272e2cda730c28704e209cc2a18e610c6604445f88b009fbf0214031924908912a0614091e2805f2a0436c86db125600ba2d3c0cf0bf2169a7eec32b25491146068928708a21e3a7e2d25f084d3e7ea4591cc9f273f7c7f582a31fb93ad60208eb49f231ff419748b7ad3a22da7acc7610bfa17a47ac4f4380020b6ca304f2b9f262e424b9c68f12e516be2b885ae9e0f1e9487a4e61889210e471ad50127191dee1b680cf0ef5382691680fa9c0f15bc4c8973e9b6311bc4894d7d8c1e35f41ad96389b5b18c46d695131afa174c12f89d91b6249248bb801b297936c62e9825f293a57c400d9177087136b6307933f087e0b726bec43d0c7d35ce35d83dd0f9d330e318950698430174077424f849e59948e740f5806203d25d2c22126e12e5e55b928d18422e92530cb9f14c22e5c2cb8b869877330c6398cb50b2e2a92610ca3b09f61b3c7034be59c3a5f5cb6a936096134b6420e495f898658a425e49358bb60a6a38bc7270e2d1a5e38787050bd228fa317cb8d23190dbe1b7920c8aff130480c455b99e2323c604449791125c0c4af444f892e2852127c5790afe44fa045c57b04dd01fe24f858d0c9a1a72000c07f01160004127822925d9093e0008159089e093c04582cd00020b6cb898941034205cc1ee84b90d7a1aec1ac843f1269113e045810f0002056400092fb16121024b54824f059a00043eb8359050e386434b407f82b2000202bc16d1b61000602b80011b15015e089810f0002015c1279299258601fc1e9938e80ff01fc00082d185fa068203fc0010342056c21f844500ae165412792c303460b6c03f856f1ada1054205844f136e2424275862f1d6501fe00082d7059a01fc0edcd7128a901fe0c082db01e2308416897e7083a13bc98e8be518e5015e0878001049e068c94c844526f2111400082d7049e0b340d1817125324b0c8d882db050e147c2a3858f142a01fc20a97030dda59a402b8b211f9a266c0ed407f800215140d082fd00020a1c12e82cd0342056c03f855b2fce30c414c841d1ff60d6c288455b830203c42ad4c238b120f025f8d3a513591abe98786ae97cb31e46388b872b9e31ea515c46905fd0006045800093e344349384001821e0002468c70b0e0223424d2cc9918760c9c68a499b98e6308c1938cc49317336c63f83271855260e23b8fc492c70974036802a926b1f5c0ce82ff02da1a94b1582f48dd3454c87b82a323710dbe88d82a322d50d3eb05942111fd0b462118a212975000637483dd0002097c08282d10ba6544c21f836f069e24d21b7c0010dd20b442e9843f2a260f7412f824f2d7e0d3e2b782db059a16ac4c589a485a31ba41ee8001020a0dbc0c8893505a21aec1a742d186e60b421a7c10500021ba41ee836f126a12d421f9797049e0b341a7822306ea1cfc14c926b0a9a56e4ab489631456260c23a8970930739541538f5492e33c4c1538e3692c7357c71a95391caa50dc7118d4d089a38aa1a7c191135e1d1c056834f21861d2a49ac2db2f820b3414c829b06ea02b44d7436f8dd20f74000824f2d7e1aec35a86bd05ae10fc127819d02de5afc0b9816d1b5a1f5c08289350812012412f824f05b60b342d885ab06de4a44288969305cd24d64ba87190db23caa168c24f05a227823c2cc7b27223342374c001059a041416d8287087e4a5c2229571049e1ba43c28c3107151e16ab887852d7d1ba6143824f2ae21ba43c2c19113c11ba63eb81df1c311b1e1328d5f0fae4bec28f469793e206722acc2651abe1e7c2ac455b9c2e2214a5d84228ab31c3c38289d905864aaa276c423079a38a226ad5551e6612e21b7ca152c562f4206fcbf118b2330c9b78cc68003111400082d705b6037c2b9871305fa0d9cb818be525f60cce17c86e281bf000408282d7059a093c21f82fd0fae067497d8dad2d7e05840b98e610d7619ec96f87fb06ce012e37484ec8003111416b81050666000406f84b500960a0435a86bd0ade0b6c1b7836706ea33221b7c41502b6054c3768f91044615642058889126656e43178f071c863d0c6b9847509a908964b88b9c80970ccc0c88105049e037c7f1818d096a00040ad8287275604141278fe3044a572416682d7082a156c025888515d20dba2adc25d194e1d84301436f85ae060407886c70ec22f441b78e3481bf0004199819105b6529c25c855b05025cfcb8486970b0a5c0cb2f80df082a4bdc36e94711af9156e1998105050e000425c8885059a0b5c0c080f1082a0bdc93888b115d2156c363d247051e52ec7cf455b84ca357c12780f10e1e1c147a38983232e38d4025836fa3ea1de47e44001859a0b5c1b780010b2a12d434f818105b637f421180350ab225549da955f18421e149c890d88ab310fcbcb400186de12d434f818101e20a1c9d58e290846255470b855b000238221b7c333059a0b5c08282db294e0dbc14084b92aaa0bdc2ac813d030237f42118955276a014c4b18935135e3954711844d1abd156616d97c12e1216142ab85590972124c0c080f1084600d44cd89af1abe014403a87890d8e20943e283991bce28ac72c8e4e9337108c16d97c12dd212e424c82231336283c747d2470a21266e01a82db2f825c242c285570ab2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x463e98e8c72a31b000404e9228a3172ae498e8a98a30f000404e83a3121d461616e917f85760a1a8bdc6bd0d6a36528b5ce29229f0f1c4aa513f857e5bba876c21f04462782252c4a5043943660e3846aa10b0bdc18e50839fa20a4417587410e765892816c55711ee0a52570c769238513ce368875109e65d2c9e0463b8c762b827f5c2652aa93f7e495899895ff34b408144a795fe129a7eec5eb129d3f460108013052224327d5d25d1dd74cec41043219dd6312419048ef890223ba756c8b1275535f62c28cb78ae255fa5f8c4932a012f968768ead1fa21f2c4118bf1232a244c50383c517ca3eac0e883c92326462c8bd86351afa3f4c8c2846f231e105c65b4fd38b0a04bca82849308ce14fc3709797086208aa6becfd10f96208c8768a0717ca3eac1e4917b231607448c983c512263ab4842908308fa124c8c797970ca210c43a584b897cb35f48bf8fd10f96208c8768a07078a244c5f891950f864904089828523260f1c8c5917b00c655945f2908308fa124c8c795af082e107c75e902c9afb43b45f89195081a32de153902c97e332dc5f8914f054243b25f8cfd10f96208c6be919323162fc4876856d1d560744503847d1f560f1c5f2806322f535f62e9825f0c6243b4756856f2f5e102c20a8913140e463c997846f08fa0f148c2908525ee151c6be8e069fa3379c8764d7d9afa4c2a7a7c045033259da696c1971a593cf63488fd29a7b00040a892309a5b00049134cb7883240b25f8c415231d2f9684281132ac901660f880591fdd2e5e7e883cd24112d0651f8c2293af15c435d89d72f312cde4c491ae9477054479e49e78bf25b324ebc70b0e0214d48c349ada72a49224cac27305b9238e16e81c585820a1a096c719025a071240fd24922ba183c4eb93aa8f6f113c0c64543903e0e621e1c943135d0c7e2ce8fdc838b266438c412d8db61b6449541118ad6549494040eb844e46ea042c631010a45ac22485730ade2cdc20c80eb022245ac31880850892102c07582dd01da541c2f68b370ae63f7c13f915d025a49dc04881cf008a077a096c9e709ae25d2088c2dd0d86150c143827304e20aec08892c303424e8c745411182222c0442a8a49017226b2075c38301d504aea96938c81d70714165863122d6541c042840b0bda112420a856f166e106407588e3050e09dc1e1812b02be004ca4e812d273e15cc2b7853f17e2037ca1e910c825b52742b785ed082a15cc3618b37083214fc97b8b210f6d04ae2b985430a7e14ec00a8021025604b469e812f175a0c7c1a9913f1fd50f0e2b7828704ee18c4042916b0bda112420a8573166e10640248a3b1a7a4eac89f899507860a3a51dc0490bda150c015894314764e7ca07895c947715cc29f846b258244fc147899491c715cc2b786c30a7e49dc13f92db293a555488687b791c6280475940eb838a0b2c318916b010a102c22484150ae62cdc29f80eb25b652ccae544eb895a12a4398873909d61e2a075d5070ae615bc361853f0a761784143851f1cf209f4110913f0036007421c80eb0be244344718cd72612334a0e2c2cb0c6245aca83856f0a7609440e2828724ca43620e2c2cb0c6245aca838085081617b422484150ae615bc36185430a7e021c04081c51476094402b894308721cec4fa83530f6d28ee1288631010a45ac2058449082a15cc2b7854300ae250c21c873b13ea28ea0e2c25108921b0c2a1853f0a7654b42198173111639a40cf812b038e07143db8a3b8a7e11ac59088e3822254e4bfe47b788d62c8460040858bda0212271c23701724d7a042c6310876102c20a808506f215cc2b786c3166e45ac20c85430a7e178447187b714760f9414382cb076a0aec160825306ce4e745a0804925ee138a5a0c603254d28ee8b58085059609fc5a047b7811e05cc361929b034606841198367273a4bdc5908ab714764a343db940a91c710ec2b788e3011e32dc1f248e38c6210ec2058415010a15cc2b786c3166e45ac29f85e10596238a5c0c2a122a9238e1b3939d08ca138e5908b9681df34b4a368bc2810b18c48b582dd0ae615bc29d918d070a0e0ca8385ed0876597420a83c5166e14fc07783d5010a02248e283c309c62c842358b811e9d138e3db89948787102c20a85730a86071c9a589f505fe238c736846881df18c48b582dd0ae615bc29d918d070a0e0ca83843b082a0f1459b83e5050e39e41e1806d24b2138c077964317ca455c57a518d811e49948da8286a2d711142b78113050e0b342b986c305ae000459b86310bc210fcbaa9663227e04443c28225130a4fe484f8c78a27f15bc7e6510da5ca2c8259bc6310ae615bc59b910d082a44fc1b28445087e092c29f853d06b204446c586c30002041408982cd050e0a64baa8bf1160239b406f8a15164144fe0878b36a21b0b5c59b5041a0822c7c66050d9a586147a7fdc24524492cde1af8b369fd7119459080de81d7150c29d8e6d04fa004407597d92bfd39860ae8048966f17b459b4d27a33a0b7259bc6310ae6150c29d841908160b7459b827f16823f7c224924901da4574a968633012249dc0ae81df039d2d0631884150ae615bc361853f0bc210ec0478111168205d4aaa92e516424d8c9c88d0b05da4ce49b94b41949225a44e8824516824e5c9c889a69683349c2cb9334966f102c2b9856f0d86) (ReplayFast.packedGroup 6 0x4b6c93b82ff1baa124c7dc925d1c6e132c70f4447823e00ec6af8d8b0abe0bf417c8dd51c460c0c2f184bf1c560f1c22344bf87b20c1c25f45e385f2388c17e8dd51b16357c2bd869f1ab60f141e38e2b09760c1e24284931c6e4b7432187ef060d09be10d811f0076357c2bd8265050e362c2af87a504c60f143e2877309861a7c2cf81130c26541a08fcd5f0af6178c744811f051a010413182230f86373c6cf9235060609ba6adc55f293d355e10d80711e4d35361538f489a832edc6ad4cc3851a088c6d14bb78226330a4b8c21b1e4d1fc6089828682bf4b6c0af477f898a4bda39bc3c71b1638ac0319564880b046c0a242298c92541210dc77f1e3e08a410d8379050a546420280f10e6e36446a68e270fe241dc20a840b1c3e390c718897105fa39524b8c5c91abe01442b4888725e2206c1e283c92482362c7158d97271638dc20f84932f2d1fc66af805106ea0ddc1bc8e4f1cb2596c14b8299078a0f2400d80212f82362c715863d0d3e1aeca818e231caa1fc44b84737aa3203c420282851e3e357c1ba8379176e1cdc15382a11afe3a4c14b8299003648641e283c92f82362c77086bb2a0654e47aa84751e251cdeac88d5f0e6e086c1bc8e891b9e368c2f18dcb1a82367c7be960f05460c0c22687c3078a366caa68d691b4e49042e0800d302237ba5dbc2851e3e546407884050452086c1bc9077082a2edc7448dcf25a236fa5dbcd5f0542355c7469219078a0f246c58e830b0a5cfc35d92d11d2d1dfe6af822904360de4142828d0efe15b415382a12a3203c45db9077082a377c6ab8e7f1d1a01440c3847d25512ede6af8d7f1c1e3b140288187176d1dfe14284051abe37546a6957b1c4e01440c3877f1c9e159415c80bd078a0f2472a8d8b1afa38aa3bfcd5f050a35340288e271baa55ec1468f1f2b2208a410d837920ee546470f80f11c8e1dfca9b4f1f8166088c146494789265622299c75d1e3d009e013801d02aa251a0a3c3cd007e12040a34397872e20743b98821112219b429992d698c71d6ca484bd59516318463197cf17a946ce240847d2409051e0a38028a35b0904b665195ac720dca60acda50bca1d3c9a249a1afce1d1c72d963901d6087211ac2d700022c4c5c1823505b631a46288af106ce4e6c40887a7134230540b18325232926864d0802ea32b062c0a08c6090871794636426f9ad2002c13744298852210cb00495d804625728c9c47d01a940b6011902ca1db0884876513f8bae44fa696c2231a5926b62af958e8c0303b44d645558aaa1802251c21709450da600083688713088c1c441078446041a85ac93527912a0627e90b4947705b451d4405850a2a02075c74101d5039e0738404a2b3289c9b650bd84764762840c5d326790a56304829491db0b6c84040c7808e031c0f5c1eb044623b285dc2472cc6000495e4eaf80263aba1bfd21506fd0dce1b991b2a0031114800495d8036257249fc6dd127d42e6284932e9f6318b49664a35945228d2349c2231f6118062a386928947089c25141038446040a2dbc5b70c0142d61209412a15f0f74aa9460b8b66182a853c7550e9e336a84ec0850c7d42669cf828ea1030b342e9829b281e420424480012c86077a840c2cd06b2503a83bc5d32a2648aa2e6c5cd0c212e065c090f88f3303fc3cc8640a0e741cc3ab875918f141ce669875f18f93fb627e8c729ef70a8c8ac4e95a9e2109a70ac5730bdd2fc696497ff0bbd246617f81df2a3908ae8579073137608ac83b810f1fd908ae3d290bd213a24647bd83cd079242e484c90771fda3a5420b90b50b0a52dc8d690bb1c2a0a8c84080a710b2430c115853d267a360c7f7833f0f7e2f945f880d9214d41de8d69076a17b46b485d840d238524668da8fed23260f7c8da8fed0216010c04e8e95082e42d48398e15123242640318a570336064c2e2802b232a42f421983e114ca429c06c8be4a36b46d48d6d1ad022646ea8d6d1ad23773dec83991bb217210647f6840b1d2a385485783dd1b2a35b42f487050e9647241509080a39315bc6d6913ea35b02748398e951c2a46b420c8fed123242640318e4d08921054205841f216a427404b91c92e0642bca9990a72fbe131c97951c98bda17a48bb89d892330a1485c83c7123241ca73bc7cd1ced3a5674a8a8121723dec8ddd6d520e546d68dd90ba9d2b3a5403191b52131470e1538feca0ef0a9c85d4e9585b6385483b8fed00863a541e28a57215e066c0c985c505b6027416780c7087a472274ad073050a42e43098e94a0ef41dc8ddc2a720e546d68398041050a42e42b086132b1e552444750778c6242ea74ace9504fe41da8d6c3c5232b1e948395193881a427285ec001078a112250ec40924911a4e3498a1c9feb11dca9c477786521dda4cfd271133e5552227c649089d3f769d5915d2e464e524a7cfd50792475a3b2c50121791d26060802a82f305e418d474595ee2d6c9b78b128e7f1d9c6534593ae0e4cd2265c4cb103506f601a81bc844755ac2c995150e7e088c1b98fdc8b2754542c9873f0e6e088c1b9894f082e1c622c9c10f2a32362c6af82650eca357c13287490e8a011c6c58287033204248c98ff50122018c2c984bb0986533433e8e5d29e5464e023815f02124b6a60dc47d007e306a6cac56f2e0645ec2de46238e921ccc3a086231b29)) (q (ReplayFast.packedGroup 6 0x2ac494f8cee9077395c41d8f571cb2361c2058efd08323744bb59241103607447a8862b106e20a41d38ee9082a3d1473497651b62178c78e8d9b1e69396641d8f571cb2395c73d8efd082a10647a28dd12ed6490440d97651b62178c78e97891e6939ee41d840b1ead396672b8ee910763d5c28d85190832102c6e88efd2ed6396441b83c710523d441418a871cf539a672b83c510763d5c20c840b1ba23bf472cc56d2f0120ee41d8e56941315941ca483b9cb220ec3e192412eda28221d3c51b0a32014c1e483a69077043c2b3883b008e34641154e59854e3742504c40d1df920ee28d85170a2a0a8c2068e991dfa493c0fa8a090b8207347a283ef0bc620ea72ad26d2ed90b9618182e49c9f01cc26993f5031137d614c91950e8e15142a681711be939262fe848a9c63142c7184e438fde4bea71bc6c723c5300e3538ed497ff090cb8a4bfd97e2116a3f7c001013a021c04087ee97c7000404e843300c61fba5b5d0cf0da929d671b8e2305ba0d845fe8c031c4629d47218bff27ba2dac724835f17c53926711983714e9391e49592c89c870b6495a8be28907023c2414e41847a02e40d680fb030e075271bcbfd05b24e445f14e3193e212ea711c2cd1c4538ae7af8b449c472ff49c88e229c4f17949b54e2385ae0b345f14e1fa5f20c1a707c2c305b92dd65ba8a489c0f3e4c15282a720c5380e7c9907f054241c2131c2632021377e8568fe5054e41aa6ead3070915373e87890f3098e43da6e5c2dd1b8b183498d4dbf90ce522a4d0c03f20dd047e08f89a09b73047c882444f823e113a6d3c11f22f5129608f84a49b47047c7684d9f823e461a69bc11f1a6d365608f8d949b37047c7e94d91823e4b8a57fc11f15fd016608f805890cf047c4334b41823e2d02275c11f09d5275e08f89d6894f047c25342c5823e0b1240fc11f103d362e08f8f9e8d2f047c34b4d7f823e381a6b9c11f1ae5308e08f8c228697047c1a54d7d823e3afa6bcc11f238935b608f9346869b047c1a64d5f823e45da6abc11f232d08b608f822c9a9b047c8f64d41823e36e2352c11f0d49342608f91c6801f047c00745c7823e171a251c11f0945332608f8ffe97a3047c5e84cc3823e400261cc11f234d2ede08f90da975b047c8934a65823e29925bbc11f1ff92d2608f8cc8967f047c7eb4a15823e2852582c11f1fdd175608f85d48bb3047c2ec49d9823e276251fc11f147d278608f89e092d7047c4b5417f823e05fa50bc11f1e19263e08f898e941f047c5074669823e19a24ffc11f175926be08f89ae930f047c4c34993823e35b24c8c11f13fd252608f8992927f047c4c84069823e01a2496c11f12591f3e08f87ce91d7047c49f4619823e18622c4c11f0b110c2608f83088717047c1c547bb823e1eea3cfc11f0f3d1e3608f878c8f17047c3c5476f823e1dba3a5c11f0e951d1e08f87468e87047c3a145c5823e17122d0c11f0b4114d608f85348a43047c290451f823e147a445c11f1115135e08f84d6890f047c24343eb823e0faa1f0c11f07c10e8e08f83a28727047c1c942e7823e0b9a46cc11f11d5096e08f825a843b047c10e418d823e06323dbc11f142d191e0d788d88b732a9405c8b988a6f047c3db440787f249221c6c4db08390a6e203829b22fe0a1c67d8545014e0a5c1c690c3068a0d64086851d021e0a7a086c11f04fa147c08687be8537101c0538bcf22fe0a6a203c11f04be101c89386b7125614d415f8cfa880f047cbcc86470c8a14dc20385ae8a6f047c2dc97990c8a191c5e780a71b060a6c15f83530ed60872209c32716ed038e2098ea501c614dc6844735823e1cd45e78d830002252458283530d021914053948f10e23e7c8f1876a960b00040538949291e1cd45e7829b0ae245fa581c7a52239252639a8bcf06b2360a39ac11f014e097c39a824924520d640ac8949033e3ed414e47358002029c97e948f03421ae4359811f0e6a175c7204735814e097c14d845b10b21cd22f1c47d0bc52606a8891f892e3360c58444d3847a50021e1c1711e664ccc26983c28c130924b7e43c3a6660be43488f33000260ec98141578c123eba0a8c11f02a2055c0f283c292cf380c7e74717ad6e167438b48fb8cee19fc2ab48b3878a596a3fdc11f10ce39a23f7c11f0492260239bc325116518ee08f84930ff5006608f856f0d6e1ac42d5879f00323322199c33306cd178e23d822a899710fc76b4373823e0aec1c18c31070a0cec876851f058a0cfc93882d913c224ec18c8373252e10ec26044bf823e48aa223c08103390f8e47d95c886f318a4b744377affa43d21bac081010e0702183c3072b262c141938b1c860f30e45a4428d8f92224431d426f92ce2c0c59f42238d3e356a10dc081010e00aa0afc04507c606640af411f8436047c137828d04463712137c11f0436355c6bc8bb7023e086c6a68e48823f047c661811f1c4e09bc1538ec484df047c6ab8d40823f25c45db811f04de00044b8808f2a0e00040c083070076184c0c08d5f2fea362c1e38199054e383c77081491e26124c1ba43078076184c6af97f51b160f1c39b8e2b1baa55ec05e8e5505f2388c181830706eb10f4ad7426f8436357c1328287176e086c08f803b1abe0994143857b06ea0ddc1bc8d8b04de393c2238e551fc61a9c6ad83c5078e38ac089873725aa) (q (ReplayFast.packedGroup 6 0x146c28c9762801301340148093001220ec23d84752f0e3d047848e451efa1f0c91f9241074e5db476c862b1de501360148093107615a401a804d073220943e68f7c809b002441d8e4503123942014c1e5012620ec014804d08f611d472b97871aea3c24ab28f4f00be01740f5404d8052024c004804d1e823914020815f03dd013601480091076076401f81891b023cbc004883b007e06240f280bd1e960a0c73a80430ad201347718151105e1f3468c8e50809b079404e80930a2e1454bdc804d00c63c1468140bd808620ec01f8189013a002473d8f2f1dc60f7c03180910302064c0cd85c50056045c05e41d983ca00a40ec80091076394471f8dd71a9e5dc4ab2958d10d6018c70d923f02a238b20ecc009107601040c48e111b020e2479740299076024c0148dc108f607640208d9283cb079408780290759083e3b989ac83cb024c014883b03ca083c23d810f1b81083e01a883b03b2057c0c481ef881a3bca0c4c569031107960148009021e37320ecc83b0ad200a40048dcd1b8206262a1977082bf2944bb640938052002441d8417081237346d7976d107e49043e6881b24ba36344368029107611d46da8dbb1b2600a441d81f91e9e3df46a140299076115c014803b0ac60e64410886f2ee23a24153809302be3bca049c83b08ae00a404997910a2a142cbc58bb1087a10fc6f940938076158c1cc82a7104221bcbb8809302bf102472240938076158c1cc882110de5dc474485170a2a3bcc68185091a1d00a61f780290312076441d845700765dbc24081e5041e057c04984d882bf07bc7678df902be143c28b8515087e142456280b91775057e0f785170a2a335469283c9078e142c21f8d6b02be3c3a107c49310a1079628b85190a2a34742848d1682a3146c28c8a86812720ec24080290312076409781ef0a2e14540f28093000202740a8815b128626bc26e8ccb2b72144497b8493096a10f41b096052e12348c6508c41064e1232049c1ef0976124c04941ef8a36145c28a8cf30a1233aa049c4092492024c21c860503de3d1c33041ef840a083c108851519aa2d6c727843f159d024e2618205041e084428a8105086a024c3b08cd516b6393c56741e59e9e066402281ef03ca0e4ca7d41d99412361c22b4189941220ec22b80290166002433181891cae00ecbb78f09025e10743158ed90a2e14540ec83f9085a332c691878b078e1af479d41d98c563b6428d85170a2a33a465c8cf113e633ac23083c707fe24ac79d418990762824014851b0a2e082c102820f0e3e14546ce8e5919722cf4675850b175205040ec87b10f5e1e9c407818900e62ac416b9221190d396622b8a090e561c9428b8515087e10f472c850b182a348272cc5151b4237ce2f280b9159536862f28bc09b3b367433185170a2a000425a8d230a164b3a6cec5170a32145425d8d170002142c56080b91771361e1538e44941311ec41d4851854e38e226cc2a71bad115e0048f2f107615a4014800909b23b8c22b8f15092618ac77d8e891d1a11ec70892eb1e8256e42a384bb09ba065c4ff462b892610ac6744457801220ec2b484751d12115c77d8851081220844438f4089b300243158f4b09b20f2450444d9801218ac7a5803b107615a4014978126ba3bec78a84d91e82221c40d923f074e28261428d8089b3145c28a84d88c5700ec41d85690052002428b8515078e39ecbc0935d08f63bec78a8f4109b3136466543ef80123cbc1538e3e805300a41f745079cd22822014c029078a20ec2b49781007600242838efb1dc639ec23d84091e81141e2b497810076282440d8821247e21bc1d28ecb08125ddc76c43ef805200ec1e2800907de0f741ef8edd1e9635ec5049261074d0fbe1e2883b0ad25e041f7851b0a2a141621d8ce080530f1441d85692f020f44014883b07df5e1c2048ef0805320ec2b497810076002401488211e5e3bc4437977108123c8a004c83b07de00221fbc4dd0a6d0fbe2b483c50bc2146c28a840b08861054222843b1b0e5e04779847b19c1024e2d08d4d25ee125426d821c8013141c41d851b0a2e15a400480971d120fc423d883f0f9a10546f38e44801318ac2838093083220ec6c6800908f60fba004c00907df10546e043ad8226350a004c51b0a2e146428a886d1036208491f9241109a21bc1f883ef08ae141400485311b6a1bb41d683f71b5121b64898d928c57141c20c883b082a15a4bc38e891b75185602286148a0f102c41d84191b5e024c6f98507082a3bca283c5170a2a221c23d881b104248fc426886f08ae141c77681cd0c563b2c1d38d651e9e3a0a315c86d08f6221c40d884d08ae3bb43768ef107ef5414249854722b63e5a049c40b083220ec28b851501260fdc2408e9287ef20ec20c840b0c56157474680938a36145c6d7925d1036069492083f707e20fbc6ce80930b7e0a7419a833f245e3682315c4811d2e36bc6e3856f0c56105492e8dc110362084920886f07ee39646ce86ed0c7d3a5e24085170a2a3a5c749c41524ba3bcc74988209d2f15a47444e9383a65e12746c4811d1121b628b8515110e11ec4364e89aed649b475543978ad20e5a741c56900760e6440d92412ed63bc273fc43f191539ee1e380291cd349841d24e598a2e14542824e5788f612047024dd1878e0e926c3c72b0a360814108871f0a2a) (ReplayFast.packedGroup 6 0x38b209bc0d5001204dc0c48eb91c7e3c0c6ae8dff05f63a846f3953b024d062609b80d500e20f441f7818904223cec787822905063bda114c0d51d823574705800901b20932108c18907de0f4409b80d500e201341e6828304523bcc10884191e8108a61e6822908de11b2141d7e9050d08a6776821108bd06261f783d1026e0354026851b0a2e14647258e391c8a0f34141846f1bae011c65a89d5197a32fc1dc842b1e0904de06a8071026e062471f413781aa01c409b81891d7104de06a8009026e251cb6a8f28826f035409781391bce1e943e483cd0ffa3ca47058ea9120204dc0c389bf1cdd06264808286826f0fbc1e880090c92124c4a3862b08ca007409b93771cfa0f0206ac003001203546b78d611a9e0fbc6ba8de70f96208c4898db108fa35ac1148d4881ab03540a8ce3f075a01342068ef12eda062206ac3a7000601340a880d5071237b206ac3a700060544716804d10d21f2c41180d508fa057e20b8ed881ab03541d34151809a0f7c0858029013a010c00483ef00c610341059567005606040cd8419022e024c0a8803f07e24b9c719815f1ca10546026810b013a010c7028dd71bf211bc0a8409387be024a1f8c55f10d21f0ca85924108fa3bccbb68f40874f000c0268f291dba35ec72583d107de018c08580430ada3cecab38091013a00a47058181005611f408b950a850711dcbb488bc8423395466e420b87aa018c52b41518006013428d85170a321034489881b2482213422c800d022e0fc401580631d95000e0a880031e5237444178e771c7d062620c8f2e82a3013420681d90006054441588391e5e5db477841518b2a000c1d381510311000e1058003050a1182001c003079200241058d730dda115c1e2856504220a0c0a8882b10725db41428d6485070a146a9421180121aec2b882830b0e35942de86131125082e001804d04161064108420b8006115c1e385651dee5db441f88370f9a20a41058d191c95118600183c903b2360222fc04d08323c52014c0a3014a34da001c0290abe000c6e84029805220ac91f88391036281c0ec8e512eda281c7198457881a0132014c3a702a200a43d28e4b0506386a014c15100520a046a94003809a48fc001881b140e103471943ef882e0132126c2fb1d51082e6e8815104160a140268e0b1cde042cac6420b874e07646c08d4f040b0104a6d41d9883201320c4cd6f1cce0a0c7944093892656bc219863a80f711dcbb3404d8a2a145c049807b1776013428d8ceb087e02e45624093840a142420a807b0a36146428a809317722ea40c48bb1178a0fbc21e8da0812701ec026851501265e2c21f85128127081420a8093009a0764026851b0a2a05041268b3d0002082a126c04d040a1424277872b0e4a145421f843d01722b3c60a8aca840b081416d807b009a146c28a843d1752082e05c8ab0840b01ec0048205273e10ec1fc843f083a02742b98b3f092e51c42728221039e192447f8439049a082c24f88af16921da41b3420b8e4a082c28c851518ce2b0468d860128c63012126c5730e1217a42c48556840b01ec026851b0a2a2ea467780b9156200042228b3d049a102c20082050bca0a94679978b012600240a0870d1bc237fc1d2cf3f1b15093628d8515009a01ec5d480b91562000459e80090cb21c94105871f083a1c4c67986212f150816049804d1c22074c7a0407b8012081421e807b049a3a44432424d801201ec38985e1040a10f432c872b0e4a145c38f85151a42349437a88c71142369203dc205087a10ec00485170a32145403d850b0a1e5df468b8d211a4a340c12683a51ae617947a596af078e124c77143a58bca3cba126c0930bca384203dc205087e027421e843b0126002428b871f0a2a397c20e842f08560fe41d283fb19963484562824d095a01ec736927f1a4631042b8859d11723f343f78b50849b145c102851507f210f4690843b19960e94215842f085a024c72f80090cb21cac394871f049a06e422b92af1a45115e34786b90f1a12ba126c517040a10fc28a8ac50876332c049871f03fa25241268b511942513c4f88c4087ff18dc10e43ef8126002470896af08c63cbc4a38d731dc608461e38f4a840b145428d851719d6024c1028409081633a40048ce107de0ffc702846f1bf237fc23189471bda0d941088d731c150ffe28a851b19c2145c6758ce9001211f423b8f091e46118c4a383651db235cc1088f3a87df024c708847d1e81081628b85150a3633ac0df8ce90126002432c8725040a1434679850b083a57f40fe85e1167a0934bd08c870e6e30ba1d6cdf1107d0e9628b85190a2a33a41fc8d168423013401d83c70a0d0066432855100325f020f7d623071622ba0f5c5730e1217a437f8b4083cb129c4318bce8313146c28a818908762ea20ecc4d91c21062628a8b9c80530e940148d7a824f190c093845e809b01346c6809385fa0022026c009009a37046dd80931b8e35cc37687131b9a02f628b851508fa00fc2b296d6812701346e080bd1b5211f404940bd9b7601346e085190a2a11f406a881b109a5d9c6da849319f90136026800908ee00fc6da8dbb017a371c38a8d72817b00242af8415081237346d7976d2482206c1ca81d1078a0f1c6a18da91c9a124c328838b0971024e1e38e6907d9013601f84091b5e10540af8dcc8053)))) (q (q (ReplayFast.packedGroup 6 0x1c94848841504091c963928fe1082e0812141c7e705051ca61e397f4840b08147f09067054e1cb484842058e56106439b90672116081438f8585210e0a143d283c91ee50816846820508de422439b810f21161cfc39490870416066c04947298e52423a39fd08f20ce5b547b94729878e1ca2102d09120ce244c41287cd04091cde8338041211a08aca1485428e6748ec79c472d854205fc83c472b878a1ca63d290668e4b0a9c833471f8c6a32da384c03b006a01047ae46ff87ae32da37ad55504f2267a004d4b700111a5e3af91f28d2b1d7c3a88b548cc30274096417984ee05e2228c9c915d6548a19bc1ad05160cda0b2c165047a01cc22846519a8a4b22324c595091b044c24645d78e464dca2e9c5e528190dce95b8eee83b326bc6d1417f82fe5274056801b11da18c416e85d3210207642f789510ae602141c285d7194e0dca2ebc287263234da0ecc8ed0c620b742e98357053105fe31885d304be0b2c15d82bf082a175c04285ef02fe0a1c0ec83c50b7616b447387130c921c3c4ee8afb16420c1c78346498c62174c2eb80850bde097c15d817f050e076438983d3087616ec1e2840b2172105416588ed0bc25eec34a892325860a1c2ca92bf16420d947838a3316f2494461b80b926d21bec27a8cde82ff0afc31890810596175c042840b0ba617bc1ad85d3010a17bc476825f039e36ac0108649011e1c3c382869715f605fc1b282528c9302144768dad1671175e15d908111da174c98c81d922fe175c0e78dab1a6d175e15d86310bae102c2e985ef0ae64c640ec917f11da112492480632ef2077a308cc911e1632622ebc2bb263207648bf85ed057e102c2e988ed04be2ce492480631abe27620ecc2bf11da174c12f97af03b2102c9248b388b9b45bc42f905a8a6f2874224432191a2137a025c04b021e10fc16d913f20321ccc3a082db00321b04b0d404b8b020b6c21f82d7021e0b34947965d2cf258ac2e6913f020a04541428001084637f432483710096175c9c88c89164a036c0c28f47064232c44308b910a0258ec90e8ca3034e14dc93c45d780960b6c21f913f0b020b5c08782cd0b9a37f414087411e860c74190861080970b6c21f913f021e160416b85d7059a17343248dfd050a108cb158105022a17c42ca80012d9a22dc6438b23030a3d1c1908cad15e22e3c46688a51d4e069c0d78ca10a6e012a324c2db05ae175c16685f10b2a1924b668be726fe0c845b64649980e4e445f4461185d62bc22ebc2d70002598c190c43f059a043c2c082db251e173420e81152cba0a0430885d705ae59e432484ef0e761ccc3a082850b2a000416d80f11bfa108c0f481f9125a01244aa832100a6309c612965b2d611926087858105b64a3c2e6841d0c22175c14293b503d2330a321ca0f0259158e1678e36895f3824aef43898a3a08c69a8828682bf12bc0af8643082e10f42218635071218a411880f90c62103416d809d0ac62ff422186508ac718c43218417087a110c31a83890c5208c407c840d05b649dca478649013a2ff2118c63105b6029c1678c21130208c43ba4389871212be0af91e2871318c431a8417081a15d416787670d7e1b0c478838903be2602163c06526b5057e31a863708860b6c04e827f058e1b0c0af8a370022006c3df856324890b1e13f86310c6a103416d809d0cf60a6c16395a717e21a3422d42c78c6a18c43218417081a110c33d827f05360b6416d809d058e12d42b192fb24e60b6c918958909ce038c16d9223044a054409b42c78c6a18a431886370c86105c21e840d08861acc1c586c90cf609fc14d865905b20b3c16d84bb0c921efc129935b1aae12bc90781612446389411297ab058d194616d91e30052064c16d948f087a0b6c1678c210fdd192606080c5087a0b6c25d86490b0e478a324c2db013a238458282db00ca0b049ad4643888610f4baa82db23c60f6c10595af096a569cc0991e28c7718d4361405d80ba10e2315cbf3118a2aa2063d27700be521402e80c68c4341ac24091188c0b06543fd45eb84925afa2dec2ff06b21d0a27dc03d09f503ce0798765159213d456744fb92ca1f2c3d087c3109a3b9cbd684fb24b5161e93b804314ae20b443e83928acb24843dd45638322065c2e2809d1a5a031c03288f88aa309148cd95de8a8715a4b73451b814e523a28cc54f25b2492228bc94f160514568ae84ca8a0f4d4c81644d9857a0a5a253c6290439125e3f7955888db000449c445988b2177a230c2af039223da22fc2bf2c7111668bf8e188007000c3bd445780064a121f8c003285d05a6001816887df000cbed43ad800653b21d3c00328650bee00187bc8427000c109428380061cb2126c003110508a638687030439084612481fd1cbe0884721412d8ec204b202fc05f290907662f485eb0b0a35fa0c4d1b30bc642a20afc2cf0e7d0546070914b263a31fc54a94890f0221d4104944a826f33545548b9d18f2049e3a980d59296082484a40bd817a33545ce8503198102f67d48edb198d01ee7e5847d1eed016658283668013079c02c400382a2035400183d7001201362b885850d76376a001c0031c5a000c026815f0006035476981d91dc6002435d807b1d9e1924bcc86ed017a0bf46f6407b800600246d8881b109a01ec0938ded05f63a6a06ac003026e3b7406a83cd0f4a) (q (ReplayFast.packedGroup 6 0xe521f6d20b161e3c4473991fe80c32d041158061228e018c8ee801d0ada262490891c11a321f0c3e592352482208c4e1830106062f945aa83ed166d2d56115847723fe596432a9597123213148f594f722e52d06905819913a92cde1429212961f0f7c9054b0389621b0a51dce2b0129073e00d81cf1fb928d62c295529293000416d8af917d20cac606401786ca005a46fc7610cf6237a460c38305b922fe5b08b5c8e9308ac0c38fda8def0b2c53a456592361b12231c8d508fa20ba0f0ce872a524ea20dfc7010a21052e2b2808f037e324c45f874908961964000809d0296010c0408cab06ca0d6417c8cad2cfa314436880c103c200ac25c8463194228d437b93a72c011d2645f8565000202740a5804301020be451d8748917f1594040814b00860564000809d05fe07ec060802b0272230c64945658296000492542ab813a15920dfc1592562052c0af8001153a32a41ac8c51037e328436b836d029602cc0ac824930460d9464d83c3195a17943e08c1d0e9e0aac5f3868905120fc42fb8c87081a18020dfc35918a20db40a5800102b2092404e81bf30460d9464d8cad0da20f0c60e868902be32a42f2874f07e24dbc2fb8be7190e03b4914818c83d30564108414b82b208441ac8159049213bc0a598230786142c501414b83d213bc1b28cad06b231443688c9302b232ac0a588c9117e202c400850b194206dcb0088c1234250142258c9b05be2f9c51d81731292215c04392ec824305640904afb8e7213924b0c3e508910c3e010896082cf0b840b3830e92a70324104927b059123564a988d505460a9c80d4af1a63a325a575c42b08392b66318901895932d441928c40950f324c1088e2a937f4ef400f44fb8886458a238c47109f525760ac92b0803318b400c444782de111a013c015004d0b1615d82c48027004c4ae48f9826626fa41bc01311f109ee2a5827a8dff1d7441b44d981561362105c5850dfd042e085820a8c9b085487646278c4e44fa1a5c2210695155629f855489471934251482987ba20a252bd12b1af1008e0118eae94a30f446cd437f86f60dfa50ec4811f5528266ab87b6889f089c227434b842a0d2a4f9c2eb063527a61b3834305fd27566c8912a917322e455649c987161a021dec0f9096a0ef2237c9c9216211bc85149c988fa60fa4dfc4a115b201f23c0d3ab23c51c6e3c0948904121c6c43a499f81724e0c9b2944092af1d44a164951847614042f28e270e46605a4a7c4c304a25afa496c4231bfa061c41745d58a8a175493c4923859609f247cc021014e243247bc0cf1d3e4f3c3c7871d2741078606089790492078469e8d9e85ab033cbe7973b0b2a0b5443948f1819e090c3ae971f116e20342ca82d5a5420b5414348dda4424e6482e48d5a0b20a848b648d384a60632456cc4d161e0c94609427b8a76151413d912890fb1a442d882e68ccf0fec21c45fd8082234a2b4c7610bfa087202fc18f00bd00deb3f803d006d15662bc8d5a88ff4a84400833687330d4c7d143939a7e0274a47804312f2161a12cc6b30d722d220e9c21d25922edc36040d98036004443e8109105a0e4a04ac039012a0bf489e40959bfa036423f80950542454c0e98b811a66221a0e9c8871042224423d856d0c62007c1ee8d9513261bb4382870f0d3e1ad43a586670f3e012c31c809d1255025600f80d9219a02546fe840b21e2172423f90f70c6200e41cc90f305fa44f4443881b24820fcc20f8821112211ec2b4825903a6151c31c8f970c9a1bb438788810cce1a7c2ac90af217e15ec5c04399807611bc4e39241103623541cc8543078a157c456913c83a704bc17e913d08d6221c2629684807308146fe847f01b200e42b682a122a611f475588250f9a074c4b2913c83a70814150915308fa074c31882f911ba452201ccdfd0c6211fc06c803905f227a44ab90f7040a437446ec11b183605342af83c5115b00645c0403981b211fc87b90cd007208146fe913d0a8622b440d90dd2482102c87894f7098a59646e7447f882a37f206ccdfd082a37f406c840b206a40ec3189013205e23741028ff30b92028423d891310362084920889107ea271c2629031025e596423590211f2e1bb423f48dda076497441287cd12ca3fca06ccff30ae6102c8178631082a40d459f87132c46007c1c582f92a42408406c903091a3122c79f97d291971af43ba86b523dd23163a988cb22710a36146896480bb018c02e48bd88920ff421c48b999b6334c5d093dd19ad224e2fc80cf244a4f9c15a48518b0a2142441c6a7072d21be764832c90db1e7c99e8867039e0afc6f2818c90d702f45528cc11d3a31ca431c5bb1e79217e261801e883742ec0708b8e803f217c6fd810f21ea007c20d8417166e081242fc41921ea40cc6fd82a102fe45422d4c9990dca1b842d44407880e1122428c3d7296d078e0f181ed031920fe0208f7090771514bf1446388c628ea41cce5f25d9121e3a584871bb520de3ac87531a5d20be7038e029057219c6b641fd9e3207f2414c74b1bb51fae959852a8f7b4cb49b947b1ae5a2f9a3d3c08f25851e6616e828108b91e364e88969270209ba3bdd07b20da0a8c85940bf817e029c0518dca8eeb35143a54765a462493c486473f86860d9a39bd235034a1faca46472d80a21dc2395c2450f311c9646e88d6840b) (ReplayFast.packedGroup 6 0x6c032912b039626ba188c66106ca19842828c6111d6171c6498ab9013a343c36886d5102a203c4248899062206dc68186f71d220dacaf18e8107ce4e0c670436b8dc23f7a188c5c70a0a3184687866106222ae464988eb0da21b54406880129aa0b7c407889903ea0daa188c50518c2343c36885c719262ae436a880d10020cf4144831111d628342f28a750b2e33848ae930314750dae268865905fd0c462e38c93157214146308d0f0daa203440088150f2e20443f986d10cc223ac3ae824306d609240ac895d0fb2608c6608c3519fa5c6c0b5868919c20eb42f885f914ea03b42e9833d04260a244a986011fba09941888537081a2a1a2e9c15904921b441218209034e4fcc0c680b31cbe13bc2e947d9a66605c416f955929aa01c4a4046f78cb21342330c5050b8e0d9c2e38c9311d614146308ab9176206b43ae809d0cf6144c84a970709de338433097370bc215a43ec860f14e9198638286608a0b171c37b850506b6343a282cab9192623ac2f285970a091bde6608ab90b8e324c475875d06b22ec406a971b09de33849cf835b01c5171e37b835f0b8e2ec453188eb06c24f8468745c791d6171c531c35f14c62ae41b08abb157d171e165942b14e9007600e85c6968f351c36089b70ad24c1a55dc95111d52836a318ab891d7342c4758a0d06c2344a4cdc99b141b2d545d987f515761c6c685499b9a222d545d987f5157602e411b8a0d1a262d1c1b08c950eb25c7c40a887b0f6a1e5c685899b2882341467186dd16f213bc7429471034e070c10d81d5027a4bea5bccd0b0fea2aec5aa8bb3046e4d625a3cd13168e3444685836127e232525b0c5b13035266e685887b16aa266c5d94b559a164e441af8c9492af086c0ce48eba72232523fac2d7192a4e4468542d58b761fd2078c6350b2a32540788a990002388c58e85f9235a324a078c635192a1654649824501e210ec9c08c8081e3255c58e863501e211246498c950b2a0a1416a8b8b049205640d092fb2d7e12d461c83592f9e146453a42d5850a18d40788449192632540e682d514ea153c0bf871b19324e14224860f09de5bb49cf88eb107625c216ac2d51925255e31a8c73192a324c3ad89571e2e02e45c549578c6a32542ca836519324294452887b12ae324a263c8f3118507860f093c3098e502a5a0cf9d1ed12cde5ef93eb17e5275e2f187a52e9a447a4a3c57b1ab522a65c38ba328162e6a3d1c06318451b6685e91d31bb915968ce84488a971b6c36c8fde82a302f409b8151024a2e1a234c16d02750eaea9692c313fd01e647f859a809b1da42b2403f9ef64702002c03f0f4605140058005090210143e6813d1bce013403c854b17ca41a42408469090a124c44291230756441a2a5c7cd1bce152c3d1800508ee00fc20282f921c5152e03c804d0f9a379c01f87a3028a045c00584052b12251c24282f921d2437c2af83ab878e0eaa28dc19b10ce086a03cc7a3000a00fc20284810f9a379c03c447d8212146a1d5c579075648fc40d97f8809b1f346f3803f0f46051408b800b000a11dc240847d080a1e2431a8285166e013403cd0e505f24462026c04d17ca44447c78655142a51ac03c404d809a1c7c45485450a8e152c4eb91012afa3e2259bc285078a16cc2dd80791f1e3e247c295210a12600223ec47d0009006600c86350b5a16ec222809d115e17a447d4331a4660cc2519c40d08711c6e280871a933708e427a933088db29d42369159019e6114467cc93168a0cac686446d957a293c1958a988423494418380011466233c038846d13361d7c7908b7902b208444d2c4ef2639266e18380011466233c0388215186e325c2a882cf14e911b618380011466233c03880b308da12bc64b48cf860e00045198215186e0b3c53a88cf192e1d5c122899b16f202e4a0a879510f24b1a4cdc215186e0c1c0ac824908865afa467c46d060e00045198245119e26949d8881510f602cc05c8b7902b208442779356919f0c1c0008a3306ca2de405c846d842a30dc3af8307000228cc1678ec714e9085610a939124a108561838001146649442368b7927ba269410a83070002553a236c613060e11b41839251000228cc59b8215842a10ec6408eb101720d945c54215860e00045199251048a2cdc64b87551336568cb5b887510f217dc3d7879519020d945bc82150972233c28486dd07f213942499248919f5bb49c24215992e02e42578071119e085474281a12dda04f491e48cf992e073405c8e95095e082403896bf258604f474296ed119d2cde4d28b3724a21794183800130c228ca59bc9a50bca325c1838001146617dc64092512e7621e4450861b0b3a10ec4cd4b0f961e2abc16b8b36961f2c3c59bc181166d2c3e66a82d919b25cec43f8817161d2cde66a8b3527e231fa587d67318fe0b2ca158bf6939f02740c9819b010e02043a381c1139e261a559c5f70eb62172515cad3156629e45348665151d285624997732a05270e26181888dcb1b843728e4690d35624515456d80c20fb63be82a7203d0f863b4975680c30184892422b831a0f8486c4061a4162c3c5108061030206640cd822b1a3205243e591ff10460fb41429213078e4774a9984930a8e56bc2198a1487db0104510839480c3482c0308b0f02265de4115804114420a1490988690f96208c1f691dd078e))) (q (ReplayFast.packedGroup 6 0x2f82270c2d706ca13841ac824b059a091a270c2cd00020b5c29c82db263a138229cc36505ae0d6412544e1964a5824577448d85ae000416d931d059a193c592424b80020b6c5ab8b5b16462c4c166970515ed091e000836505b6091c5af84fd11d5091e000836505ae091c5778b2926de0d6458642478002091c3dc8539087e2bca06fc0df021e025206fc2cd01be043c16b88ed02260004bf38445087e0d9420e850b00320d640fc8299052e2ccc31e854d004240f4718921f1ce2410206fc8ed059a0414125800105b6007c1b283591862117c14c8297130211142a6802103f2130c30f83f70716123484980de871b13841c6425dacc61b94112401784ba005c3f842619e86025200bc67b1e8e1d2c000854b04c2005c17f425d8df619ec12e8f470a961d2a37dc7610cf600042228a368dcb2294453887b102e568c9cd8c788dc333bc2f28cf28d772fb42f28be88d6f322495a8cf68d635d5414346ab96b64e44594463d85fe077c6de863c8d47000416d8b2f18f22fcc6688cb929361a8a344c0011e8617947b0467385124062334c5e51c49194633d8dd48c9f2bbc594936f1619191684f985717c1190600082db303a32c47858ca28b8f16042c1823f0e89160e3dc87bc8b0332b45f3936f18a114fe3d88c86894317dc2fc8bfa87ef0fdc23543cfaa1e411415392ac877f235c39288da876f0b5c2e3438783ea2bfa184d2bb13910c1e2c1858113b25c0a177c54f2ca5080673e827c83d70a4474581df04160682085c11307aa018c96d9485073601c400f810b082a07ac17f89c30402456418388cf165a0eec21e88eb079e49ba100c3d51c9a0d841a9808505b20e143a185ef30321e7a0f5c10b02260f540318e4d013a07ac10082d9115d080608585731c9a0f540318113013a07ac3408d7d06121daa085c10b02260f5403192db077e10ac20e843d0866521472683b707820bbc10082ff12fa195424f84a108d6137426d8e53031a08741c382528403044c1ea83bf087a10cc0858201059649dc236d0ef20310806277801f25b601c429f896908da080229fc17d24b2581c23584dd1ca6234a100c9d114920804228446da2b21964277801f25f22744292887511321c549c88eef134d0bbe03183d50226042c93b83bf076e0f0400f807113360bbc29f8e1f08d914fe38a8353179e1942177c06307aa044c726810b077e0edc1e084ef0856007ca42809d05fe190429f86550c9e0bbc2558a0f060e087c1af93488c83044c1ea899b003e018ca42839b25b601c413f86452aaa572a1dbc4ef003e49dc03192db290a0e6c038853b0a8a151c1db86411f76266c32283530ca30a7480c4645a2b2233c59683cf15e11906340870b0e02308a1dfc11307aa49dc085806308920efc2a298272031170e2e183668c3f26cc3a341ef967e15cc0f745d985fe0d4ca8e45af8102063c0ca80450332000413f82dd0892000404e80ed0ff645722b8c761168d0d3631b876a85cf25f42e341d3857e0d3200cc1d30c6a16bc2b881d30c6a0a04370820b0b2a00641739555003e11144e8896914921d6c21d826f1ac6034437d84ef270e1a22173c43b0b2a1b840e986350ae21f641e282850416111432c91590bb20b9c17e91568bb345642ec889f114a229c45a887b102e568c46e8c9b19561a14a8d86aa8bb345642ec85f70a0a5b3430f875d195517662ec8c8719165cd454b45d9a72233c419586ba8b5f19a43e7457186c20b2c0e986350ae216bc1c285d88b5f10ec1b085ae8c0f54843408645095516be31a81d30b5d0b9e5ab8b5d169e1a14926425b8eb617e430f97d52d99074e31a82fd05ce082c14280190b761f644d187e90cf6074c320809d05021124303851504b60d7c372851101c60a8c8b241d38c8202745d6820b0b561adc3588faf03a5190617e82e70b560a1400c810f176e24b2279cb2912a22b6a173c6e10b76194417382d70b2a0b34279867b0c822ca448a8aef26de2c346a2804b04b5190633d82470c82279c57e4641848e10fc4a944f3964a19ec95a8b5e85cf027432885ab0b761ac4370820b0ae2196422482e70e5619045af8a5515f2132c38d8ae506aa2c5414584f316a61b9474046418b761944224872b0ae21ac42d5809d05ce1b842ca867314b2291c2fc8641114a21eca448a450f8245641aa936f14951f062ca86e10e56279c52346738ca216ec22486730e5716ac35886b70416153c30781d28ce715c435885ab013a0b9c37086590b2a545ca158afd12a219cc56b835515d90b9e48882e68ce74294368889d11321342328c5bb0dc216545ab865105ae0b2c529844915ee19cc589835506ae2b8c3958b5a8ce71f049b793f716a22d6c9ff8ae28ca316ec3708b57123a16ac14286b1041615c42ca8b230ce60b340258af704b61b2432894a1162519ce5ab8b230eba247452988f12e3e2bdc4098673114242945ad49538ea6488440988a1116e48e42fb8af28fb3082c00f472b8e562dac591472b85964f8457b471f8bf2033c39546f781da4bd2370c28504160b42339c67308c20b9a35dcb3d0a0a2d62105c3dd041517662ec86808cc31a1c3428c2c8a0b17dc282420b8e3e160c3308635041635da344c5f7252a4eb2330c6bb0ae2548431a83dd0cd1174e4d781530395165e5c68c788a0b1d5430f43ada21a2c84097818886d7) (q (ReplayFast.packedGroup 6 0xa24222804100020b5cb31802523ce0b34ad19391052e21cc62680ad10024f044448c76816f0d6c012401781be0454476802504be19ec09684ef016e005cb3486830b2a00041ad8d511e8e00bc144804105ae598c16d81e1046a10fc30c931f2b9a096c2fb8e23189e320c58d8b8924ae321211ac8ed04be19ec09684ef1e8e00bc30c8a0283c30a2412f80410002598c01293911e8608d49cc880d0c3220049e08ac8822b009400b801e82270b6c11f8ca8821f0004b3195a310f222849c88beb0b3a141429c40df81be043c04a81130bc20b34222804100020b5cb31802505b6045412381e10496427cab789848497479c2ce8caa848f00049c891e7047e1ee4abc423f80020b6c11f411581be043c04a81130bc2010400082d72cc60b6c08a9391020a08fe694832b16ad045606f810f012a044c16682d7004a010400082db022a07864a48b91195232bc592835b2956314c439847f01b6048e21f8c88822b037c2f082cd0082000416b9663004a186c452889b10f64a84ad18be706b63144b5c843f190d044e01285e1059a1114020800105ae598c7a38017005e1d8433d80b70f5226dc2ca8113022a186c452825d10f6568c21f892e822b1e742b44113a7223d0c082d69d0c35037e087802501be005c80c40df81be0b34087844500820b5c04a843f0002598c08982db13a225a442a845104de1e34580875b258e165470b8f3710e5037e166810f088a0b5c0128f470082044c000835b005e10fc1dd809501be385c839898523ce08949c892c7189a31c443980db08fd00be37c802e81bf000481e857e8177301c6778ca9191e4a8c1bf40b7804a005cbe9402585ae0092025d859291221d43d7850126fa0a9493e4025888a043c06f82db009634ac02080012cc632a421f8cef2762203495080250512323c0824025816e13bc02080012cc6009406f804b05b634ac5e08ca92762205440581e11a4220344008b57022602ec63494cf020b0b3460340bba73a102c923892c816f01040009663004a037c02582db1a562f04654843f19a233bc9d8881510160784690880f11321f6c4248a2f281a115436487230d9a1b2c08280b3016e02ec08a82a905123cc413041158ad64a043e1924111020fd41cf8424820b503436687232762203c44c8455102a202c0f088490f6a1d4c156957503ba15ac01e9281041206ac933404b887e111402080df004a0004b318113020a2e3c6568c79190e2714591874f0bee187445288a710920b341238be70a7e036ca1293e32a1209941f3839b19360c8c60e8e3d07de32ac0d78ca1273a0a1c20a804b0eea53e2082c2cd0b05037e012804101be4e440009663087e04144a8985719190416c2b8b8881bf0b6c43080250082044c082811501be51f495a8f2b10e62e4495088410c8210fc64482cd17d2251464793e307ce0a241cd939d082a105c9da410585b608fa012c041059a00940828122847f08fc95a844519b108fe16d844518f5048e16d8861022a037c95a947d17221aec43988750a0210fc95087af1912323c15295e50fe9045616d93911961041616d802510c20b342f080410002044c08285e5022a13cc35d947d087e17e44398c8d235a4a844208c8f27c61654144839b021e385a08ad391004904162f28445004a010463f80bd2639009622281230ce2048c16d843f00820b3401286e10bca2f146058cad2736205442483672a12576c68e40258d12048c16d843f088a0b3402080012cc61b842f285f7178a302c5ad8cad188e009408281150a66058c00f8649102a3a9c0d3898e82470b6c21f8445059a01046038d2b178233bc6548cd11d0e199440a880d18d2212495094252a12323c1f38d1b05120a94aed94a30d1234849ce9247082e00e206fc00105b62b945ab93db1649010608982db01be0d9416b80410bc21114476843f06b208fc6ca82cd0246091c7a18c0718d233441dd828b0701048e1b282d705b610fc1ac82cd0246218412582410a5621cc43c92a111424e445f483391961092e020843f0bc20b5c091824127221912123c0010b8d08fe166812306ca0b6c02080850bde3a4416b835909c210fc2f082470b0208fc2c19221180e31a4b648d20848f091c020810f082a23b47594247859a048c1b282db008202142f78e910bc20b5c32793911451048e020836506b2178416b824b048e1232020c2d706ca0104091835900020b6c355824b0bca4e44592412382460d64020810f05ae0d9416d843f083a0f9c16684e10a461604370823f2442205442494251bc61794603452384824e4429586bb10e621e4950884111420ce4977412383f2044c08780410246287c15387e889c321842c087530eba34aa091c10516ee13bc1ac82d70002037c1b282db088a12ec0be82cd09c21604430812289c34c743444123824610fc16d85810a4621cc43c92a111421aec19cc8cd18a62334b5c86b6824710fc16d868928fa4c7443986bb18ae2564646404181be13841b283590c3e0b5c16682db0b020c9411f82db0dca301c6958c6927620a2c368880d101e485c40087db280a0ce41548123008235a2372c43f0b0516062c08ca88c9f090416d8e23213e23aa30fd39106ca138412082cd05ae0b6c30f8bed213e32c230fc35909c2090416682d705b6187c62986d1144a23aa30fc2410b9617dc2fc8539887e) (ReplayFast.packedGroup 6 0xbea0e4c017027e035416e413f827e0a1409f883b00b20abc06681c903fe479a106d2e5079d07fe1388171260224c44f98741053a52b20e4c05904e204fc16692f901aa006c84195010ac904fe02c8271050e01641388175055e03340e481ff059a0abc0e4813f24ed07fe10d91e6819b0724106805925f209c406a82cd019a289c0ff83651c4a0d6412692b50f0a19a4c2b8c70849b289c839919d073614ac9c8919f10ee2c64c058c7483ff0b3406a824d06b607fa126d073144e14ac9c8822510ea21e454a8b19189a1ebc3ca8e40819b01641388171260227cc3a0813f246e033414e883b050d07fe112878512a23892066c05926021d0409f893101aa0b3497c801b019a22f209fc05904e205d406a93010e820b3497c808703fe086c42b88bc81ab035409f82cf041b4e445ef413f81aa0b3c5f940d5827e41cc02c80d502e20b6c067820d0486093403893b32449093609f9073019e0b6c06a805902e208344a5955927222e72106d07318f2091429588790f2a03fc07e80712ab226d209fc2db152a4e4455440d5859e261406a939123cd03568f3907318fa035463a868516320b6c54a8371019e10f47928783295631c40d3844b10e617fc42e824d07ce133c364969081ab10f406a813f00b24be44c2955504ca2cac75d87e510f6228c8f3413f80b2035497c898505b631f421e813f23cd035602c92f905b6035463e8bdf18f210f409fca952aaa09946388ebb0fca21ecaef40d580b20b6c06a869b0c6e18a410e843d077627c436e8127817a03de9c8813681ab55540be81590c1103369d583c10b1a4eea02cc0cd00b2049c07b8b01000225dc02c907301a903de066805901ee049e1b2926881ef0cac50c40cd80b2262c066926901ee140c10840f793162c04000897700b203340939268819b016458082b31602000404e80cd2452125a066c0b31602056402c8753000225dc064894100e203da02cc2d717be04fc066898b00b2075e5c3895118f101660668b0100b2052a066c365019904fe1678c7a819b2e1c580800112ee097c16b8bdf18fa305c4d88c29136a0b3c63d82ad041a31c450c95df095e033443a88790f5e1e5407e8209019600d43968211027e13fc0eb420d98f62c0400089771d6231e2066cb8704be1a1c4d895df095e21dc43a88790fe61ebc3ca80fd0412083406580cd006a0c4c3b882e1023631340eb939f2dd50ab650c8b01000231f44bb82ad09de2e1c294887510f21ebc3ca923d160200044bb85fb136230a41088c63028604fc06580cd0ee10166580800112ee091463e898b05ae2f7c02c831f18ed01660ac8001013a142cafe8359059e02cc914805918f63ac40768c7085af31f4580800112ee033c19c814b06ca0c8c3ab898b1602056428595fd05ae13f41084339960200044bb80cf18fa2e1c156907314325244195c4ff04210c8e63b8b01000225dc63e814b048a0d944c5831f8d9e5a3410842d7960209240ac8447000225dc122809d01660314060890300e2550a159c1e9134a2862156c9b50172104a154c5730c621c4c244970306650a36138918084c3056441c425f846e090c5c3425d84861b549c9928684b73ef41e691d4849705642f54247819e03445f7423f941634c40c6423587b2087424c87a284270bfc78c836683c3046c9aa852f1ea5048e67f90d6822b0b3c73c41139eca3e641508f808077044c01d90e907ba4392089c03b21d218b40898d9521c9044e01d90e900322f9408986ed007643a420a90e708f610647f8888710422244335869f21ca0f744c94113807618b4874403b883200ec20a90e70dda43747f8871317ca1a9c23d8eeb110d00ee01d8be5082a044c23d90e68227044c3188f9700762f942ae8415081610640bf90e721c23fc48658eab0b92206c9208d9729ee1dfc871411385fe00ee2b9863121ba1054205841921ce43847f8855f0076044c1e283950c7e206c41290cb24821e24a7b89c7098a438ca799065022a437c47a8f7f07be439208ac3d121c9044e00b86310892107c20590e1082a439c2b986310c7e432c9c592411036464c17e9064821f0bf436140df8ad60a3205dc1ad042502de9658f4c8083130400f40258522362a00bc44505ae0b6c00b8785002e009406f8289088a0b5c02082cd087e1a8a020c017004a037c14484450082000416b9663016e0b3459b40b7ab4621cc95093eb191e10fc6384017804a005c06f8289088a010400082d72cc602dc16680bb2b464fac38b887317d64a846478e7e8177000416d81150bf202ec6558b232a361674622889f113622d4950801f2ae60acc2608feb183902ee16d837f101a4e240f040b7804a005c06f82890082000416b966305b602dc166843f017502de012801705ae000416d93eb195e2c94a8d947d059a21cc95082d705b600949f580df05122fa46478122804b005c16b804100020b6c0128113016e4e446578c5317222c940d6963311d50096166802501be005c144804100020b5cb3182352b46043c439830125421144647843f04dd08d60009663022a17e411a8cab188a226c950843f191e321a11ac75d116e48842ce880d03c34a8421f855a822b30245f3831f15ed043e012801701be0a24020800105ae598c08795a310e64a842fc825b2d6e0ad415980d701164e447c887d2804b037c05b92d9002e))))) (q (q (q (ReplayFast.packedGroup 6 0x23ac1568b9f028213fc1208a8110ea1ebc9938380855b0d7c475836519b213f498e8c7a800300041af8784800333440008aab11d62e7c3c2836106a633641568c5c871b1da425a86ac87030d4c62e437f86c233621a5cfe7206a061c7b543398a065792195c6310b350c8e00c8286863f1d844dc812d0a965d5c2d08a2286270e1451b42fb8c5e5bb216bc6db0dce0d9a084cccf163d00a60848029291d0b4e9ce90b51cb651ba166cb8f14ce2f041218104847f0c04bdb4239813a017c16b420f83261fba080c3df003d035e221804e818f09fc34f804f078a16d40af83df07aa1b0c06382fd006d031e318824f1ab638ba027c0910202066431a80c701ae066c3188e2903260b6c04e82cf0e8e013c0ef4107a1d240a41539190820318c431a80c71c5e035e1668239020e035c063820f01220b6404082cf047e18f416d809d0c62017c0ca8867042204041e742cd818e2b6411cc0d7018e18c411c856d0c62031c0488199047220bc10786a70c62035c31a97c50c26120492e8a1d1042207444887730cb619b211cc0910332035c167823f0c79041e04880d70c6a1b0c0cc82e1018e09fc0838eb50599041e04880d70c6a1b0c0cd8193087a0b6c16788671842278206bc2fd0c6a041c0638eb505c21a7c16d809d01220b3c11c804f0c62184c06b89ef2dba169493a888c820f041c11c404f986219340c9819b0a36201425f87470c960e2c29e804e84730244169819904710b4e0638ad8847318d4048808701020b64063820f05b602743188eb505a603548b5980f0c6e08d438186030472261a169c0c704fe18d417082cc847318c406a916b301e18dc219853525121a02083c2cf05fa0be404882db013a193408381930336146c25f8747027614f411c41078c6a0b3c61882d9041e035411f82fd01ae08444f79803301e01fc1ff40d7818e024416d809d0c62035c08382f905fa20bc6ef8193033620146df88670716021c1679827139e0a5c4f0853d174a08e61ad9520820f035c11f80c70c6208e4083882e8473031c04882db013a18c40cc805f032a054c10d814990ce406206bc23f018e09fc31a820f01220604318813d01ae0a9c0a48e29020e0be48c8811b2dba0b4ca85414984fe18c406b82a7054200f409e823f041e184c2b0814900c21a9c60180df0af644ec48c912c8293083c13f863501ae08fc04882f905a654e206bc23f018e09fc31a820f01220604318861312fe34643e2877301ae402c1df82392012066c4d68149200a024c8034239827a403c48c86a701be401a06bc6310c6a031c4bf820f007a08fc0488613047215ec60180d705f2418482a83ed05c7064c0cd834b067e13640c640d7827a035c17f42398c6218d4063823f012238a411c834b067e13644c39050847318c431a80c712fe083c68c87c90ffa1f2c3d087c3034a00f409e809103020bfc06b9029023610141818d35131221bc17140d79a321f143b987c90ffa1f2c3d087c3034a48d40c086130af6167c35480d7204e066c4d681492046024c81240d7807a046c20283030fa2022c171832d01ae11fc406823885a718c4b6e803d03020b6c1538d190f961f243e287a10ffa1dcc17d919105a6451217dc2a7030218c430982fb2282066c4d68149226a024c89d42fb854e00f40c0863105b6184c6a582d32312066c1e3814922f2024c8c142d3880a0c0c05c832d26562a0a11fc0c704fe18d4107809105b60274318807102e2081c9dd9555029e4c4434c873102ea27cc17b82f9047e136416980d5059e125c28d95e11aaa14f44bd84ef22063b942898a75231615441d442d385a60ad61288df4847f18c413f8091018e135480c40c7847e09fc31a809105b6027431880c727764c442068c4905f215d2063c2d9047e0b6c06380430c6a083c15a948f135200a4054843d0c6e057c06a82db24621efc318841705f60c4c4448703132227bc1089801209a47c47ca82a308e64582189c15f082e0bec1b3939d1cfa038c27d8f9485f7062410842b58122036402182db105a0b3c21e824905b6027491487ba847f010c16d924f014e10f411f420f841e010c16d882d01220204167843d26b60ad2107c20f059e10f404882db139e007a170c091302610f4ad384b52b5d0ad64c3801e847f02440ac82db013a25e416789ce841f18c46fe409185b6083c06380910c62384c16d820f00be0244167827f05b249dc03882970986007c4f982b4841f024416d82cf04fe0b6431a92770c62184c0388587047e035415a955509825b7475a9019304e1514a9689ef22064a0415387c523a2083c90342b5a2b2114452489d1019e3fec3c78795254221e440994990aa214ac38e8697056a0d6c1458c54847f217c048c15f05b618d43b3869f059e0b6493b82fb05c2603c031977b046a024449a84cb2caa494cad7857709363ad431896dd05b6184c714823f0b3e118ca95888c85f70b6c31a82cf05b24b6c93b863121563b34b1b84cb18424064bf389e114161072170c4bb05b618d43b392db24ee0274347975705c225cc0168d8b0c6a09fc166c631059a38a2170c63130020e34314838a85af011430242cd8c62184c4aa8729077d041e167863c818f031c0ac805f020e523a159c2bb1c310ab60d685030ea202e49bd42398472488212fc6d11251093600b8a9483ff0dc406d96b90fc6) (q (ReplayFast.packedGroup 6 0x5c04e80788ae302742b8454b813a152a3f1c01712c10c3e04e830e8457027411547db802e28aa2dcc0170b711f6604e88fa8faf005c46047d1802e28f2037c09d00dd0aae00b82aa8bab02742ea4569813a15a23e2c09d10f90e4e00b8392869f02741a747c1813a232a1ccc01707311efe00b88bc8837005c20d47bd802e577208ec09d023907f604e81fc8b5302742d447bb802e21aa3bac09d0ee90ea600b83a88ecb005c3b24799802e1e6229bc0170a6d101e00b84068f73005ca8b40f3802e03ca2c3c0170b0d190e04e8642858f005c163459b802e166a02fc01700bd1ec600b8b74826f005c09b47a3802e383a289c0170a25079604e81e48f3b0274724412d813a04b2199c09d06650f8e04e83e28f1b027478c4375813a0dd22dbc09d0b6d182e04e860a8f13005c5ea41c1813a07023c2c01726051e0e00b918a8f03005c530477f802e34da3bec01729091dce04e8d448ecf005c4714763813a3a2a3a2c09d1f7d1cb600b89948e57005c49c4729802e349a392c01718751c8e04e8f588e43005c59c471d813a35fa385c01722b11c0600b90bc8df7005c52b46f9813a3192379c0171b651b9e04e89f48dcb027489446e3813a3c12370c09d1abd1b6e04e92908d9f02744a146cd802e2ada365c09d24fd1aee00b92308d27005c34946b7802e474a358c09d1cb91ab600b89b48d53027437146a3802e4b3a34dc0170f7d1a6604e89328d2f027451f4603813a180a344c09d13ed19c600b8a408cdf02744dc4633813a18ca336c09d127d19ae00b89a888b7027422d40e1802e038214fc017053d19a604e892a8ccb027449342ed802e0bb2201c09d0805196e04e892483ef005c0fb41c7813a071a328c09d1241193e04e891e8c97027448d4649813a245a322c09d121d190604e89088c5f005c52f462d802e2922315c09d11fd187e00b882c8c33005ca7443a3813a0e8a304c09d11b1181604e88e68bf7005c92745eb813a23922e3c09d11c10b7600b82dc8893005c2244253802e094a2dac017149d169600b8a548b3f005c5374597802e242a015c09d0055163600b8a8e8b07005c5484581802e2a322bfc0171525155e04e85568aef005c52d4565802e29ea2b1c01714e1158600b8a768abf005c55a455b802e2ac22a8c017152d14fe00b8a588a73005c5664533802e2aba291c01714fd148600b8aa68a37005c5394505802e2aa227dc017158113e600b8abe89ef005c55e44f3802e2a62270c0171515135600b8aca899f005c54f44cb802e2a0a25fc017155912be00b8ab8892f005c529448d802e2a22244c01715a911ce00b8a7c88ab005c5344451802e2972223c0171489111600b8a6a887f005c5334425802e2b42209c01715090ffe00b8ad287b3005c53c43c7802e29321e0c01715350e7e00b8a9c872b005c550436d802e29b2184c017159d0b8600b8ac285b7005c55142b7802e2b1a156c0171589027600b809c807f00fc87e40bb86da02ea04cc099048f325c98e8d0c846317940454151802e4612045c0410001016e181805b011503de170878081ab1df41f6866e80cf105c22186310c6a0104033928b10b2013c9118635009e10f435840678c5201043b1843d059e0b6c114870301aa0d7406081f103ce0a5c03380d701ed019e2908067094903de31a86312445035638182db0ec61efc4c8815f009e0b6c3df80410ec60b3c31a8fcd09721a6c11840c782e2035caac4041887a0ab406380f706f6035416d80411552049427e8aa480830b3c07b837b018e035415686ed02a21d4c123969517fe02cc1ac86370c6218d406380f706f6035415686ed02a201c415b86350c620a1c0208dfd0c520acc6189312856f3dbc1438dfd06b23862156c2ad059e031c07b837b20e6035416d82b7173a2aa405c862a856f03dc063837b01aa4faa156c365018e03dc1bd80d50c6a336c66a82ad242a05641248811009e1f5c0ce87f3050e30ac0b0826529810ab666d8b0f1669054616d815081ef0b6c07b82d9152a31e40638c7d18fe03543908c72824f091463c40f785b20b3c5ef82db152a033c0638c7d18f2091421e8c712bbe21cc43c92a10f2a5ae407e8c4d06ba26d2063c2ad072a0b6416d81270c6a184c4ef80f70cfa1d9c2db853502be0e5416780c7050e0adc1ac8159049207a40d086c70a160c2215bc0f70cb20ab41ca82d905b6456415b8109272233544628cca856f18d43b3843d0c26277c06382872eaa03dc33e85b702be1a7c748891b106a22ec1cf41098212332c15b8cc0873f18d43188613084638a44aa82fd0b4a014c7ad892d25c10ade27b8cd481ef18d43b386bf0d1a1b0c51b8395055a03dc06b81590492158a07bc2d905b603dc27786350c62194405e42ad872a0b6463c8c7f1fda0b6c16c8a95048a0ab431a843d18e217fc0678c7f282621cc43c92a10f2a0adcacf9286872b0b641b28395073e31cc63b8597170e06bc15682db05b22a5406783650de62e1a1cfc365072a0e7c5ce8b9913ca2e6a1cfc2db055a0f04067839e87832a949958aa8873f0e541cf81af0172191c7b184f919810e7e665967126390e563188767070319ec3d942ad8c260b641678bdf17e64c7400082cf055a2fdc1b28b6706ff13fc53a42ad80020b3c27e8a748003334447582ad173e00049958c7a80033344000837f1662) (ReplayFast.packedGroup 6 0x71203cc63100f24eac16082c30b3501e60e786312e0601e2011c1cf0c621dac7cb970302fe008c0ea87390e821a74164817501ca0c1a0eac63116924c640424023839e05fc20c840b0c625c0c7cb876b051a09fc14087850e5a1e8c16092d30d3a1e7c10e80230dd60d241a181d505fd0c1e31897031f2e0234143856f2f5e188c5a48799121a1a741108ea3059b031473041d589f61d8c3b741cf8e0a1c3c0ea863106c20d6c16e80ed0c1e10ec2cd81cf18450ade2f0862d13a21ec4a1f826e835f06bc27a966083ab0a34318836106b60d94166879d01c2075415b8ca3099e32a46298b9109ea1b7a15bc6310c1a4e44910881510f60a3431882b717810386070832a83ab0d841b282cd0f3a0a340ea830707e215445c48c85081f13d49c243f1851a17842fb8eff26d50c1e2f08cab171e321c1cf87550bee0344a0141d5851a17843ae9399102a203440987b5100222849c894c906ca0d6c5d48c5f0ab633ac0d680b92342075416f813d2ded0b361b083650b2a17a438985ed07e2152431882dd060e155cb06828d081e173c2d486310c1a488440a887b051a178415b8bc7059a577c22a42b78c2a0adc70684d48c2b02e44a580d119da191c677460d8eb21d7c69445cf994632bc2678c891952327460f8a311721103e1b083650b2a16a42f485ed0c620d8416e83070aae58342ca836506b6178430d8105114a21ecad18b8f190e314464d8c1d073e03440b580ba87e318c41b082dd0bda17a418385572c1a16541b285e10e3a17c42d483f101164dccb7243f18bc20fc420745a98c62178407090bb0599103e318840f2722133c6448c9d108e307a207cc4319de13544228d1a87e34dccab0839f190e326cb808c1c851b103c20a86310bc2102c1f887130bd217b444490b92a3e0d842a4821f04420b741468dc513ba17c43d193190f4e1c2c573801e87e3103c20c840b082a18c41f881e91d224ebc2f78e150b5212f404243f1882a103c205843b273a0d9c1c182cb0c625c0c7cb83c50b9e15cc042931907be0994ad587390d9216a425e86c705ee4bac9ea83f10f4a47d21f8c6310bc229d44758371200617e43ef8c0107e2036c33045cf8c623e5c20596ff2b5515262dd8744881f1524140840f0a9218c44c985cf06c2369a2e7c4150a9215bc31883070cb6264c3918f97262e56aa2a4c60d06c210543188f970a92173c2e895aa8a9318c4b81860d059617bc432851b0a9212e4042460d8c620b7402282872756101a20dd53922250cae85d832b0835066e047819a8bab1c0431892b326b24c7443a87af0baa18c405c938526fa32bc1a98c6e8bab18c4212895109110e2614f83888b2f209c3c24549808a572431882dd104e0f8414393ab0559080e3188001214e5c0c2f0847100f217e4132861d0fbe3be445282030a0a21ec3f544fb832e0e0c0f68252889b0c0419692750ffd0fbe129818c84b3007c5a087a5007643fc88c844d2189067e350857913f501e60229553050d01762a787b880af18c43c240458c620fbcb8182851f2e096422484150816021427d962307060e141a9835f00ba2d24075807900ae5e8c0cf86c3008a1b3c344822b01c60b2c59082d3180101e603c84fb0c620eda03cc40b0c6211241f78259010a588c02e877d09f60e145a4835f02fe106420a97031f2e0624457916900f2038c759451b8c621122189c2dd04fe117212cc19b04fe0a1412c8313081d13ee13f840e84b313ec1f786310ae6096227dc19b0985103e318844902fe14520cdc3ef03de066a124c3f90dc5066e0cd819307de09fc3189703081e0b2c124952d24a6126425a915d0ed621b2207c19904fe18c416e82ff06a623cc207447197ee2fcc28d93dd16cd103e20a863105ba066446183b68807103ca7143ef84fe18c4224817f06c2145219bc615033244aa193cbaf20650b4e8d79641240107be31881ee815b02b43bf40798c6201e41108402855b18c400b92c50b350a962b082ad29521602124c631002e112204ec60d0139005e30780ed002d062ebf382d282cf0bf40d0820b050e12dc28284b509f60be499984cb0d661ae44a092fb095e19ec184867d06b24bb41248581089e152415685d508b64eac7c182b3100a18c48694119a12e04648584163a36e46fc10291a908e243e20a1c5570c56199a069cb77031a58542884055854a3fc2018c0550062203a03bc251011e4a6202ac2db091a0c9c9f5830880631234193881700620b6c90a830880630c241af836d06a615fc0d6848d064e12243fb8167047600c429f825110121f9c16c82cb07fe15946fa871705160cdc49b853300aa023c27c8f992642050c03b403189120c243d587f7091a0c9ca5c8163298656c4120818b00a20d7c018811b06da0d4c2bf81ad07de01de2cb82cb05b215941ff80d30e2e01da193c489064e0b6c405880f89120d7c1b6887f06123d9c27c480b86a615fc1af836d035a0b641ff880b05961592405c8090fce0a2cb5389368657090c21f415795ba2b6cb838446813b02740ab4017802e0caa18fc09d063d0b3600b82cc8473005c11c4805802e372a146c09d0519084e04e82128553027415447fb813a290a3fac017117107ae04e81ea85cf005c17347f3802e5dea3f8c017139d1fbe04e8956809b027402646d9802e1b6210dc09d04350c4600b831080f3))) (q (ReplayFast.packedGroup 6 0x5fc04a84152aaa1e1438485cd00ae2bd4091834b0542220c88d4057833a05fc20c84150072003c0f784b10b9a0f441ef84b3012a387435385d5023237245ac40398c62003c01c822700ae0674b8180850c7e17bc03680191bb63f043cc406d833a18c404285ef0ba25bfcb11863f00ae003c01c9703008a05f40bd8227042e087c143827d059610642cd86f9094a0124087876a80af10640ce86312e06003c01c817d02f605dc1138217043e015c2e380852c465bfc046804900f60b7413e832305ee0e14252806c80f7003c01c80570b8e18c41138177033a021431f85ef011a0124b7f9623042e087c165879907ca12943b582fd1605015e0ce8039010a089c10f86310c7e341c2f740398832067402b800f00f60ed401c80e52f761d8c20583d501610396318909c8073003c03d819d0c623e5c013803901ca127c97b80850c7e2d241c2924681cb015c1e2819d001e18c4bfd88af01ca23ac3d292ac81cb067431880850bde1054bc1819d00ae18c400797fb115e01ec0138b2107a6071201cc057001e01ec1d7819d0c623e5c013803924b25fec25588af0e7203941ed8cb312fa100c27481f281cb039402b800f0072496403d83b507660b2c13e828700ae0f4c03d40e5801e00e4bfd80570c62496403d83af004e066a01cc07b033a18c402b8f97004e003c24f808516920e143b585bb160600e4154407b833a18c402b800f004e40742548e6d095a22bc3a0807b04fe023cbc985d905e20b741b38fd1011901ee02b83e5001e40743188085033a17bc2e8863f095a1d0445784a9004e105403d8799044213ac09782f080f7015c1f2800f203a18c4140819d115e39b425485d905ee01b620c819d0c62021431f83c504b1015e007804500ae5d4c7368fb1095a1d0428d82ad050d015e0ce800f00ae01b42b9860680db015c07280850b2201b40ce800f0c62588c03d82dd04fa0e1437a407b833a18c42f78a35001e0b2c20a876b1692127c590807a81cb015c51a8045050d01ee31888eb004e0674bc181c480af067400786310d1e5fec02b86c30d8215bc1408d3b0c7e17bc14f82ef08b9015e007868f008a006433a86c50ed20a1c0ce86310ae618fc0138591066600e6aab8366804f0d64318872b082a015c0bf800f0c62102c20c807b004e15cc2b7808516060f7c166835f0df21d9c0f192f9050e09cc0dd82ff007200aca8e81091c3d009e00780570832009c03dc4b30241009e0ce86312e06003c358805702fe3e5c03d80e5004e07bc89740e580f606743188419001e23ac09d809501ca12c41af8e1e81cb025492c929306be0852013c19d0c625c0c00786b108763e5c20c819d001e18c42f088eb08d64bdcb2c8177004e0bfc1af860704660394188407b878a01ec20c840b033a003c09d88c30c92057437c81e28277106420586311f2e07bc34081e52ff60f5416686f8821305dc0aa81b902760be4461407b833a18c4b81800f0d623e5c97b965905fe07bc3d289ea80af06740bf86312e06003c02281fd05860b0420584190892166c13081bb07721e3472f835f00ae0a04166870912c60a3435881cf05f21fec1f48109262a27acaa5807a8433208c0e84109808a0674084841a839f06743189703001e1ac438585e105fe04e40e788c304310a36007863108920ee402282cd0ca21064130835f0e1606742f08573010a124c26188c32772086618893910c2107f68ae851a839f06743188f970d02270c108885e833b1c1438785e90bda003c34b863106c20b743d1860f0e42585c3908365263206741ea83d3050d0676390800f0bd217b41b089070d9618c4b26819b803e03a615b8968804718c42f086b72b5a2eac2af938519ed003e0e786311f2e008c0e7828d0c621194074835f076e144400781ef1185003e00781cf01d207bc0cd84bd0c62369c4cc802306be0f8c89583df0c62073c6d3802305960e220cdc1cf051a008c00780e903de18c425b835f01c614441a98dd9070a09440cd81812e060f141bd840b083205fc85788850e12472c0ea8641033a054c165828706d611349a841d582b60122074c023051a11940e780e906be07520f9c8eb038b1b0c07182d3176a345427b93dd1a1903a60e7800f051a119401180190ae61a041af851101c618c4b8197d101d209fc1db869f078a10642fe87a5132e251c88d40e9850e0b2c8d2400f851a119401181cf0c62011400780190ae61a0407497ff009a5f442a2828727560ab422440e9839e07ba007c0450046073c146863101d212e425d869f0ed20d7c1db835304a214440718da7001e096c0e28fc9006647d2084c1092a7227b20eac51101c601e2074c023039e0a34318835f076e144459040238c62008c16e40799642106a011c0230c62102c224817f0c01008e011869f039e0a3431883c51f2e5c0c2dd846500f209fc16082bb0e5a03a496981ef082a102c20c8709038a038c0dd878c838b1e9488d91f5072e447a074c43b0c62008c958870b00f21cb43c282c104fe073c7cb828d0b761194b8185e125a607bc17f896b04a607cc461831111d60396366939130ae3c2c6464079804601e498c929280f3073c3188f972e0615cc70a863f205a1174110821901d2105420c81fd0551008e0e786310ed601e40118f972e0600642b98b3f08c218fc5a4869d04e205d4a568507011a) (q (ReplayFast.packedGroup 6 0x46c8ba830106060c14805827f1cf23db481f818700a6026c202876d00ea08dc04f83a68377159c31a81e5054e40dc0168fe91a321f2c3d0803d039e0b3c61883e7039a035caf18f6d030e398c20290492cb240a2016c1cf059e30c401680d703da0d648f187471c320c64011402d8c6a07942e08613054e073c31882cf03de0b6417b810705fa417c2b38367066a00b43e187c7034a490444a82e90bce0034378976120ae1314288402d854e18d417e905f059e0b64a6d8f7d005a07540278441011e06ea0f7c2fd20be19342b386130dda0d941ad85e7052e136444b964309ae1f347be8f6c83cb18d40f2863103de47a20f2c1e503df476c20681ce83cb159c31a91a3054e0a8c821915f05b20b3c03395112f6a281467d8335067e426c2a2917d1a321f0c0d2917506020c0c89b810d03e2147a0ecc5bf0b9255da0eacf8b054e3db20e7c6350c6238a20e0c6350c621e9489041bb84a61bea0dcc2cb17ed05fe070895b0e15044e0dc8fb7083205fc08941b9837606e42f097b50a8106ee7b282a71f0106e610285e11f0238ec4c484171f6506de06a847b11a901661088059036e3f344ff88f91cfa2c820dbd7090f9e0eb20d7c0b920a506762d5868d0d8905eeae095a30e4e1aba017c67b005e009c361402f804e000401783650cf61d843d9817b033a1ea4013800106b619ec3b0854b025a351c28e84ef253a4e44133417b8c6a1d84000867b0f66009c1b288df1a8e15c46848417079e05ea0cecadf168a2d0c0918b1c82fb4e44188413b8cf637544cc95c90ad1045633d812c805f04ec0138115005e19ec3b080010f661b043d485710d16119420b83110172411209dc36506b6009c08a802f00e618bc33d876100022f045c78b830f664e645dd8815101a06dc36b879710020cf407d82890166406208ac0270c6a5f4a017c02f06ca18bc00080730cf604b4277852510f21e5405c80fa805f0f149c88027000201cc1b2862f0cf618ec3618b910b2a04b4a158831005e2d9207bc2cf080d00be1cd8536804f0d8409d80f7005e009c16e402f827619ec2a58761043a1a343a58001025a2344b67866d2eae00bc07b819d02fa104408a419d846a4e3208ac13b022a19ec2a5874b00022344b67802f01ee1a7c0be831f01aa38a44aa84751dea3fda0bec35b06c219ec15982870b5e0b8c17f40f78cf600041ad876100ce01042db8635009e00bcbab828701ee05f208ac13b0229066e05c81ae82f723ac1889391171613cc17d9384822b19ec2a58001025a0d6c3b0817b00ce010402785b70c6a1474143811502fb0acc70b417b89de0d841b288eb06221e0c9c89385171504ee1ad80010cf6218c2dd848b027657242a5868d07be1024b67866d08b20a1a09dc67b0ec21c643278dd4825f1d9c402412782da47f2091c4f51d39048616c83b682332c145bb841c821f01843a4407b8e7601ea036c22900d90426516839e80ef12cc03b40e98486049a072c60f0ded005600a830e807700ec87540c980c23f6a058c0630fe502560c086d8811b085c2274085896e0ef203dc739064101b64ec8642808b16ac3e24039878a009e3078448804718dc253401781ba1efa000c631033a00e40008d9500020f7401c400f973a02e42824001800218c40118449008a06740bf84190816105401c8027001e07bc05e80e315d2124c1dc84e504921cbc0ea8a368003008c022819d0072003c31881ef000255543c292710b2e0bdc4a74001807206740f7863100461124022841902fe10547cb8027001e1214000869f096a0f8416e82530a2a0b0400b849b092622142e69047031a0d04036830b1f4e1eea036d04708ea1732000c039033a07bc3188023089201140bf840b004e00044a782dd0ed627a440f4001804618c42248045082a0674013800f00020ee400b825b0405000601c80230986065c01386310892054c0ad86cf03b200040078173033a07bc20c817f012a3e5c11581c100da084403d80850b3a0b2c60040858832105401385e12d62144c82b407b804e06742f08c591732331cc2c8cc080db008c022841902fe025420a8fc91f3601b435385cc80db009c0ce8631079a1fd2000c023007206740f78631008a105400788eb0002096c2498fc9079a3e6a011c419033a05fc04a86312e0600e4013800f096212cc1ef843b004644ac17b9271050e09f416580e8804700e40ce800f03de18c4258843b07a2102c20a80270bc2008c0718a01273a363c1b383850706015c24a85d9169255542f188eb00da2824161965c80db099406482c10fbe29d202bcafb241d008e01c819d001e07bc31884b1096610640bf8095082a008c47588c300ae17644b44057801e00e420a819d03de18c401188eb1c3a12c420c817f012a009c02b85cd0d4e2f1a011c039033a003c31884b108760f7c1e88419081610547cb80270bc201b49a780232aaa1e140be89f11bee09941c1804904ee09c411586e716d2032436484530fbe305460540238072067400781ef096210ec259841902fe025420a8027056e17644618af50db2008a036c039033a003c0f784b1087612cc20c817f012a1054013870100ae0adc01185d91185008e01c819d001e12c421d83df096610640bf8095082a009c2f08af50696144c1d498572d621a9c01140578072067400781ef0c620f7c25983c50832) (ReplayFast.packedGroup 6 0x325a07fc9a71616312a068c3df13760ddc361862109ee01c421d8ce51a1a034412280ff0f2a204ca4c8c9706be0c1a185c0d701720702183cd0d09ee2ed438d83611a29029e73c8286809f096c05380c1017e0d9c354834305e6118402743058cee019a17dc5350d390bc616e8ce71a1e3ac427c42ef83da17941b64231846200e2176cb4b0bca0b72175c26513a221549c2862c8373004400d80810c8900e601c8cd481970abc12d40b5816a032c5ff40398a66091404595a30eb63894a0f81b88047008c01c415180460542174c023062504be011812e80b3008c02c417d804605f2173c02330490b7e01182e685bb008c47542db80460c4216cc0230fc50b4e01187da859f008c3eb42cd804622fa164c02311b9005e01180168587008c37f42b780461faa05fc023017d0ace01185368563008c3d142ad80461e22155c0230f090aa60118780854b008c52842a180465bba14fc0230ecd0a6e011872c851b008c395427d80461ca213bc0230e4909ce011970884e3008c95942678046363a06ec02301b90996011896884c7008c43042618046546a12ec023187d096e01182dc84b3008c224425580461692124c0230b1908ce0118b848457008c637421580462be2101c02319e908060118cee83fb008c5e041f380462d5a0f7c02309a907b6011845483cb008c65741d9804632a20eac02315c9073e0118c0c8383008c21241bb8046104a0dac02307fd059e01183d882cb008c5ed415f804631a20a5c023180d05160118b6e8277008c5bd4133804628ba084c0231a51041e0118b2481fb008c5e440d780462f1a063c02316bd02860118d1e813f008c695409b8046303a04bc0231a5d02465e5848880eb12dc0d040678c0a013e2ef8556808317ac18d403d812e6042017c9fd06cd00b61a2818c8047110c01e86350c6201040279223051210f4020802f00460b3c01680750166019c9c888f7079a2fe412e8c0a80eb18c431a803d0082013c6f4403d807a10f4221975523c500f61ea804e805f00bc21e855b059e158401e80230c6a0b6403a8ebb04ca035c8f14075887e0384950880d1d0e488418487590a7201a601397d2807b00bc21e82cf007a0d742c0855b0ac25c64b5c83e70fc2143440182a4807b01a401e880d254200bc16785612d720d642c04069805e10f42ad403d805e0c2406b802f004618a431b82d90ea64ec41be82ed02b25564063816d0fa216f40b38538805f008c1d088a30047110c16c8023073e00bc1e3870b059e158c034804f0c6a478c1328ebb0fca21eca5593670a4a0e5416d84ef027500be16c8023073e0b3c2b180690886013c020802f21765564063817308e6579c1e0402f8c6218d42218041009e01a416782d90046158c0508873073e00bc9f1884b0fce01d475d402f87360e741e0852b0dfa1d5c1ca402380d2110c0278041059e0b6431a863101a2008c5f3802f0302052c050803d01c21e3c796402f8e16042491280a10f1d008e03480d10886013c02082cf05b200b431882450122026c04f93672bbe50b401786951652057c0b28073193e108c3478c31004500be068863100ce00bc593807309a6108c78d878e81372bbc90d87570ea22fac0178bec812301a40688443009e010416782d90122026c5b2871b01722fb47e2802f17d5026eaac80c702e62f32048c24500d20344221804f00820b6401686350c62026c04f95df0a4a13bc04880a10f1e03f405c8b95005e2e4a050d2a11082323c9f182890736488a04fc87310f221043ca93e307963fea04dc0690bfe09140688443009e010416c802d0e361d4404d8e650796340204dc4ef09fa2e2c048d559231a0982034c43d05b2321c0348c8d012213f46404069887a0b642218041190e0b3c5f08551019e01a41b28b8881230b6421e82cf17c2110c020804f190e1544067806917120d64627828b0c323234a09887325420ac403ac26523c501a62a8871b017232347e2802f191500f6591814b171d00b6221843d005a013c8f1402daeaa09fc309808b005a18d47c1402d807a073c01686350c6201a421e844301220b3c3f8920680d3478c3188635005a070421e844313a500f60338069007a5ed423e82d9013500f616c80690d7618c4016863500ce0d9c03a90b7007a0be461998011fea47ea01ec02d0c6a18c485b803d24265684131407580ce057c3188aff05fa491c4df8417177a4832034c635005a18c406b8fd90066079416781d923c6031406081cd237a07ec0fa81e703e2483485b8069020e061c0159171022e028492a81450a5e1e6c920884d07e606d420f91fb02660aaa016c6350ace0a8c0168075039a035c06080c503ea079c0f891e3059e01a40158117020e027c8aa4107818a03044388545133a10f4163409f9f4241f40c3925480eb035c3188635005a019c16c809f054601d408397b505ee4532083c6310c6a00b403382d9013e01d41b382cf23c61a6c151809b229a0bac39f863726a1027e4fc97b501370a6c4ba407585be00b4033863505b20d9c19a815f059e478c34d82a30066536c3e181a500ea026cbda8aff22cd026e83e829b05fd01d616f813d22ea0bfc1808200805b184c0f285c10c6a0a9c2b382550c62073c6e1903705b20b3c0168fe9007a34643e187cb0f8e06943d08787112a179c37681bb12ea0d9c17c8335020e)))) (q (q (ReplayFast.packedGroup 6 0x14c66984bf048a022c3ad8529283e2fd416584bf048a022c3ad8529283e31f4066812480af334c25f824513c6022c118803909fa4da471380b70bea17cc2ae865f28b1014e66984f109fe33345d086dd1d02096201fc08b26de316c4a88b7e801713bc84c4009801200fc000800b105e09fc496842305025b74276930505721e947fb805312aa240480c4055a196015401d400b80ae00fc03281f91d1e019402b803f000200246fe82fd01aa0a0471486a704fe0a6c158800b141e1c1c2ef85750dc20c42032c0010012002c20e405780ae0c041bd8009007e000417e80d51bfa0a0413f8e2908461a9c19782190ffd015e004803f00020bf406a8dfd050209fc1658e291cf21a9c188403f8576096c1a982c4801300fc004838506a60b1403283870cb2002c20b807504fe02d435d80670a8a151c2c5858f0b2209e419d82290d921bac07383530166139c02b81a704424bec51980c1018a12840718c0b17f63ac42b240e381c60954a318b1681c7025407183090abe1234170875b01b62efa071c457285630f2062c0c705a6097404d809508ad030606080c705a6097404a8457028a213c0a540c18bca1d3c26888c9118e21ec45086f3119a4cb430e406780120e0c03a827f00ca0e1c363800b007e0d4c1628419082e20fc05a86bb05f21a6c49192712b12206400c9223097a006434f867b2f7a048410f846f25d2139cacd8066816b0d7c00440758596002620c803f04b60be413a82bb04fe0aac14d82b100ca0e1c00c800b00ea00240608c33016a488c20b8e352eaa12641f4822905ce207c16b845b01c60dbc374877b079a260c10840b584b6022c11282590c02492424c822900720a3c052c951026d002612d8009011b492412c407580ca0e1c12d827505760b04155829b056200fc059800b078a01d406081cd03f62c14015808d231a10ec08b8177014a1c3433d82fb0451029625e80f3014a0b6c16e82f10ce205f43698c80814b0534102407586b21aec12d82bb007e0be461983c500ca0e1c13f883f05560ac400c80b30016105c052835b05ce02d406280750f160844079c7a525d10316071836f05d615e411140b58a82477c3748579131a1e94264904f01e643c487d90d104c25c1c05a8732814b30cc1e883c506b6019e07187a52201019601f80190016106403383c5266e029412d82b104fe0b0415d827507ca0e6c03280c108760be461982d102fe02cc17e9157018e09548638157167a2c6c0918b3a80cb07c440c80c500c903061b3867f0609029601f82f900ce00fc00c827f07ca1644165933711624b4a033c03f0832006413f8067057605441a9951080cf09fc01f80190016019c5f88b6108b60134097406784fe00fc00c82fd00ce029410281c913da286c15189c0814b09fc01f801900ce02944f684171312185a052c1c9003d019e13f803f05f2006416583611d5a488c11887a5222d01960608608807f09fc140806505360a7c01f81f5160a0bfc098802b818a0304015403f807e0e1c00080470cd60a04bd9806504b60aec13a827f05560ac40058575009e019c20b86390dda0004361801f042202944f689c1172e0e3c08882a3137d02963d29325222e444c0de9118807f1aec032825b057609d415582b104fe0a04005800105fe02941b382f50e86547437680690e2218e44618211040a044c0b18147007d029617f834305e6177c2ba855680cb0b2c05282c7086a0d7c00b82ff05960e141c180a50442043418b821d04f20a040328ca704fe250411386bb06c2072c00085750cb60c1c288895f0389072e00085750cb60c1c931410d86a61f741af86bb0e85029600b82ff07060e141a982cb014a063418a87dd0d49029620b81e7002e0bfc1c18a6506a602940e58281070a09fc97d800b021a17c439d84e50caa0d8420c85750c56005c1a982cb016609641e289d705ba2bd41788a75012a17949b785cb18c1043600b82ff06a61a9413c8317043a196c20c85748017102c206810d120a10242318dfd04fe24b4211882f050238a427696dd0572002c780410d8816241420682811c5237f420482fd01aa06dc353827f1c5213b4384839682070fe412c40e78b22162c2a3853b041654842359589071612c426d8001244608c405e851680f317e49f48843253d005e1af8aff008e17ec24782fd0206028c33584d704a2222c1b080790e5e1cec6a682cb0e76028c128888b12761a6c1a980171b0a043473c92bb01ce0b6200bc287055a1e941e29501002d0ab62ca92ad14ea0ab414590d480f30d7c57f8047091e02a417e8103014619ac128888b06c21a6c35d8079082e1b9a03cc51101c6119c03c433391860482195c74f0bca3662014c3df005107160e282dc86430e0c2e241f396e6041e5e2942b01f9031e19080c7020e075412a871b03e5041e19581f306be4c74083432b8642031c16e84fd03e50c8616e81f3064213fc0ea83632722041a190c1f3263a0d84083425584aa16d424b8321088e0d8499583c684ab0c84223849704aa254429f432186be0f1c1b2853f0b6a4d3424b431f86720b7218cc3df04fe2732189c101022502ee11b80ba86231c249da89550ab238a20dcc1b90ec50c3ebf58322803b162400e8c22860f5964c0082fe83cb32ac1ca81e5060e2e4c9ff850d19160f9c559430783ca32ac1ca938509fe) (q (ReplayFast.packedGroup 6 0xfec076863d0bbd00be1c581bf0762196a008c0ab0159002e017835b0016014c0178073002201d497d806305124b641b2888900fe0e546528cab03362e4a03fd39102122f0c6918b1118d501d612d8009050e20ec02b82bd1ba626ba039c00b04b60024032801100a606848d883690012002c008828704e6014c0d08059005e256c961800104b23a1404c92f7079d01660048322805f01d402c807300a60044005825b001201fc00c8367126200bc19f8064805f096c00082ff15fe065c0ad8a0101a600bc46a407f80120044143407580220024143800b04b600440298073001201d4455836704b207ac8ae40758032002c12d801100a606841a691b10002002412c842b0c1e45741b4841d09de35041e7824680b3014c008800b000a01d403f817302de05c410b821f1c6a0164738407f80a6004403a81a102e605bc0b681710016001471a80011ce23f3410882fd04e6105c106407580a600440c88c1880e7014c008824a80a7014c12c406b8406179467c405380d6014c008800b04b6002430780ed22ba467421c833f00e6574420483f906b20d6c5de82eb1f6501ce005825b00a601ac008860f01da28cc00084c112cd01ae005800500d601cc593939116b101ae0058395272214e2029c00b04b6004400482871076006c2c28ddb0b2a0014029883280370024aaa8fdd1c6a006ca93817880a70e6c132862d00a601cc11e883113a1014e316826504b600040048b2704860414b8d82cd16b209bc1ad8e9d22ba13bc4b8401180ea002c008807f06ce0d1412c825b057a014cb3185872fd65654142800504a60d341d1818d1b1625d424e80eb00d619644f791030206024435182a7177a56b203fc2590016014c004835b04fa130c08540758016018e12d805780120192029c0110016096c0028009010e014c011876480a7002c12d800900ca002c040825b057a014c0cc823880a70044142800b000a0024029805700ea0cfc988806280eb0004584406384b60af40c08375067e0d1c14889870436045c093835b04b60afc00096dd069a087403f910313de56fc18580910d46254492a405784b60af415f80870102002438a860306ce0be44c3834705224c4410d834d024e087403f82b280a7002c000800905fe214c19f825904fa10740a784ef11e60b8c4be82468023002c12d801101020d6402981e904b20acc28780ed0a160d343198cc880a7021c12d803f84b2183c0768a33231a2f8a008c00b007e00441ac85872fd65654142825b0002003c0298dfd057a0a7496c801f0a8a52dc08c405384b600241b2805322ba0a742a2853d0a9a04acaaa82f50d02084a029c39b0776099407f862d065609ba007c009001d00fe005800929f6018c1ac800f84fa0962005c2cb00160d7c0078539088a25441b08488801f0d7c005800f0bf2033c01f80ef0eb60914a0f8a0126b100fe1af800f001600fc5e193f706ae31aa01fc35f001e50ac005400f801630245b8837f2709002e08481cf06be0704067830b01ae109c38d878f012e11fc1ab822a800b002c1b2835f04b60abc11881cd000200240028019050a003c17f8359007200fc0899131040a470402880df12ca46ac3e1823f2a3900fe00581cd06ca08c40028019050a003c000835900720d7c12d82af001200fc0649147021e01445d3852d0e7900fe00581cd06ca08c40028019050a003c000835900720bfc2ca835f001200fc7bc80df11e63f1a01fc56b04b60abc00080091efa1f0c91a803f20ea061c117955a807f022c028947b174e09a413683250afa570463c403985fe00040048f8d219243ec838912500a2061c07a847911e6443a007c01906ca0d7c12d8231000200240ae815503f20d640fa800f16122432007c25b00020afc30781b704ed0016005835f04b60024143800500be19240f140058f4a002c029835f06ca00241438359007208c40e6800121924484838857b000a161c75a800e800b44840e681812dba168c002888e801f000487d800921921c2c007806105f23f0c01d88ad184a0c0c99184fd03c1003e47e888d104623ba005c053001e19ec01c82310cb2022c01f82cb08e2002c12c403f8116038402b400b8072022c01f88cd00160dca02bc0570bae485a02bc1d70115003e007828500a600044cc95c90d8600a402b825b00ea3ad404e8761022a08d4159409d8052000400489751c52251c1df4075866e1b0a02bc00f00a60a1404582cb00d2015a007c00f05960d84045805788e20d4c01f8038801f096c03380530b62006402b84ef0002002403a800f04621d8401386c10f520474345829525d607dc1e7918f05b5003e2d8807504b600640008009001e1d8401386c10f520474345829525d607dca8785b920a5003e12d84ef00020d9c04e805d0c1e5ed43ba9053001e4c74356409d8072022c05282a880eb096c00c8009008a25d4032404580320bfc12d8761004e152c04e81a10f5201141f582530682285c159406780120a1a032d15d04b1015e0298009050e00042ca8019025a08c40458057059611c42fc8065031602f40008009223a3f548a191b924222354028856b002e556c3bd4065807208c4045828f0aa6332c5cd93dd0a41015e04580390e9e08c4000800901c20d9c02b828f115244747ea9143242201442b5877926d22534665405782064e72029ccc500ae) (ReplayFast.packedGroup 6 0x51ca012c0092631007627f801c8047075412a942b15c50076063938504a9006e2578c932e0e3382008c8550c5a099407f93dd13a1003e13d80412c1a40b2005c00b001e0abc008801b000a0004717801f00120a1c353802305f2007417e8ddf006e046c012911712da4502012c01d0002377c01b8005001238bc00f85992032009486280831ff209ac3ea87d3107a1fb48ba833525b2442475e841f04b1009600482a700e9008e000837700c20a9c193401d80be439200dc0110016000480c8011057a0074002869f04e620ec6e9801905960a14005800f0002006c1e78023005e23e4012402f8002076a00dc00f00160b2c14280050d3e20ec00f8211003654e4a2a402382a60564975846b04b203dc1dc8e8503d60d9a00ec0050d3e0072008c0050d3e008c41d801900225ed40ef8d8280230044011c00b001e00240338393004620da016c26506ca00862f280fe8023153c12c400b80ae001434f800b1076374c15e8021135e0b2c0088851004b078c1f74011800a1a7c005883b1ba60af401089af059600941ad8399069a0042012c00b0a320962010c0050d3e002c00ec83b057e0af400c8273050a0bfc0ef8853053a008417a801b08720962005c00900160192008c2bd068a009424e818c801f0b2c002869f027e007c12c80050d3e04fc007859500220014045973327d618942824011800a1654045824d01d205ec63c400f80124574005c067057a002c10795350009002e1658011000a1a7c005800f053a0d6c1a6400f88fa00042ee829306ce1c4420e400b8022522c15f823500161774046400b857a374c4c3801107490016017800b001e096c004801d050e01a404380810c06018c15e8005130e6022002c00f005e0024005801d050e021c03480810c06060412d82af00020af4016898705fe007c39a96dd1d6a377c002928100ea017c3e482a70ffa34d48a0401d805e0a1400c800b001e0f0c12d801d05fe068435e86b503a6011200ec0190002288401782850016003c0c0825b055e002417b806d02b2018c38482bf004e007c4b3801d25021f243fe805f1a6a4504153900880bf00048c482a7204d0076862808300a20072013c0270eea0d9a00ec33104d1003e017825b001600740078019050a017c0368073008a1f047c3807da33254e2039c02f04b6183c12c406d80125ecc1c38d47106d017e017800f050a007400585b10b56006412d800112ce108c35e86b5057e121c6c5806d004a02bc0398367010a0bfa007c02f00120a1caca97eb00c600b403e833f053a15142a682f52aaa04ac007402d805e096c15e800900160a1c03482fd00be1b0c0f184fb005a0d9a03ec00b001200bc14397eb0b0e018ca45825b057e0abc0008eb505fe0e2c00f8ddf000a01d4153918912de450203ad02712de4022002c0011c5e00bc12d82af000a00248628ff9222e020c4f7857b04b209ac215841f0faa442441e8ebc80c700bc0314045805e00aa00ec071005e0024143801d0057017412c401d801200bc038800b050e000400e82f700560d940228114805700bc005800900e20a1c12d82bf064616ac2d8801d067e01cc3a5801f05ee0af42ca836700ea153403e8b0503e204c46dc802b0d22388203ec0011bbe00d40c38255018e1aac2f28b6b222e482c2b5842080eb002c004802f00e20a1c12d82bf064616ac2d8833f00e61d2c00f85950002360c6ef818704aa031c35585e516d64d0c58e40738a96176c32d8652803b0024038800b06460a1c00082ff2f6a00743b9948b25b201ca00ec02f00160024038832305fe5ed412d82bf050e00043a5807525b201f400e808583f2107200ec02f001600041b382530ec20e046a8801c80fb00bc007407580160024017828704b60afc3a5832305fe5ed415e85b10b5600140008293068a0e64334864b031a195c03e81da80a70c242f281ee805f00bc00b800100a6406403a8053005e005c1c1800b0ed2001400086b5050a4ed44288259085616c42188433083a01b424381e309be063203ac005005e005c02980750002002c3b486bf09da38a4c09914e80eb000400c84ed22d602c480c407382521072029c00b0ed20e0c165825906a6047a026caeb04b100be039800b00a619ec00c83530cfa0d7c090802f00ea0214000846301b200a43328bf100990216165838300161da403fc11f04b101d600080210d76170c231402f80a6002c1af82f906a601cc33d801907061da400280010a2201d401780212b2a070c23486bb0b860e34116916a80eb006400580050002117cbff834f00525bc48b5402f80160d7c029867b0a2219f41a9807300320014000800900ea0c3c2c385c3203245ac017825880eb19f43b48081010e0e3410d81c72b12100436d80f9033a0214219898680e70164029c00b0012014c799955509762b82029c2ff00160d4c02983830ed2001400085d905be01cc11388510d4a117c14293b5082e0cca039c2cb05fe002c02985d905be1ad43b48383105601cc0c6835f000a000414280752b961ef435d8433276901d602983832e26002c039818d05be0bfc3b4854d07d60a8421b987e80e70bfc00583530706014c3b48009043e088409a82071b721d0c2ec854d1a8e0b2cb898379043e61fa029c38300161da400095c913320f8435f88270d161a342ba82ff0cde0d0450b82590286))) (q (ReplayFast.packedGroup 6 0xa435d80a311160eac43491f10f4a0a8cadf847722c10136005835306be00a404b85d912fa54e201fc015008e096c13f804304b2145401f85fa802b011c1428073059601343d2825904a200041c2835f06a6047c80c801522d50136039835304b20e140238251050a0004b6e8eb525021f2c41182cb023e15b492e882e808f161c04e97eb00e60b2c261800108d90056726823504b210cc026807b130d00460088009050e07340358071002a01b401280b9000208dc00c85b3008e105c0c482dd05e21c6c0618ce0808f005c02397b30cd602a4027406b80e202e4008801500da00940048001046e073403b82cb003a50543c78795254221e414390190b76414c14497e7191e4ae420e806b040213bcc34407784b600941e28009050e0c8c2dd85b301160d344ba836705ee189c14986e50c161684822821125fd01c621d806c802301dc036808100e200440128001046e0b2c00e8673112501de040801b002201c400a83530086021403b8c6c810b02e407d8797114a002411b81cd2906369400e85f10ec9020603880b901f61e443d7801b00220054036809f05960c7c017401b80e2005405c823701f61e5443c82b700da023c008806d002a000401285bb2fa21da434f81cd05aa0b2c00e802f0d8a1a0c00d86bb1d8658dc190401b80e202e407d879310b61c6c01283c507aa006c050825d092238bc77a8ff8803701c405c80091b6e1c7c27f819e802301c400a80b9046e004413193ec802301b40128071011e040400892930cb2005405c80fb0f221e543cb88991026229400d939b0daa027a00dccad21420762008c25b055e00540368025078a02e40048001046e073404080111e42555407d87930f2a216c43c852b195a32ec0ec80c30cf217948a0401580da009405c8009000208dc0e6808506c2096c00a8071011e0224142929301a204f427180fb04121e443ca8deb0f5e21e440984ef1ace1d94193809901360b24655401580da009400080a7002a022c1ad8b08802b0024143836104b601b4004801522ba276c0724015810a0d84053806d004a02e438884ef0116189c1e98509002a411416e938500350056b2c878b1a12005417f40a7810a000405380ab882e359a053c1cd06c2096c042806d004a02e400480a525260a1c0d0841703120b7421d859301e1029600488372f610216042870305f21c54386867b003201b405c8009050e01c4080836104b6023c04480fb0f221e543d788791026026404d89d12c1a010433f8506813752aca4c8d5903ca329204cc06d000208dc063841d08764e641f38b1b133e2c8a042c01900120734143836108fa3b0c05180bf05d21f6203bc07700f30b2c00e4077817208dc067941508fe1e3a036c06d06c201ca036c00504ce002c00e80cf00e602e411b941500ee1e3c23f835300d901de05c800b003a033c7e2800480db033c03c815e808b0d84017c04500da031c12a801d2856002406385f904aa033c5ad8b590e9e17940179555160e1a1c03b402f818e2d6c12a8b4d0d0a00bc1a98b1280db007402280c70bf2095406787690b760094362868300da2d6c3a785e500ef00bc58983552e862b8a036c0c704aa50ac00e4045810a007402280252f76197409e8353013201dc16e84ff00c601b40da409983fa03f4046c05f05b901de0478251008a00940d181612f76016400b813d001200041e2801d03de04cc08480cf01720c9c80c87092fce107427783d302d237aca2281a903561dc2022c353003a01dc022801d011e0094932942b0061011600e8077011a009432e8044811b4dbc00e4077811e01dc012926480ef01dc000808d0132160401285e52f76197400b81af170502669b7808d861234746238c6d019e05aca3980250fca197405d8bc48117000480c401d803a096a042c5bb078612dc04780a707c900761a983610039020e004869f014900761af801d0106095410a8af715fa4f7456b40838012020c002848301323022041c08d0d3e022c0428c0b0ac2052c5b682370172179404193c4812f09440008009262205c43a382f902ea0bdc3f792832e2617140128dfd010f035471486a70009007604383611816021c04b801d0d3e026c33d8005004a4a4a00ec097003a025c04ec69f000900762dd8069010e06041af8a75003a2dca043c08d013a021c34f8005004a4a4c32c8edf14e90276046809d01560d7c5b640ab8bca1d3c5be8a74813b052c043869f000a00949498659100e0d7c0a2408d811a025c5ec408d811a02745ee40a589060012046c0010ec20e04046828d16c502365ec808d0b3d02762cf8bd9013a1c6c5b1409d97b20d7c5e9934d14e902660438c10812f096c045c361010e29d4045835f16e5022e045808706c2026c27f93848123009400f408d82ca103c5eb408b810e15941b0825a810f021c12d835f02ce25442bb408784b60d7c38d8b71028a091453a866309fa179405b40858eaa1d3404d40838a0629d2040c267058609c465540758866594a039c00b04b50136000804c80db08ec05c80cf03ba1eb43d7847f10ea149c11540658bca08ec9ee98591d6e1384331858280c70b7402f948910ea226438d81c104be092202fc23301ae07b4368893c80af07cc1b6401d8eb613fc9869385003a21d42bf81412bd101164a8803788a250ac5b1402f8bf20dc43a786d10506) (q (ReplayFast.packedGroup 6 0x3403c8015000e0d840088023000e50ac008835f06a6023402b4023800e0d84010c007000200cc1af80570bca07f2007c00706be0d4c1b0800f00ad00560038011001a01e434f86c300d20d7c00281210cb200bc083801528563b7c1a98232802b004400081fd0bca00ca007d32903f90036003800f00f2000400a818104a20114010800906be019c0148193004600ac0278dfd010e0efc17c800d06060cb43fc9235034a016c96e895501260182015c353000d008e0038e2906a601d2010c083002b001c03c8001002a0024012835f050e0014bf58029063200840118329003a06ec008813a804709540088022803b17e4002809506520074b5b85a7099500860038dfd06a6010200ec005065223a4a158522802b1a7c0128004801f0dec003c001001e06040038281008e0a140d08019144201cc1e2815b12b600542fd89671396009a00ac00f008e001c14280010502006400a80cb00d602ac04540158002003c0c080070502011c14281a100322884039802d0b5a16cc03f815312b64b0c065834d05ee0d9c98886a900860d1c10880490d2e2f44036400f80e60244000807f00e601f40658009008e001c2d9801900421bb41b2803900560bdc0269085063601dc251801d001e006c9a08014807301ec02e825500222b7a010c033004216b42d983c5009a182c0378039210a0bdc39c81790636084c10f804306a100e66aa807b00ba07341ac82ed007101fe039807d0b76019a03ec285000f01cc0008006805b0f1418989cb0059015e1578056808b0abc022402f855e00ba01bc2af006d0076052801c80ab0abc04b400d801a015201cc00d007101ee006862080ef118400e4075855e0ad2038c00d06ed01be816801c80db0034956406ba46e0072030c00d1fed017600687e880b30034bf9404f855e1d1a026d60d0039012615f801c80870a4c00e4041855e0a5a01fc00d21f500f60068f868077003486a402d801a42fa00dc00d2231003e006910a800f019c13f825b07be003c36182fd2dba00341ef869f055e0f1400d89a1000e431200dc00d07be1a7c1e283d5222a093c6ad400f80ce022413f808f04b604041e2802d05ee0bf42ba803b001e006a016c00d01120f7c08080d105f200cc00d830125f205d413d804106360c7442b9083052a085c3988741295a1f646c187b706ce3ad4c0181cd21ca41ac80a935480372744316801b005a215201dc00d2242018401d89ab2191008601082648067003488b402b8c5a004442a4027801a431200ac00d1ff1004e88a800d93760054033800d007e006417f97b5002e00aa006c001137600cc00680130086005400c8259086200fc17f858500ea214427d802705960d4c1c2807f0845009e013805c802700543d28d7100260d7c023401380860a0401f8019002a003417f953904b2012427d803d0566144412d8353070a047c009403d84b210747e48103085a00f497b877504e501261b0835b04f9004e0098049098612ec2d585b10aaa18ac32d88288093056c0a986cf00dd00f612c840902060ff4217842d1f92174c50486bd098500ce00680151c023f3a006c001009a0124019800d0086006451081f5070e5ed4940869b002e1f2c02e8823009e54c41e28a06801b013401e804305020064829804d007e00cc51092812a72543c22587c3246a013c1cd87cb104649040d2801f23124504905805105ca0c0c02c85430e6e5234901800d0a6215f420491e52b0a0fd406d8428809f0054a7c87a4807b01340248033007e013c021820b0502288494087c3034a01ac019820b14424a043e588230f8649040d2923507ae0134024803f054a01b4a9c807100ee47fc89d8543060647dca4684090a62096401e91e080ef11d496e8303228d01c65f28475230501b68e08e6b235501ae806902b20721334152904a809f0134019803f002a013c10582811442430494087c30f9648d40d28823140e362469c94f505ca011c9da8335078a002e1c2800b059e01fa027c04d002a26f43d2404d8f4a0134024804f078a002c1e2825b059e005c1c283530116047c6f7404f809a00cca6d87c3246a00fc00a8fcd1f4a39c403582af05020f24b3a804f226501ae02683c50092096c00b8383070a0d4c03f9018809b01343d2402783c613ec013818d1076374a026c3c50016013202cc051009f0c0c134404d878a0124021820b070e096c1c28353009e013415382a307da54e423a82a5202d013e6189639053214f4243404d80920e1c00a93b48093005401f805905fd011e0128072807f0bdc17c803f0002288400a883f2b0d00fe0218281007e011c1a99539082e131a023c3c500e500fe0008047078a009401f40478002011c5108049009900fe01f8cfe8093005441f92810f96208ca9c81d11f5a0a04024404d802a01f2024c97d11e60d4c0ef802a808f000400a883f14424a043e58823008e107442984631225011e00a883f14424a043e588230086012448980471eea424c50882a71426357424091fe808f0964204801502721954b2c8e530d9e285426e850907ee0e0c129897505021a62021c01500cd00fe51c82a72685005600a803f033200040c7819502b21a4c0a481b8802703740098510807f26ec00a89d50ef900564dd8047002a00fc1b08083009a54e473e835300165444128804300020a141af861f1d86) (ReplayFast.packedGroup 4 0x1c002800100120a040148285003e00cc013803d06be0d4c028800305de014c005825501064994018806500c5002e0038033007a017400b90191166002a001c007050a00f401a8281004e014412b800100f20d4c1af8019003600cc5108595002200340108107078a16ec02282452f9e017c3778391030a08cc001881b036606c2002c007001200a42ca807906be0094002800d001e004c12a8353002a09240da804b03d90056003869f00520d4c02a803126de254401b4013800e0094002869f06be165403c8181098240f400981b503da06ec2808776802709040c08005000217e4b5b801d046200fa007c00703de0c249b783530b01003600380050d3e01e40088107001e5f3c1a9808c801300a40038079001a0054011800100561a7c004825506a6015403a8031006600ec2f2828b049100260038001001a005403c80230056007c0198009000e090400986a706be0d4c02c82ef030600b40da8807049100b62f2857f087606b40ff855e801300040068015004600ac0c080070012019c038835f06a6161c18785c3203100ae0038079000a0114120802b091207042fc830c8057001c361835f0242196401982ef02820162011c02300530d8400340238002014c0194015800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39612 : (runProg 6 (evenMask 217) (s39612,get4 s39612 0) p39612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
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
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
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
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h44 h82 h84 h86 h88 h90 h92 h94 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u98 := (R u34 Z1712 34)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s39612 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R Z6916 u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z727 15),(R Z4653 u106 106),(R Z7843 u44 44),(R u15 Z727 15)⟩,⟨(R u102 Z1906 102),(R Z5492 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2834 127),(R Z6152 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u84 Z175 84),Z3765,Z7081,(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4831 u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u34 Z2156 34),(R Z5725 u106 106),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z3012 u106 106),(R Z6304 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4034 u112 112),(R Z7261 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨Z1341,Z4981,Z1341,Z1341⟩,⟨Z2364,(R Z5842 u106 106),Z2364,Z2364⟩,⟨Z3209,(R Z6654 u44 44),Z3209,Z3209⟩⟩,⟨⟨Z565,Z4440,Z7619,Z565⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5131 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2621 113),Z6023,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,(R (R Z6752 u82 82) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R Z6959 u92 92),(R u65 Z28 65)⟩,⟨(R u79 Z748 79),Z4692,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1989,Z5607,Z1989,Z1989⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6176 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3829,Z7159,(R u1 Z213 1)⟩,⟨(R u22 Z1082 22),Z4857,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2230,(R Z5743 u112 112),Z2230,Z2230⟩,⟨Z3073,(R Z6431 u44 44),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z421 1),Z4112,(R Z7290 u82 82),(R u1 Z421 1)⟩,⟨(R Z1392 u92 92),Z5007,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5863 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6674 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4498 u112 112),(R (R Z7662 u44 44) u92 92),(R Z615 u92 92)⟩,⟨Z1782,Z5155,Z1782,Z1782⟩,⟨(R Z2670 u20 20),Z6051,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3418,Z6790,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3680,Z7007,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u15 Z765 15),Z4730,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2062 104),(R Z5643 u112 112),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2930 49),(R (R Z6216 u44 44) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3874,(R Z7179 u82 82),(R u102 Z282 102)⟩,⟨(R u88 Z1161 88),(R Z4890 u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2293 u112 112),(R (R Z5770 u106 106) u112 112),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3120 u92 92),(R Z6483 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z472,Z4170,(R Z7390 u44 44),Z472⟩,⟨(R u94 Z1479 94),Z5035,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2528 113),Z5954,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),Z6695,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4534,(R Z7687 u92 92),(R u79 Z656 79)⟩,⟨Z1815,(R Z5187 u112 112),Z1815,Z1815⟩,⟨(R u49 Z2706 49),Z6087,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3467,(R Z6858 u44 44),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7036,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4758,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2121,(R (R Z5689 u106 106) u112 112),Z2121,Z2121⟩,⟨Z2976,Z6260,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z334 79),Z3980,(R Z7219 u82 82),(R u79 Z334 79)⟩,⟨Z1247,Z4916,Z1247,Z1247⟩,⟨Z2338,(R (R Z5819 u106 106) u112 112),Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z6594,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,(R Z4342 u106 106),(R Z7474 u44 44),Z512⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5056,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2545 49),Z5995,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3291 127),Z6716,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z702,Z4580,Z7806,Z702⟩,⟨(R u104 Z1863 104),Z5456,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2753,Z6111,Z2753,Z2753⟩,⟨Z3538,(R Z6889 u92 92),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R Z6927 u44 44),(R u1 Z8 1)⟩,⟨(R u15 Z732 15),(R (R Z4658 u106 106) u112 112),(R Z7847 u44 44),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5504 u112 112),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2847 127),Z6158,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u84 Z183 84),Z3793,(R Z7112 u92 92),(R u84 Z183 84)⟩,⟨Z1023,Z4837,Z1023,Z1023⟩,⟨Z2204,Z5729,Z2204,Z2204⟩,⟨(R u63 Z3037 63),(R Z6330 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4044,(R (R Z7267 u44 44) u82 82),(R u88 Z391 88)⟩,⟨Z1350,Z4988,Z1350,Z1350⟩,⟨(R u102 Z2382 102),(R Z5846 u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3214,Z6659,Z3214,Z3214⟩⟩,⟨⟨(R Z587 u44 44),(R Z4456 u112 112),(R Z7625 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5140,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6028,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3359,(R Z6760 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z6968,(R u65 Z32 65)⟩,⟨(R u79 Z752 79),Z4704,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2002 u40 40),Z5615,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6188 u82 82) u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3842,(R Z7163 u44 44),(R u65 Z227 65)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z4864 u112 112),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2237,(R Z5747 u112 112),Z2237,Z2237⟩,⟨Z3089,Z6439,Z3089,Z3089⟩⟩,⟨⟨(R u65 Z434 65),Z4138,(R Z7295 u92 92),(R u65 Z434 65)⟩,⟨Z1404,Z5011,Z1404,Z1404⟩,⟨(R Z2478 u40 40),(R Z5869 u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3242 63),(R Z6679 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4506,(R Z7675 u92 92),(R u15 Z619 15)⟩,⟨(R Z1788 u33 33),(R Z5168 u112 112),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2681,Z6067,Z2681,Z2681⟩,⟨Z3437,Z6816,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3686,Z7024,(R (R Z87 u82 82) u98 98)⟩,⟨(R u79 Z785 79),Z4738,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u104 Z2081 104) u112 112),Z5650,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u113 Z2946 113),(R Z6222 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z3878,(R Z7186 u82 82),Z300⟩,⟨Z1181,Z4897,Z1181,Z1181⟩,⟨Z2302,(R Z5775 u112 112),Z2302,Z2302⟩,⟨Z3124,(R Z6492 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R Z482 u26 26),Z4178,(R Z7411 u92 92),(R Z482 u26 26)⟩,⟨(R u94 Z1483 94),(R Z5040 u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2532 113),Z5959,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),Z6702,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4542,Z7785,(R u79 Z660 79)⟩,⟨(R u34 Z1822 34),Z5191,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u49 Z2719 49),Z6092,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3493,Z6873,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R Z7047 u82 82),(R u65 Z128 65)⟩,⟨(R Z938 u20 20),Z4765,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2133 u106 106),(R Z5702 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2987 u26 26),(R Z6276 u44 44),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4002,(R Z7224 u82 82),(R u79 Z343 79)⟩,⟨(R Z1260 u26 26),Z4920,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2344,(R Z5824 u112 112),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z6599,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4354 u112 112),(R Z7481 u44 44),(R u15 Z525 15)⟩,⟨Z1553,Z5094,Z1553,Z1553⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6006,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3297 127),(R Z6726 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4621 u106 106),Z7815,(R u94 Z707 94)⟩,⟨Z1885,Z5461,Z1885,Z1885⟩,⟨(R u102 Z2787 102),(R Z6124 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3553,Z6898,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z6933,(R u65 Z19 65)⟩,⟨(R u15 Z739 15),(R Z4668 u106 106),Z7851,(R u15 Z739 15)⟩,⟨(R u102 Z1959 102),Z5508,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2855,Z6163,Z2855,Z2855⟩⟩,⟨⟨Z189,Z3808,(R Z7116 u92 92),Z189⟩,⟨Z1063,Z4847,Z1063,Z1063⟩,⟨(R Z2214 u44 44),(R Z5733 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),Z6340,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4064,(R Z7282 u82 82),(R u104 Z397 104)⟩,⟨Z1366,(R Z4995 u106 106),Z1366,Z1366⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5850 u106 106),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u94 Z3219 94),Z6664,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z595,Z4468,Z7630,Z595⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z5145,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R u113 Z2636 113),(R Z6034 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3393,Z6764,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,(R Z6976 u92 92),(R u1 Z37 1)⟩,⟨(R u79 Z757 79),(R Z4710 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2009 104),Z5630,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6202 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z244,Z3849,Z7167,Z244⟩,⟨(R Z1150 u24 24),(R Z4879 u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2276,Z5751,Z2276,Z2276⟩,⟨Z3099,(R Z6458 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z446 65),Z4146,(R Z7341 u92 92),(R u65 Z446 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5018,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2514 49),Z5882,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),(R Z6684 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4513,(R (R Z7679 u44 44) u92 92),(R u15 Z630 15)⟩,⟨Z1797,(R (R Z5174 u106 106) u112 112),Z1797,Z1797⟩,⟨(R u84 Z2688 84),Z6072,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3454,(R (R Z6824 u44 44) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,(R Z7028 u44 44),(R u1 Z91 1)⟩,⟨(R u79 Z790 79),Z4745,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2087,(R Z5659 u112 112),Z2087,Z2087⟩,⟨(R u113 Z2955 113),(R Z6227 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R Z7194 u82 82),(R u15 Z309 15)⟩,⟨(R u88 Z1216 88),Z4901,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2315,(R Z5783 u112 112),Z2315,Z2315⟩,⟨(R u63 Z3128 63),Z6580,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z486,Z4188,(R (R Z7429 u44 44) u92 92),Z486⟩,⟨Z1499,(R Z5047 u112 112),Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R Z5964 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),Z6707,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z686,Z4550,(R Z7789 u44 44),Z686⟩,⟨(R u104 Z1849 104),Z5441,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2732 113),Z6099,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3500,(R Z6877 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z7051 u82 82),Z141⟩,⟨(R u84 Z948 84),Z4802,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2142,Z5709,Z2142,Z2142⟩,⟨(R Z2991 u26 26),Z6284,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z353,Z4012,(R (R Z7230 u82 82) u92 92),Z353⟩,⟨(R u90 Z1267 90),Z4956,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2349,(R Z5833 u112 112),Z2349,Z2349⟩,⟨Z3194,(R Z6611 u44 44),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z544 79),Z4364,Z7486,(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5100,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6012 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3319,(R Z6731 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u94 Z711 94),Z4632,(R Z7835 u44 44),(R u94 Z711 94)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z5466 u106 106),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2806,Z6138,Z2806,Z2806⟩,⟨Z3561,(R Z6904 u82 82),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z6941 u44 44),(R u65 Z23 65)⟩,⟨(R u79 Z744 79),(R Z4678 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5600,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2881 u24 24),(R Z6170 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,Z7144,(R u1 Z206 1)⟩,⟨(R Z1071 u86 86),(R Z4852 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2223,(R Z5737 u106 106),Z2223,Z2223⟩,⟨(R u127 Z3062 127),Z6347,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4093 u106 106),(R (R Z7286 u44 44) u82 82),(R u1 Z408 1)⟩,⟨Z1387,Z5002,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5856,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3224,Z6669,Z3224,Z3224⟩⟩,⟨⟨Z606,Z4484,(R (R Z7655 u44 44) u92 92),Z606⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z5150 u106 106),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2655,Z6040,Z2655,Z2655⟩,⟨Z3399,(R Z6781 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R Z6980 u92 92),(R u1 Z41 1)⟩,⟨(R u15 Z761 15),(R Z4720 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2029,(R Z5636 u106 106),Z2029,Z2029⟩,⟨Z2912,(R Z6211 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u22 Z261 22),Z3863,Z7171,(R u22 Z261 22)⟩,⟨Z1155,(R (R Z4885 u106 106) u112 112),Z1155,Z1155⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5764 u112 112),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3109,(R (R Z6475 u44 44) u92 92),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z452 65),Z4160,(R Z7383 u44 44),(R u65 Z452 65)⟩,⟨(R Z1469 u30 30),Z5030,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z5922,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3253 127),Z6690,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4526 u106 106),(R Z7683 u92 92),(R u79 Z645 79)⟩,⟨Z1809,(R Z5179 u112 112),Z1809,Z1809⟩,⟨(R u84 Z2692 84),(R Z6082 u44 44),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3460,(R Z6828 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,Z7032,(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4750,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2105 u33 33),(R Z5665 u106 106),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2965,(R Z6232 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z318 15),Z3930,(R Z7199 u82 82),(R u15 Z318 15)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4908,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2326,Z5787,Z2326,Z2326⟩,⟨(R u127 Z3151 127),Z6587,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4326,(R Z7433 u92 92),(R u90 Z497 90)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5052 u112 112),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨Z2541,Z5980,Z2541,Z2541⟩,⟨(R u63 Z3271 63),Z6712,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4572,Z7793,(R Z694 u30 30)⟩,⟨Z1853,(R Z5450 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2743 113),(R Z6104 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3527,Z6881,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3761,(R Z7070 u92 92),(R Z165 u20 20)⟩,⟨(R u84 Z952 84),Z4810,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2146,(R Z5713 u112 112),Z2146,Z2146⟩,⟨Z3002,Z6290,Z3002,Z3002⟩⟩,⟨⟨(R Z375 u40 40),(R Z4024 u106 106),(R (R Z7235 u82 82) u92 92),(R Z375 u40 40)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4963,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2355,Z5837,Z2355,Z2355⟩,⟨(R Z3201 u30 30),Z6620,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),Z4424,Z7603,(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5120 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z6018,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,Z6746,Z3326,Z3326⟩⟩,⟨⟨(R u94 Z716 94),Z4640,Z7839,(R u94 Z716 94)⟩,⟨(R u102 Z1899 102),(R Z5484 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),Z6147,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3581,(R (R Z6912 u44 44) u82 82),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,Z6917,(R u1 Z4 1)⟩,⟨(R u15 Z728 15),(R Z4654 u106 106),(R Z7844 u44 44),(R u15 Z728 15)⟩,⟨Z1911,(R Z5493 u106 106),Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z6154,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z176,Z3767,Z7101,Z176⟩,⟨(R u84 Z1006 84),(R Z4834 u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2159 u44 44),Z5726,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3018,Z6314,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z382 88),(R Z4036 u112 112),(R Z7262 u82 82),(R u88 Z382 88)⟩,⟨Z1343,Z4983,Z1343,Z1343⟩,⟨Z2367,(R (R Z5843 u106 106) u112 112),Z2367,Z2367⟩,⟨(R u94 Z3210 94),(R Z6655 u44 44),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z568,(R Z4444 u106 106),Z7621,Z568⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5134 u112 112),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2622 113),Z6024,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3353,(R Z6755 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,Z6962,(R u65 Z29 65)⟩,⟨(R u79 Z749 79),(R Z4694 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1990,(R Z5610 u106 106),Z1990,Z1990⟩,⟨Z2886,(R Z6182 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z221 65),Z3830,Z7160,(R u65 Z221 65)⟩,⟨(R u22 Z1083 22),Z4858,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2231,Z5744,Z2231,Z2231⟩,⟨Z3080,(R Z6432 u44 44),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z423 1),Z4120,(R Z7291 u82 82),(R u1 Z423 1)⟩,⟨Z1393,(R Z5008 u112 112),Z1393,Z1393⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5864 u112 112),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3238 63),(R Z6675 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4500 u112 112),(R Z7664 u92 92),(R Z616 u92 92)⟩,⟨Z1783,Z5156,Z1783,Z1783⟩,⟨(R Z2671 u20 20),(R Z6054 u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3420,Z6791,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,Z7013,(R u65 Z62 65)⟩,⟨(R u15 Z766 15),Z4732,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5647 u112 112),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u49 Z2932 49),(R Z6218 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3875,(R Z7182 u82 82),(R u102 Z288 102)⟩,⟨(R u88 Z1162 88),Z4893,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z5771 u106 106),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3121 u92 92),(R Z6484 u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z477,Z4172,Z7393,Z477⟩,⟨(R u94 Z1480 94),(R Z5037 u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2529 113),Z5955,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),Z6698,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4536,(R Z7771 u44 44),(R u79 Z657 79)⟩,⟨Z1817,(R Z5188 u112 112),Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6089,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3488,(R Z6869 u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R Z7038 u82 82),(R u65 Z118 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4761 u106 106),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2122,(R Z5690 u106 106),Z2122,Z2122⟩,⟨Z2977,Z6264,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z335 79),Z3990,(R Z7221 u82 82),(R u79 Z335 79)⟩,⟨(R Z1256 u26 26),(R Z4917 u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2340,(R Z5820 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3163 127),Z6595,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4344 u106 106),Z7475,(R u15 Z518 15)⟩,⟨(R u94 Z1542 94),Z5090,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2546 49),Z5996,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),Z6718,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4581,Z7807,(R u94 Z703 94)⟩,⟨Z1864,(R Z5457 u106 106),Z1864,Z1864⟩,⟨Z2755,Z6118,Z2755,Z2755⟩,⟨Z3540,Z6895,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z6929,(R u1 Z9 1)⟩,⟨(R u15 Z734 15),(R (R Z4660 u106 106) u112 112),(R Z7848 u44 44),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5505 u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2849 127),Z6159,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 Z184 84),Z3794,(R (R Z7113 u44 44) u92 92),(R u84 Z184 84)⟩,⟨(R u22 Z1025 22),(R Z4842 u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2210 u44 44),Z5730,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3045 127),(R Z6332 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4045,(R (R Z7278 u44 44) u82 82),(R u104 Z392 104)⟩,⟨Z1355,Z4990,Z1355,Z1355⟩,⟨(R u102 Z2383 102),(R (R Z5847 u106 106) u112 112),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3215,Z6660,Z3215,Z3215⟩⟩,⟨⟨(R Z588 u44 44),Z4460,(R Z7626 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6030,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3375,(R Z6761 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z6969,(R u65 Z34 65)⟩,⟨(R u79 Z753 79),Z4706,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2004 104),Z5616,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2897 104),(R Z6198 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3843,(R Z7164 u44 44),(R u65 Z232 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z4865,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2238,(R Z5748 u112 112),Z2238,Z2238⟩,⟨(R Z3092 u44 44),Z6440,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4140,Z7298,(R u65 Z437 65)⟩,⟨Z1413,Z5013,Z1413,Z1413⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5870 u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3244 63),(R Z6680 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4508,(R Z7676 u92 92),(R u15 Z620 15)⟩,⟨(R Z1789 u33 33),Z5171,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u84 Z2682 84),Z6068,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3439,Z6817,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3688,Z7025,Z88⟩,⟨(R u79 Z786 79),Z4739,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,Z5652,Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R Z6223 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3879,(R Z7189 u82 82),(R u15 Z302 15)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4898 u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2303,(R Z5779 u112 112),Z2303,Z2303⟩,⟨(R u63 Z3125 63),Z6571,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4180,Z7414,(R Z483 u26 26)⟩,⟨Z1490,(R Z5041 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2533 113),Z5960,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3263 127),Z6703,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,Z4544,Z7786,Z669⟩,⟨Z1828,Z5192,Z1828,Z1828⟩,⟨Z2724,Z6094,Z2724,Z2724⟩,⟨Z3495,(R Z6874 u44 44),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R (R Z7048 u44 44) u82 82),(R u65 Z129 65)⟩,⟨(R Z939 u20 20),Z4766,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2134 u106 106),(R Z5703 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2988 u26 26),Z6278,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4004,(R Z7225 u82 82),(R u79 Z344 79)⟩,⟨(R u90 Z1262 90),Z4953,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2345,(R Z5828 u112 112),Z2345,Z2345⟩,⟨Z3175,Z6600,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),(R Z4356 u112 112),Z7483,(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5095 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),Z6007,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R Z3316 u112 112),Z6727,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z708,(R Z4622 u106 106),Z7817,Z708⟩,⟨Z1886,Z5462,Z1886,Z1886⟩,⟨(R u102 Z2793 102),Z6134,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3555,Z6899,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z6934 u92 92),(R u65 Z20 65)⟩,⟨(R u15 Z741 15),(R Z4670 u106 106),Z7852,(R u15 Z741 15)⟩,⟨(R u102 Z1960 102),Z5588,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2859,Z6164,Z2859,Z2859⟩⟩,⟨⟨Z194,Z3810,(R Z7117 u92 92),Z194⟩,⟨Z1064,Z4848,Z1064,Z1064⟩,⟨Z2217,(R (R Z5734 u106 106) u112 112),Z2217,Z2217⟩,⟨(R u127 Z3056 127),Z6342,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4076,(R (R Z7283 u44 44) u82 82),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1367,(R Z4998 u112 112),Z1367,Z1367⟩,⟨Z2401,(R Z5851 u106 106),Z2401,Z2401⟩,⟨(R u94 Z3221 94),Z6666,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z600,Z4470,Z7631,Z600⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z5146,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨Z2645,(R Z6035 u82 82),Z2645,Z2645⟩,⟨Z3394,Z6773,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R (R Z6977 u44 44) u92 92),(R u1 Z38 1)⟩,⟨Z758,(R Z4712 u112 112),Z758,Z758⟩,⟨(R u104 Z2010 104),(R Z5633 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2903 88),(R Z6203 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z247,Z3854,Z7168,Z247⟩,⟨(R Z1151 u24 24),Z4880,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2277,Z5752,Z2277,Z2277⟩,⟨Z3100,(R Z6460 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z447 65),Z4148,(R Z7365 u44 44),(R u65 Z447 65)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5019,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2515 49),(R Z5886 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R Z6686 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4516,(R (R Z7680 u44 44) u92 92),(R u15 Z632 15)⟩,⟨Z1799,(R Z5175 u106 106),Z1799,Z1799⟩,⟨(R u84 Z2689 84),Z6078,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3455,(R Z6825 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3704,(R Z7029 u44 44),(R u1 Z92 1)⟩,⟨(R Z810 u112 112),(R Z4747 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2095,Z5660,Z2095,Z2095⟩,⟨(R u113 Z2956 113),(R Z6228 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3885,(R Z7196 u82 82),(R u15 Z314 15)⟩,⟨(R u88 Z1217 88),Z4902,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2318,(R Z5784 u112 112),Z2318,Z2318⟩,⟨(R u63 Z3136 63),(R Z6583 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4320,(R Z7430 u92 92),(R u90 Z488 90)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5048,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2537 113),Z5967,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),Z6708,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z689,Z4552,(R Z7790 u44 44),Z689⟩,⟨(R u104 Z1850 104),Z5443,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2733 113),Z6100,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3503,Z6878,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z159,Z3758,(R Z7052 u82 82),Z159⟩,⟨(R u84 Z949 84),Z4803,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2143,(R Z5710 u106 106),Z2143,Z2143⟩,⟨Z2992,Z6286,Z2992,Z2992⟩⟩,⟨⟨Z354,Z4018,(R (R Z7232 u82 82) u92 92),Z354⟩,⟨(R u90 Z1268 90),Z4958,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2351,(R Z5834 u112 112),Z2351,Z2351⟩,⟨Z3198,Z6615,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z545 79),Z4366,Z7488,(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5101,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),Z6014,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3320,(R Z6736 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u94 Z713 94),(R Z4634 u112 112),(R Z7836 u44 44),(R u94 Z713 94)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z5469 u112 112),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u63 Z2808 63),Z6139,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3575,(R (R Z6905 u82 82) u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,Z6942,(R u65 Z24 65)⟩,⟨(R u79 Z745 79),(R Z4680 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1970 102),(R Z5601 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6171 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z207 1),Z3826,Z7149,(R u1 Z207 1)⟩,⟨(R Z1072 u86 86),Z4853,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2224,(R Z5739 u112 112),Z2224,Z2224⟩,⟨(R u127 Z3063 127),Z6415,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4104,(R Z7287 u82 82),(R u1 Z414 1)⟩,⟨(R Z1388 u92 92),Z5004,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5857 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),Z6670,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z609,(R Z4488 u106 106),(R Z7657 u92 92),Z609⟩,⟨Z1765,Z5152,Z1765,Z1765⟩,⟨Z2658,Z6042,Z2658,Z2658⟩,⟨Z3412,Z6784,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3666,(R Z6981 u92 92),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u15 Z762 15),Z4724,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5637 u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u49 Z2920 49),(R Z6212 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u22 Z264 22),Z3866,Z7172,(R u22 Z264 22)⟩,⟨(R u88 Z1156 88),(R Z4886 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2290 u106 106) u112 112),Z5766,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3111,(R (R Z6476 u44 44) u92 92),Z3111,Z3111⟩⟩,⟨⟨Z455,(R Z4162 u106 106),Z7386,Z455⟩,⟨(R Z1470 u30 30),Z5031,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2525 113),Z5930,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z6691,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4528 u106 106),(R Z7684 u92 92),(R u79 Z646 79)⟩,⟨Z1812,(R Z5183 u112 112),Z1812,Z1812⟩,⟨(R u84 Z2693 84),(R Z6083 u44 44),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3462,(R Z6851 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7033,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4753,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2107 u33 33),(R Z5668 u112 112),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2966,Z6234,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z320 15),(R Z3946 u106 106),(R Z7201 u82 82),(R u15 Z320 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4910,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2327,Z5788,Z2327,Z2327⟩,⟨(R u127 Z3152 127),Z6588,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4328,Z7458,(R u90 Z499 90)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5053 u112 112),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2542 49),(R Z5982 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),Z6713,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4574 u112 112),Z7794,(R Z695 u30 30)⟩,⟨Z1854,Z5451,Z1854,Z1854⟩,⟨(R u113 Z2744 113),Z6106,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3528,Z6883,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3762,Z7078,(R Z166 u20 20)⟩,⟨Z961,Z4812,Z961,Z961⟩,⟨(R u34 Z2153 34),Z5714,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u90 Z3004 90),Z6291,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4028,(R (R Z7236 u82 82) u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1324 90),Z4964,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2358,(R Z5838 u106 106),Z2358,Z2358⟩,⟨(R Z3202 u30 30),Z6623,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),Z4426,Z7604,(R u79 Z556 79)⟩,⟨Z1606,Z5124,Z1606,Z1606⟩,⟨(R u49 Z2598 49),Z6019,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,Z6747,Z3327,Z3327⟩⟩,⟨⟨(R u94 Z717 94),Z4644,Z7840,(R u94 Z717 94)⟩,⟨(R u102 Z1900 102),Z5487,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2820 63),Z6148,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3582,(R Z6913 u82 82),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,Z6923,(R u1 Z5 1)⟩,⟨(R u15 Z730 15),(R Z4656 u106 106),(R Z7845 u44 44),(R u15 Z730 15)⟩,⟨Z1912,(R Z5495 u112 112),Z1912,Z1912⟩,⟨(R u127 Z2840 127),Z6155,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u84 Z177 84),Z3773,Z7106,(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4835,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2189,Z5727,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6316,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4038,(R Z7263 u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1344,(R Z4984 u106 106),Z1344,Z1344⟩,⟨(R Z2369 u38 38),(R Z5844 u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u94 Z3212 94),(R Z6656 u44 44),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z573,Z4452,Z7622,Z573⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5135,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2623 113),Z6026,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3355,(R Z6758 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,Z6965,(R u65 Z30 65)⟩,⟨(R u79 Z750 79),(R Z4696 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1998 u40 40),(R Z5613 u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 Z2888 104),(R Z6184 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z225 65),Z3831,Z7161,(R u65 Z225 65)⟩,⟨(R u22 Z1086 22),(R Z4861 u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2235,Z5745,Z2235,Z2235⟩,⟨Z3082,Z6434,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z424 1),Z4130,(R Z7292 u82 82),(R u1 Z424 1)⟩,⟨Z1400,Z5009,Z1400,Z1400⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5865 u112 112),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3239 63),(R Z6676 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z617 u92 92),Z4502,(R (R Z7673 u44 44) u92 92),(R Z617 u92 92)⟩,⟨(R Z1786 u33 33),(R Z5165 u106 106),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R Z2672 u20 20),(R Z6056 u92 92),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3432,(R Z6813 u44 44),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,(R Z7022 u44 44),(R u65 Z63 65)⟩,⟨(R u15 Z767 15),Z4733,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5648 u112 112),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u113 Z2940 113),(R Z6219 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3876,(R (R Z7183 u44 44) u82 82),(R u102 Z291 102)⟩,⟨Z1167,(R Z4894 u112 112),Z1167,Z1167⟩,⟨Z2295,(R Z5772 u106 106),Z2295,Z2295⟩,⟨(R Z3122 u92 92),(R Z6486 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4174 u112 112),Z7395,(R Z480 u26 26)⟩,⟨(R u94 Z1481 94),(R (R Z5038 u106 106) u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2530 113),Z5956,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),Z6699,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4538 u112 112),(R Z7782 u44 44),(R u79 Z658 79)⟩,⟨Z1818,(R Z5189 u112 112),Z1818,Z1818⟩,⟨(R u49 Z2712 49),Z6090,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3489,Z6870,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R Z7040 u82 82),(R u65 Z126 65)⟩,⟨Z917,Z4763,Z917,Z917⟩,⟨(R Z2130 u106 106),(R Z5691 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2979,Z6272,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z340 79),Z3992,(R (R Z7222 u44 44) u82 82),(R u79 Z340 79)⟩,⟨(R Z1257 u26 26),Z4918,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2342,(R Z5821 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z6596,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4348,(R Z7479 u44 44),(R u15 Z519 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5091,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z5999,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3294 127),(R Z6719 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z704,Z4584,(R Z7810 u44 44),Z704⟩,⟨(R Z1868 u98 98),Z5458,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u22 Z2768 22),Z6120,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3542,(R Z6896 u44 44),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z6930,(R u1 Z12 1)⟩,⟨(R u15 Z735 15),(R Z4662 u106 106),Z7849,(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5506,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2850 127),Z6160,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u84 Z186 84),Z3799,(R Z7114 u92 92),(R u84 Z186 84)⟩,⟨Z1037,(R Z4845 u112 112),Z1037,Z1037⟩,⟨(R Z2211 u44 44),Z5731,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3049 127),Z6334,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4046,(R Z7279 u82 82),(R u88 Z393 88)⟩,⟨Z1361,Z4991,Z1361,Z1361⟩,⟨Z2384,(R (R Z5848 u106 106) u112 112),Z2384,Z2384⟩,⟨(R u94 Z3216 94),Z6662,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z590 u44 44),Z4464,Z7627,(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5143,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6031,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3380,(R Z6762 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z6970,Z35⟩,⟨(R u79 Z754 79),Z4708,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2006 104),Z5626,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2898 88),(R Z6199 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R Z7165 u44 44),(R u65 Z237 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z4866,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2240,(R Z5749 u112 112),Z2240,Z2240⟩,⟨(R Z3094 u44 44),Z6446,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4142,Z7305,(R u65 Z440 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5014 u106 106),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2509 49),(R Z5871 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),(R Z6682 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4510,(R Z7677 u92 92),(R u15 Z621 15)⟩,⟨(R Z1791 u33 33),(R Z5172 u106 106),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u84 Z2683 84),Z6070,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3451,(R Z6820 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3697,Z7026,(R u1 Z89 1)⟩,⟨(R u79 Z787 79),Z4740,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2084,Z5653,Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R Z6224 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3880,(R (R Z7190 u82 82) u92 92),(R u15 Z305 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4899 u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2304,Z5781,Z2304,Z2304⟩,⟨(R u63 Z3126 63),Z6572,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4184,Z7420,(R Z484 u26 26)⟩,⟨Z1491,(R Z5043 u112 112),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R Z5962 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),Z6704,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,Z4546,(R Z7787 u44 44),Z671⟩,⟨(R u34 Z1834 34),Z5432,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2727 113),Z6095,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3496,(R Z6875 u44 44),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,(R Z7049 u82 82),(R u65 Z130 65)⟩,⟨(R Z940 u20 20),Z4767,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2135,(R Z5704 u112 112),Z2135,Z2135⟩,⟨(R Z2989 u26 26),Z6280,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4006,(R Z7226 u82 82),(R u79 Z346 79)⟩,⟨(R u90 Z1264 90),Z4954,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2347,Z5829,Z2347,Z2347⟩,⟨Z3177,Z6607,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z539 79),Z4358,Z7484,(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5098 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6008,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3317,Z6728,Z3317,Z3317⟩⟩,⟨⟨(R u94 Z709 94),(R Z4624 u106 106),(R Z7833 u44 44),(R u94 Z709 94)⟩,⟨Z1887,Z5463,Z1887,Z1887⟩,⟨(R u102 Z2796 102),Z6135,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3559,Z6900,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z6937,(R u65 Z21 65)⟩,⟨(R u79 Z742 79),(R Z4672 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5594 u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2860,Z6166,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R Z7140 u44 44),(R u1 Z200 1)⟩,⟨Z1065,Z4849,Z1065,Z1065⟩,⟨Z2218,(R Z5735 u106 106),Z2218,Z2218⟩,⟨(R u127 Z3057 127),Z6344,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4078,(R (R Z7284 u44 44) u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1381,Z4999,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5852 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3222 94),Z6667,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z602,Z4472,Z7632,Z602⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z5147,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨Z2647,(R Z6036 u82 82),Z2647,Z2647⟩,⟨Z3395,(R Z6774 u44 44),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3661,(R Z6978 u92 92),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u15 Z759 15),(R Z4716 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2013 104),(R (R Z5634 u106 106) u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6204 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u22 Z250 22),Z3860,Z7169,(R u22 Z250 22)⟩,⟨(R Z1153 u24 24),Z4882,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2278,(R Z5761 u106 106),Z2278,Z2278⟩,⟨Z3105,(R Z6472 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z449 65),Z4152,Z7368,(R u65 Z449 65)⟩,⟨Z1447,Z5020,Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R Z5887 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),(R Z6687 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4522,(R (R Z7681 u44 44) u92 92),(R u15 Z633 15)⟩,⟨Z1800,(R Z5176 u106 106),Z1800,Z1800⟩,⟨Z2690,Z6079,Z2690,Z2690⟩,⟨Z3456,(R Z6826 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R Z7030 u44 44),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4748,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2096,Z5661,Z2096,Z2096⟩,⟨(R u113 Z2958 113),(R Z6230 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3886,(R (R Z7197 u44 44) u82 82),(R u15 Z315 15)⟩,⟨(R u88 Z1218 88),Z4903,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2319,(R Z5785 u112 112),Z2319,Z2319⟩,⟨(R u63 Z3138 63),(R Z6584 u44 44),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4322,(R Z7431 u92 92),(R u90 Z491 90)⟩,⟨(R u94 Z1529 94),Z5050,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2538 113),Z5968,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),Z6710,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4562 u106 106),Z7791,(R Z692 u30 30)⟩,⟨(R u104 Z1851 104),(R Z5447 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2738 113),(R Z6102 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,Z6879,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3759,Z7066,(R Z162 u20 20)⟩,⟨(R u84 Z950 84),(R Z4806 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u34 Z2144 34),Z5711,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u90 Z2995 90),Z6287,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z364,Z4020,(R (R (R Z7233 u44 44) u82 82) u92 92),Z364⟩,⟨Z1287,(R Z4959 u106 106),Z1287,Z1287⟩,⟨Z2352,Z5835,Z2352,Z2352⟩,⟨(R Z3199 u30 30),Z6616,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),Z4368,(R (R Z7573 u44 44) u92 92),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5116,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2593 u82 82) u98 98),Z6015,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3323,Z6742,Z3323,Z3323⟩⟩,⟨⟨(R u94 Z714 94),(R Z4636 u112 112),Z7837,(R u94 Z714 94)⟩,⟨(R (R Z1896 u33 33) u38 38),Z5471,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u63 Z2811 63),Z6140,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3578,(R Z6908 u82 82),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,Z6943,(R u65 Z25 65)⟩,⟨(R u79 Z746 79),Z4684,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5604 u112 112),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6172 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z211 1),Z3827,Z7151,(R u1 Z211 1)⟩,⟨(R Z1074 u86 86),(R Z4855 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2225,Z5740,Z2225,Z2225⟩,⟨Z3068,Z6416,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z415 1),(R Z4106 u112 112),(R Z7288 u82 82),(R u1 Z415 1)⟩,⟨(R Z1389 u92 92),(R Z5005 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5859 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),Z6671,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4492,(R Z7658 u92 92),(R Z612 u92 92)⟩,⟨Z1770,(R Z5153 u112 112),Z1770,Z1770⟩,⟨Z2664,Z6043,Z2664,Z2664⟩,⟨Z3413,(R Z6788 u44 44),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R Z7004 u44 44),(R u1 Z43 1)⟩,⟨(R u15 Z763 15),Z4726,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5639 u112 112),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2921 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3868,(R Z7173 u82 82),(R Z269 u38 38)⟩,⟨(R u88 Z1158 88),(R Z4887 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z5768 u106 106),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3114,(R Z6478 u92 92),Z3114,Z3114⟩⟩,⟨⟨Z459,(R Z4164 u106 106),(R Z7388 u44 44),Z459⟩,⟨(R Z1471 u30 30),(R Z5032 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2526 113),(R Z5934 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),Z6692,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4530,(R Z7685 u92 92),(R u79 Z647 79)⟩,⟨Z1813,Z5185,Z1813,Z1813⟩,⟨Z2694,(R Z6084 u44 44),Z2694,Z2694⟩,⟨Z3464,Z6852,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,Z7034,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4756,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2108 u33 33),Z5669,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2968,Z6244,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z328 79),Z3976,(R (R Z7215 u82 82) u92 92),(R u79 Z328 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4913,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2328,(R Z5817 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3153 127),Z6591,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4332,Z7459,(R u90 Z502 90)⟩,⟨(R u94 Z1536 94),Z5054,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2543 49),(R Z5984 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),(R Z6714 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4576 u112 112),Z7796,(R Z696 u30 30)⟩,⟨(R u104 Z1861 104),Z5453,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2745 113),Z6108,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3531,(R Z6884 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3763,Z7079,(R Z167 u20 20)⟩,⟨Z969,Z4827,Z969,Z969⟩,⟨(R u34 Z2154 34),Z5715,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u90 Z3006 90),Z6292,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4030,(R (R Z7237 u82 82) u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4965,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2360,(R (R Z5839 u106 106) u112 112),Z2360,Z2360⟩,⟨(R Z3203 u30 30),Z6627,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4428,Z7609,(R u79 Z557 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5125,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2607 49),Z6020,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3328,(R Z6749 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z719,Z4648,Z7841,Z719⟩,⟨(R u102 Z1901 102),(R (R Z5490 u106 106) u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2823 63),(R Z6150 u44 44),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3585,(R Z6914 u82 82),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,Z6926,(R u1 Z6 1)⟩,⟨(R u15 Z731 15),(R (R Z4657 u106 106) u112 112),(R Z7846 u44 44),(R u15 Z731 15)⟩,⟨Z1923,(R Z5503 u112 112),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6156,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 Z181 84),Z3774,(R Z7109 u92 92),(R u84 Z181 84)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4836,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2203,(R Z5728 u112 112),Z2203,Z2203⟩,⟨(R u63 Z3025 63),Z6320,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z390,Z4040,(R Z7264 u82 82),Z390⟩,⟨Z1349,(R Z4987 u112 112),Z1349,Z1349⟩,⟨(R Z2370 u38 38),(R Z5845 u106 106),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u94 Z3213 94),Z6658,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z579,(R Z4454 u112 112),(R Z7624 u44 44),Z579⟩,⟨(R u94 Z1648 94),Z5138,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u113 Z2624 113),Z6027,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3357,(R (R Z6759 u44 44) u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z6966 u44 44),(R u65 Z31 65)⟩,⟨(R u79 Z751 79),Z4700,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2001 u40 40),Z5614,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2892 88),(R (R Z6186 u82 82) u92 92),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z226 65),Z3832,Z7162,(R u65 Z226 65)⟩,⟨(R u22 Z1095 22),Z4863,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2236,Z5746,Z2236,Z2236⟩,⟨Z3086,Z6436,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z426 1),Z4132,Z7294,(R u1 Z426 1)⟩,⟨Z1401,Z5010,Z1401,Z1401⟩,⟨(R Z2477 u44 44),Z5868,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3241 63),(R Z6678 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z618,Z4504,(R Z7674 u92 92),Z618⟩,⟨(R Z1787 u33 33),Z5166,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2673 u20 20),Z6066,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3434,Z6814,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,Z7023,(R u65 Z66 65)⟩,⟨(R u15 Z768 15),Z4736,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5649 u112 112),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6220 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3877,(R Z7184 u82 82),(R Z294 u86 86)⟩,⟨Z1168,Z4895,Z1168,Z1168⟩,⟨Z2300,(R Z5773 u106 106),Z2300,Z2300⟩,⟨(R Z3123 u92 92),(R Z6488 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z481,(R Z4176 u112 112),Z7397,Z481⟩,⟨(R u94 Z1482 94),(R Z5039 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2531 113),Z5958,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),Z6700,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4540 u112 112),Z7783,(R u79 Z659 79)⟩,⟨(R u34 Z1821 34),Z5190,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2717 49),Z6091,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3491,Z6872,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R (R Z7041 u82 82) u92 92),(R u65 Z127 65)⟩,⟨Z937,(R Z4764 u112 112),Z937,Z937⟩,⟨(R Z2131 u106 106),(R Z5694 u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2986,(R Z6275 u44 44),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z341 79),Z4000,(R Z7223 u82 82),(R u79 Z341 79)⟩,⟨(R Z1259 u26 26),Z4919,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2343,(R Z5822 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z6598,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4352,(R Z7480 u44 44),(R u15 Z524 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5092,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2548 49),Z6000,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),Z6722,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4588,Z7814,(R u94 Z705 94)⟩,⟨Z1871,(R Z5460 u112 112),Z1871,Z1871⟩,⟨(R Z2774 u38 38),(R Z6122 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3543,Z6897,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3615,Z6931,(R (R u1 Z18 1) u33 33)⟩,⟨(R u15 Z737 15),(R Z4664 u106 106),Z7850,(R u15 Z737 15)⟩,⟨(R u102 Z1958 102),Z5507,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2852 127),Z6162,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u84 Z187 84),Z3800,(R Z7115 u92 92),(R u84 Z187 84)⟩,⟨Z1038,Z4846,Z1038,Z1038⟩,⟨(R Z2212 u44 44),(R Z5732 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),Z6338,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4048,(R Z7281 u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1364,Z4992,Z1364,Z1364⟩,⟨(R u102 Z2394 102),(R (R Z5849 u106 106) u112 112),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u94 Z3218 94),Z6663,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z593,Z4466,Z7629,Z593⟩,⟨(R u34 Z1727 34),(R Z5144 u112 112),(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u113 Z2635 113),Z6032,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3392,(R Z6763 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R Z6974 u92 92),(R u1 Z36 1)⟩,⟨(R u79 Z755 79),(R Z4709 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2007 104),(R Z5628 u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2899 104),(R Z6200 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R Z7166 u44 44),(R u65 Z239 65)⟩,⟨Z1129,Z4867,Z1129,Z1129⟩,⟨Z2241,Z5750,Z2241,Z2241⟩,⟨(R Z3096 u44 44),Z6448,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4144,(R (R Z7338 u44 44) u92 92),(R u65 Z441 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5017 u112 112),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2511 49),Z5872,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R Z6683 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4512,(R (R Z7678 u44 44) u92 92),(R u15 Z622 15)⟩,⟨Z1796,(R Z5173 u106 106),Z1796,Z1796⟩,⟨Z2687,Z6071,Z2687,Z2687⟩,⟨Z3452,(R Z6823 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3701,(R Z7027 u44 44),(R u1 Z90 1)⟩,⟨(R u79 Z789 79),(R Z4744 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2086,Z5655,Z2086,Z2086⟩,⟨(R u113 Z2953 113),(R Z6226 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R Z7193 u82 82),(R u15 Z308 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4900 u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2313,Z5782,Z2313,Z2313⟩,⟨(R u63 Z3127 63),Z6579,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4186,Z7422,(R Z485 u26 26)⟩,⟨Z1493,Z5044,Z1493,Z1493⟩,⟨(R u113 Z2535 113),(R Z5963 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),Z6706,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z680,Z4548,(R Z7788 u44 44),Z680⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5436 u106 106),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2731 113),Z6098,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3498,(R Z6876 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3746,(R Z7050 u82 82),Z139⟩,⟨(R Z941 u20 20),Z4801,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u34 Z2141 34),Z5705,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z2990 u26 26),Z6283,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z349,Z4008,(R (R Z7229 u82 82) u92 92),Z349⟩,⟨(R u90 Z1265 90),Z4955,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2348,(R Z5832 u112 112),Z2348,Z2348⟩,⟨Z3182,Z6608,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z543 79),Z4360,Z7485,(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5099,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),(R Z6011 u44 44),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,Z6729,Z3318,Z3318⟩⟩,⟨⟨Z710,Z4628,(R Z7834 u44 44),Z710⟩,⟨(R (R Z1892 u33 33) u38 38),Z5465,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R Z2801 u86 86),Z6136,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3560,(R Z6901 u82 82),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z6940,(R u65 Z22 65)⟩,⟨(R u79 Z743 79),Z4676,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5598,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2880 u40 40),Z6168,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3817,Z7141,(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),Z4851,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2219,(R Z5736 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3061 127),Z6346,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,Z4080,(R (R Z7285 u44 44) u82 82),Z406⟩,⟨Z1382,Z5001,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5853 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3223 94),Z6668,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z604,Z4476,(R Z7654 u92 92),Z604⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5149,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2652,Z6038,Z2652,Z2652⟩,⟨Z3397,Z6780,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R Z6979 u92 92),(R u1 Z40 1)⟩,⟨(R u15 Z760 15),(R Z4718 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2022,(R Z5635 u106 106),Z2022,Z2022⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6210 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u22 Z255 22),Z3861,Z7170,(R u22 Z255 22)⟩,⟨(R Z1154 u24 24),(R Z4884 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2288,Z5763,Z2288,Z2288⟩,⟨Z3108,(R (R Z6474 u44 44) u92 92),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z450 65),Z4158,Z7374,(R u65 Z450 65)⟩,⟨(R Z1468 u30 30),(R Z5029 u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2520 49),Z5918,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3252 127),(R Z6688 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4524,(R Z7682 u92 92),(R u15 Z634 15)⟩,⟨Z1808,(R Z5177 u106 106),Z1808,Z1808⟩,⟨(R u84 Z2691 84),Z6080,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3458,(R Z6827 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,Z7031,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4749,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2104 u33 33),Z5662,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2961,(R Z6231 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z317 15),Z3926,(R Z7198 u82 82),(R u15 Z317 15)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4906,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2321,Z5786,Z2321,Z2321⟩,⟨(R u63 Z3140 63),Z6586,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z496,Z4324,(R Z7432 u92 92),Z496⟩,⟨(R u94 Z1530 94),(R Z5051 u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2540 113),Z5970,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),Z6711,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z693,(R Z4564 u106 106),Z7792,Z693⟩,⟨Z1852,Z5449,Z1852,Z1852⟩,⟨(R u113 Z2739 113),(R Z6103 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3506,Z6880,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3760,Z7067,(R Z164 u20 20)⟩,⟨(R u84 Z951 84),(R Z4809 u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u34 Z2145 34),Z5712,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u90 Z2998 90),Z6288,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4022 u106 106),(R (R Z7234 u82 82) u92 92),(R Z374 u24 24)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4962 u112 112),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2354,Z5836,Z2354,Z2354⟩,⟨(R Z3200 u30 30),Z6619,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),Z4422,(R Z7600 u44 44),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5117,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6016,Z2594,Z2594⟩,⟨Z3324,(R Z6743 u44 44),Z3324,Z3324⟩⟩,⟨⟨Z715,Z4638,Z7838,Z715⟩,⟨(R Z1897 u33 33),Z5472,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2814 63),Z6146,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3579,(R Z6911 u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,Z6945,(R u65 Z27 65)⟩,⟨(R u79 Z747 79),Z4688,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,Z5605,Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6174 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z212 1),Z3828,(R Z7158 u44 44),(R u1 Z212 1)⟩,⟨Z1075,Z4856,Z1075,Z1075⟩,⟨Z2229,Z5742,Z2229,Z2229⟩,⟨Z3071,Z6428,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z420 1),(R Z4108 u112 112),(R Z7289 u82 82),(R u1 Z420 1)⟩,⟨(R Z1390 u92 92),Z5006,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5861,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),Z6672,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z614 u92 92),Z4496,(R Z7659 u92 92),(R Z614 u92 92)⟩,⟨Z1771,Z5154,Z1771,Z1771⟩,⟨(R Z2669 u20 20),Z6050,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3417,Z6789,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3670,Z7006,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u15 Z764 15),Z4728,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5640,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2929 49),(R (R Z6215 u44 44) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3873,(R (R Z7176 u82 82) u92 92),(R u102 Z277 102)⟩,⟨(R u88 Z1159 88),(R Z4888 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2292 u106 106),(R Z5769 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3119 u92 92),(R Z6482 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z466,Z4168,(R Z7389 u44 44),Z466⟩,⟨(R u94 Z1478 94),Z5034,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2527 113),Z5942,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),Z6694,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4532,(R Z7686 u92 92),(R u79 Z648 79)⟩,⟨Z1814,Z5186,Z1814,Z1814⟩,⟨Z2700,Z6086,Z2700,Z2700⟩,⟨Z3465,Z6854,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,Z7035,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4757,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2109 u33 33),(R Z5683 u112 112),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2971,(R Z6248 u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z331 79),Z3978,(R Z7218 u82 82),(R u79 Z331 79)⟩,⟨Z1235,(R Z4914 u106 106),Z1235,Z1235⟩,⟨Z2331,(R Z5818 u106 106),Z2331,Z2331⟩,⟨(R u127 Z3154 127),Z6592,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4340,Z7465,(R Z507 u106 106)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5055,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z5994,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u63 Z3274 63),Z6715,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4578,Z7804,(R Z697 u30 30)⟩,⟨(R u104 Z1862 104),Z5454,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2750,Z6110,Z2750,Z2750⟩,⟨Z3536,Z6886,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z172,Z3764,Z7080,Z172⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4828,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2155,Z5716,Z2155,Z2155⟩,⟨(R u90 Z3009 90),(R Z6302 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4032,(R (R Z7260 u44 44) u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z4980,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2361,(R Z5840 u106 106),Z2361,Z2361⟩,⟨Z3208,Z6628,Z3208,Z3208⟩⟩,⟨⟨Z562,Z4432,Z7611,Z562⟩,⟨(R Z1629 u30 30),Z5128,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2610 49),Z6022,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3351,(R Z6751 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z726 15),(R Z4652 u106 106),Z7842,(R u15 Z726 15)⟩,⟨(R u102 Z1905 102),(R Z5491 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2826 63),(R Z6151 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3586,(R Z6915 u82 82),Z3586,Z3586⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39612 ok39612)
