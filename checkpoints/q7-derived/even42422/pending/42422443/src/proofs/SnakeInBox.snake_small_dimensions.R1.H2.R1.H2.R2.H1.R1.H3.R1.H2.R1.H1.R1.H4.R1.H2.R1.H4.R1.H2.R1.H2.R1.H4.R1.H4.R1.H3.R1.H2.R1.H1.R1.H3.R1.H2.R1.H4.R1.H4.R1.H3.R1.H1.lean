import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s26253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 57349) (lf 57349)) (node (lf 1237135) (lf 783712101901647900) (lf 1237135) (lf 1237135)) (node (lf 51132995510293) (lf 891787497708060680) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 1044942872669356080) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731907719) (lf 1116999921515298860) (lf 9731907719) (lf 9731907719)) (node (lf 59926672416781) (lf 1135002771931070510) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332555816989) (lf 1062926485121531916) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553884) (lf 8707773037675025088580) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 9731956877) (lf 1135026965952036954) (lf 9731956877) (lf 9731956877)) (node (lf 8120639543) (lf 1062924286098661384) (lf 8120639543) (lf 8120639543)) (node (lf 7852630117) (lf 8117369114535909539860) (lf 7852630117) (lf 7852630117)) (lf 3293453)) (node (node (lf 88520954912905) (lf 9298140877041540218896) (lf 88520954912905) (lf 88520954912905)) (node (lf 57729259986953) (lf 111057050353720) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 107756703383588) (lf 68727060930605) (lf 68727060930605)) (lf 3195211))) (node (node (node (lf 1204363) (lf 878287699444989976) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 9298113862040845713436) (lf 319523) (lf 319523)) (node (lf 14295802005) (lf 8707745983091911983112) (lf 14295802005) (lf 14295802005)) (node (lf 8121147447) (lf 7305793456577180106802) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476787339) (lf 1135014320159031342) (lf 11476787339) (lf 11476787339)) (node (lf 96218677297294) (lf 981884780768084022) (lf 96218677297294) (lf 96218677297294)) (node (lf 105181121531399715726983196) (lf 8707754992490189996044) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980549869) (lf 9003074066341757288518) (lf 16980549869) (lf 16980549869))) (node (node (lf 14161207443) (lf 8855121781696298680336) (lf 14161207443) (lf 14161207443)) (node (lf 2072763) (lf 1062926485121916940) (lf 2072763) (lf 2072763)) (node (lf 16040927463) (lf 8560172037099036901396) (lf 16040927463) (lf 16040927463)) (lf 3490077)) (node (node (lf 12550627475) (lf 774702703623634968) (lf 12550627475) (lf 12550627475)) (node (lf 6241738765) (lf 990902975072010314) (lf 6241738765) (lf 6241738765)) (node (lf 1135039063399366828) (lf 1062958370958917668) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3408215))) (node (node (node (lf 4630814725) (lf 1116999920173121560) (lf 4630814725) (lf 4630814725)) (node (lf 15637733513) (lf 8855274919476792344620) (lf 15637733513) (lf 15637733513)) (node (lf 135804116164807) (lf 7305577262904345001996) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515448) (lf 8560235103986494619698) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86321394720907) (lf 107214866743354) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816619585683) (lf 1117009263874179144) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827023) (lf 81367081975828) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 9003074085033454960744) (lf 2105583) (lf 2105583))) (node (node (lf 117108257235077) (lf 7822194185559232315408) (lf 117108257235077) (lf 117108257235077)) (node (lf 680003) (lf 6375800868) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 8707854076080038838292) (lf 66528037642313) (lf 66528037642313)) (lf 3195179)) (node (node (lf 121506572230805) (lf 8855256894083166552088) (lf 121506572230805) (lf 121506572230805)) (node (lf 13893165199) (lf 5460866824533992112136) (lf 13893165199) (lf 13893165199)) (node (lf 62129722695729) (lf 8117450189224807006246) (lf 62129722695729) (lf 62129722695729)) (lf 3260771))) (node (node (node (lf 11208351879) (lf 1116999920441557020) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 8855419034664868462636) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510733439179) (lf 1044912086343516172) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 1098987168514752568) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745239183) (lf 1080977173353726030) (lf 11745239183) (lf 11745239183)) (node (lf 1387172460663029780) (lf 9150666041026793046100) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1876163) (lf 8707628896098669903892) (lf 1876163) (lf 1876163)) (lf 2105597)) (node (node (lf 12282159251) (lf 9150404794865009737744) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 945849386612178986) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 107756703318052) (lf 7315742763) (lf 7315742763)) (lf 3506491)) (node (node (lf 270359) (lf 1080947480969609240) (lf 270359) (lf 270359)) (node (lf 118211795902611) (lf 8707529810309797806088) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679251) (lf 9003001993354556440618) (lf 7852679251) (lf 7852679251)) (lf 3375481)))) (node (node (node (node (lf 155655) (lf 878285499884830736) (lf 155655) (lf 155655)) (node (lf 2214830097) (lf 819740898920677404) (lf 2214830097) (lf 2214830097)) (node (lf 14832804051) (lf 7453286321284087955464) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028069) (lf 1098987168514752560) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268778629) (lf 837765199141748782) (lf 10268778629) (lf 10268778629)) (node (lf 130303739125901) (lf 9298113871936450363438) (lf 130303739125901) (lf 130303739125901)) (node (lf 6241869853) (lf 891789696731381772) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245789) (lf 8560280149878373056580) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10805715085) (lf 138551552344160) (lf 10805715085) (lf 10805715085)) (node (lf 11584834533905444192282) (lf 76972189581324) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7852564517) (lf 882786895388934164) (lf 7852564517) (lf 7852564517)) (lf 3457297)) (node (node (lf 720660063086346376) (lf 9298239956233342550032) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 99740291233317385788735498) (lf 909834883244310596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 129749620293668) (lf 139104396091627) (lf 139104396091627)) (lf 3359055))) (node (node (node (lf 1597587) (lf 878297595049787416) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 783720897994670124) (lf 1400995) (lf 1400995)) (node (lf 134705007206549) (lf 8117513223126915891208) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130775) (lf 8560172053591711318066) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624500363) (lf 954870335600754742) (lf 13624500363) (lf 13624500363)) (node (lf 26941189365777) (lf 9298276005921082507318) (lf 26941189365777) (lf 26941189365777)) (node (lf 138553297944788) (lf 8560199054298754662412) (lf 138553297944788) (lf 138553297944788)) (node (lf 1056891) (lf 8560280153176907939914) (lf 1056891) (lf 1056891))) (node (node (lf 7748434236364146507923) (lf 6420169578360718196752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417373) (lf 81370236190740) (lf 1417373) (lf 1417373)) (node (lf 16040911047) (lf 8117459186528457113620) (lf 16040911047) (lf 16040911047)) (lf 3522847)) (node (node (lf 14698373275) (lf 9150359763266782461976) (lf 14698373275) (lf 14698373275)) (node (lf 7315431437) (lf 1099000918181838922) (lf 7315431437) (lf 7315431437)) (node (lf 7449731119) (lf 1044946171204288548) (lf 7449731119) (lf 7449731119)) (lf 3473755))) (node (node (node (lf 10000375941) (lf 774704902311346204) (lf 10000375941) (lf 10000375941)) (node (lf 15570616456) (lf 1080958476085690412) (lf 15570616456) (lf 15570616456)) (node (lf 16711868569) (lf 8559955859918876213260) (lf 16711868569) (lf 16711868569)) (node (lf 136905775554793) (lf 9003056040948131495986) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 95118293082253) (lf 116553870278691) (lf 95118293082253) (lf 95118293082253)) (node (lf 1089973376418857106) (lf 131948912312392) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12987084341976450695200) (lf 891794094777729044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2023663)) (node (node (lf 954846693886673028) (lf 8855211853688846254096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1728707) (lf 115455096930340) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044872) (lf 9003074038853966594068) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3211569)) (node (node (lf 88521223348365) (lf 8855274908481676066840) (lf 88521223348365) (lf 88521223348365)) (node (lf 1687696) (lf 8707493781512778776584) (lf 1687696) (lf 1687696)) (node (lf 13577380161132323242032) (lf 93462246850602) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3211625))) (node (node (node (lf 13356032135) (lf 878304193461829676) (lf 13356032135) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 9150666019036560490540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 138003542139035) (lf 765688906225369100) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599003) (lf 1098993765584617528) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706439) (lf 116561319559252) (lf 13892706439) (lf 13892706439)) (node (lf 93694038668630720082395158) (lf 1117012562409160794) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892547) (lf 882786895388868628) (lf 1892547) (lf 1892547)) (lf 3162371)) (node (node (lf 14429905047) (lf 837748701971038224) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768226848834) (lf 108858027065392) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726091) (lf 127550328537124) (lf 15906726091) (lf 15906726091)) (lf 3178821)) (node (node (lf 221199) (lf 9298239960631389061144) (lf 221199) (lf 221199)) (node (lf 8929206034056162730178) (lf 801715503818375176) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 1062947375842476080) (lf 16443662547) (lf 16443662547)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 783715955024183312) (lf 1138821) (lf 1138821)) (node (lf 6509830161) (lf 7822257242551085383708) (lf 6509830161) (lf 6509830161)) (node (lf 121510330785989) (lf 882780298319167496) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618513108) (lf 1098993765584617520) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 2885787659) (lf 981891932828155950) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349415) (lf 9298276001523035996206) (lf 26941189349415) (lf 26941189349415)) (node (lf 53332555767837) (lf 1062926485121597452) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599005) (lf 9003074065242245660740) (lf 16980599005) (lf 16980599005))) (node (node (lf 3422724115) (lf 5756068777307456864272) (lf 3422724115) (lf 3422724115)) (node (lf 12550824107) (lf 801717705861644300) (lf 12550824107) (lf 12550824107)) (node (lf 15638241477) (lf 990873288056438804) (lf 15638241477) (lf 15638241477)) (lf 3408153)) (node (node (lf 3959660571) (lf 702645109585575960) (lf 3959660571) (lf 3959660571)) (node (lf 981897982089117834) (lf 1062957271447494724) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507057823917) (lf 945863679390810148) (lf 132507057823917) (lf 132507057823917)) (lf 3162451))) (node (node (node (lf 1409359877) (lf 927848735823216664) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 9150368781461153497132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12618104422856248672278) (lf 9003001974662858768392) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 8117459203021131530290) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946263563) (lf 1080971125167358006) (lf 1946263563) (lf 1946263563)) (node (lf 1369155862660497452) (lf 1080966172667084858) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1135028616763703452) (lf 9002956940865608237068) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007735) (lf 9003056054142271029322) (lf 1007735) (lf 1007735))) (node (node (lf 46731190542357) (lf 702640713149677584) (lf 46731190542357) (lf 46731190542357)) (node (lf 516155) (lf 909808494965243924) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 8117477200926966628372) (lf 15503777959) (lf 15503777959)) (lf 3260709)) (node (node (lf 10477894764999764770828) (lf 783709902878392344) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1695823) (lf 1098993765584724050) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 1044956066809085988) (lf 16175194287) (lf 16175194287)) (lf 3408225))) (node (node (node (lf 1105927) (lf 878301993364799516) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 7896161321232462676012) (lf 32438747504683) (lf 32438747504683)) (node (lf 136353804877976) (lf 76969035464716) (lf 136353804877976) (lf 136353804877976)) (node (lf 17249018101) (lf 945863679390810168) (lf 17249018101) (lf 17249018101))) (node (node (lf 774704907479523466) (lf 131952334995528) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7852204083) (lf 1135039055815114824) (lf 7852204083) (lf 7852204083)) (node (lf 942181) (lf 1062930883167944724) (lf 942181) (lf 942181)) (lf 8658067577)) (node (node (lf 3691192343) (lf 783705504831881232) (lf 3691192343) (lf 3691192343)) (node (lf 5704818693) (lf 134148203995172) (lf 5704818693) (lf 5704818693)) (node (lf 16712016103) (lf 93462246801444) (lf 16712016103) (lf 16712016103)) (lf 3391797)) (node (node (lf 121506840682637) (lf 1134990677303164952) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728595) (lf 6272559592575707807752) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 801734195918815274) (lf 16175194349) (lf 16175194349)) (lf 3285391))) (node (node (node (lf 40133852209159) (lf 981891932693938220) (lf 40133852209159) (lf 40133852209159)) (node (lf 26941055131685) (lf 8855256906177794457646) (lf 26941055131685) (lf 26941055131685)) (node (lf 8191345281055680184474) (lf 8707628891700623392780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 1062977062656868408) (lf 16846250203) (lf 16846250203))) (node (node (lf 26939175854089) (lf 981902379597906006) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730988573316399126) (lf 74773166325768) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1925283) (lf 990873288056373268) (lf 1925283) (lf 1925283)) (lf 3285391)) (node (node (lf 10330320810210796666888) (lf 1080943082922901520) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 98531217821735768159698950) (lf 127550328922160) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 882803388063301668) (lf 16846250187) (lf 16846250187)) (lf 3342661)) (node (node (lf 86441664369572614215221262) (lf 774704902646890524) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1744981) (lf 945830694041714696) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 120952453529648) (lf 16846315731) (lf 16846315731)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 107212048171024) (lf 1138823) (lf 1138823)) (node (lf 10805780625) (lf 1116978477548503068) (lf 10805780625) (lf 10805780625)) (node (lf 14832804037) (lf 1062924286098341896) (lf 14832804037) (lf 14832804037)) (node (lf 1135041812513980628) (lf 1099008059235991600) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9597722763) (lf 1080971124630487086) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 1080963973643829302) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8389369941) (lf 8560172032700990390284) (lf 8389369941) (lf 8389369941)) (node (lf 141304224653533) (lf 9002956972751445442630) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10403094675) (lf 6862873421732043227152) (lf 10403094675) (lf 10403094675)) (node (lf 16845856939) (lf 909804096918732812) (lf 16845856939) (lf 16845856939)) (node (lf 1892455) (lf 7305793440084505690132) (lf 1892455) (lf 1892455)) (lf 3375389)) (node (node (lf 10537361555) (lf 8855139800492854706200) (lf 10537361555) (lf 10537361555)) (node (lf 6241738821) (lf 990900776048754758) (lf 6241738821) (lf 6241738821)) (node (lf 9298240007368016167084) (lf 1098986069003108388) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293523))) (node (node (node (lf 2483134469) (lf 963877532842246168) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 9150404810258172526636) (lf 15503581351) (lf 15503581351)) (node (lf 14430134423) (lf 666609713886167052) (lf 14430134423) (lf 14430134423)) (node (lf 2039929) (lf 8117477217419641045042) (lf 2039929) (lf 2039929))) (node (node (lf 1946296333) (lf 927848738104918074) (lf 1946296333) (lf 1946296333)) (node (lf 3959873587) (lf 9298113878533520130106) (lf 3959873587) (lf 3959873587)) (node (lf 778327) (lf 8707908114877520871436) (lf 778327) (lf 778327)) (node (lf 909407) (lf 9003074072938827055186) (lf 909407) (lf 909407))) (node (node (lf 86321931657363) (lf 6420241635954756255760) (lf 86321931657363) (lf 86321931657363)) (node (lf 1597507) (lf 1044916484390510612) (lf 1597507) (lf 1597507)) (node (lf 62129454243913) (lf 8117513229723985657876) (lf 62129454243913) (lf 62129454243913)) (lf 3211559)) (node (node (lf 10478164980977407000588) (lf 9150368770466037219352) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893198023) (lf 1062977062656868447) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 1099005860212703268) (lf 16040911023) (lf 16040911023)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 963877533110681628) (lf 9597689991) (lf 9597689991)) (node (lf 102816082665643) (lf 9298113870836938735660) (lf 102816082665643) (lf 102816082665643)) (node (lf 51133398278219) (lf 891789696731217932) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 1098986069003108408) (lf 2056315) (lf 2056315))) (node (node (lf 3154255887) (lf 954876383787122766) (lf 3154255887) (lf 3154255887)) (node (lf 3825508373) (lf 981897974907617358) (lf 3825508373) (lf 3825508373)) (node (lf 106994141370981130044981282) (lf 6567806583544469602324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658034785)) (node (node (lf 10268893331) (lf 819734301850910736) (lf 10268893331) (lf 10268893331)) (node (lf 116561454579844) (lf 1044926379995160614) (lf 116561454579844) (lf 116561454579844)) (node (lf 1117024664621465828) (lf 1062942977795899428) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424567)) (node (node (lf 14832345237) (lf 9298113859841822457880) (lf 14832345237) (lf 14832345237)) (node (lf 102158438002440724053245970) (lf 7305577260705321746440) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952557) (lf 7453367404769078444074) (lf 17248952557) (lf 17248952557)) (lf 3506545))) (node (node (node (lf 9740205138888510980100) (lf 1080958479508570156) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 954858784151896110) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810525) (lf 882782497342357516) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 8707755023276515573828) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10035244966473436872716) (lf 1135024766928781398) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 135252212596902) (lf 882780300131205128) (lf 135252212596902) (lf 135252212596902)) (node (lf 1876069) (lf 7231925398996240449556) (lf 1876069) (lf 1876069)) (lf 3211529)) (node (node (lf 10330428900450345582600) (lf 9150539902853831098384) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1035941177349128326) (lf 1004410480989077554) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 990889780730806308) (lf 1941613) (lf 1941613)) (lf 3260743)) (node (node (lf 1826977) (lf 774704904257503260) (lf 1826977) (lf 1826977)) (node (lf 64327135158341) (lf 7231871349203642138632) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 891820483057057840) (lf 68727597867093) (lf 68727597867093)) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 999887088542466190) (lf 7822203199355556839452) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 64327672045589) (lf 1044909887320358920) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 1062957271447273520) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268778631) (lf 1135014320024813612) (lf 10268778631) (lf 10268778631)) (node (lf 59926403915789) (lf 954858784957300782) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241869909) (lf 1098955282677366796) (lf 6241869909) (lf 6241869909)) (node (lf 14020088513050675347548) (lf 9002920942854914785348) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 9731956873) (lf 131952334995552) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136281) (lf 1098953083654496264) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693637) (lf 8560090972305744085012) (lf 7315693637) (lf 7315693637)) (lf 3375377)) (node (node (lf 10805780629) (lf 1116971880478933008) (lf 10805780629) (lf 10805780629)) (node (lf 57729259970569) (lf 120952655151160) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194605) (lf 108856349229092) (lf 7584194605) (lf 7584194605)) (lf 3244363))) (node (node (node (lf 1335435) (lf 774708756306296856) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 8855419025868775440412) (lf 352291) (lf 352291)) (node (lf 16443416725) (lf 9002893888271801679880) (lf 16443416725) (lf 16443416725)) (node (lf 7986667575) (lf 7453367409167124955186) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624270987) (lf 878304194132918326) (lf 13624270987) (lf 13624270987)) (node (lf 130853629149350) (lf 9150566945342316298294) (lf 130853629149350) (lf 130853629149350)) (node (lf 139103053766869) (lf 9002902897670079692812) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980549853) (lf 8117513259410799607882) (lf 16980549853) (lf 16980549853))) (node (node (lf 12013756563) (lf 9150269686876188377104) (lf 12013756563) (lf 12013756563)) (node (lf 12550774941) (lf 1098955282677751820) (lf 12550774941) (lf 12550774941)) (node (lf 16577798375) (lf 8707745989688981749780) (lf 16577798375) (lf 16577798375)) (lf 3522845)) (node (node (lf 14698111123) (lf 7822194189957278826520) (lf 14698111123) (lf 14698111123)) (node (lf 7315480589) (lf 1044946171204460618) (lf 7315480589) (lf 7315480589)) (node (lf 1957999) (lf 1098987168514752548) (lf 1957999) (lf 1957999)) (lf 3424599))) (node (node (node (lf 9463472261) (lf 1135014318682636312) (lf 9463472261) (lf 9463472261)) (node (lf 1360008) (lf 9150422824656682041388) (lf 1360008) (lf 1360008)) (node (lf 9076798001593970114710) (lf 7453151215494289850380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 9002956961756329164850) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 95117487743115) (lf 1080971125435793466) (lf 95117487743115) (lf 95117487743115)) (node (lf 837769598262853778) (lf 1135023662652096584) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1585337444088922204) (lf 801722100888141844) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 2105567)) (node (node (lf 702645114753925252) (lf 7895981161854204739600) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1614019) (lf 107758515421220) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044900) (lf 9003001981259928535060) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309867)) (node (node (lf 10537361549) (lf 9150404799263056248856) (lf 10537361549) (lf 10537361549)) (node (lf 8781650092016033906830) (lf 630578717038575624) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 8707745999584586399782) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309923))) (node (node (node (lf 13355835527) (lf 1135014318951071772) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 1080958476085887020) (lf 129205167055019) (lf 129205167055019)) (node (lf 138003542139091) (lf 1062926485121433612) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 990902974870536248) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892722831) (lf 1117005970372755534) (lf 13892722831) (lf 13892722831)) (node (lf 1387172460260261908) (lf 9298239993616737894484) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 1876131) (lf 9002776801278559600660) (lf 1876131) (lf 1876131)) (lf 17249018097)) (node (node (lf 14429642899) (lf 9297978747454954586128) (lf 14429642899) (lf 14429642899)) (node (lf 47834058006599) (lf 1098971775352168490) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 108856349163556) (lf 7181262891) (lf 7181262891)) (lf 3522875)) (node (node (lf 270351) (lf 1116976278525444120) (lf 270351) (lf 270351)) (node (lf 120410819158163) (lf 9002677715489687502856) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 9003074050948594499626) (lf 7718199347) (lf 7718199347)) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 878287698908119056) (lf 155659) (lf 155659)) (node (lf 6509830173) (lf 7822239228152575868956) (lf 6509830173) (lf 6509830173)) (node (lf 14295916741) (lf 7748434226463977652232) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028053) (lf 990902974870536240) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10268844169) (lf 878304193596047406) (lf 10268844169) (lf 10268844169)) (node (lf 15906218125) (lf 1116988373153349678) (lf 15906218125) (lf 15906218125)) (node (lf 68725718605853) (lf 909804095509299212) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599029) (lf 8707854102468317904964) (lf 16980599029) (lf 16980599029))) (node (node (lf 10805715081) (lf 1117024662070427760) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751532957909034) (lf 747674510333100044) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6778560549) (lf 891794094777892884) (lf 6778560549) (lf 6778560549)) (lf 3522833)) (node (node (lf 1269787) (lf 9298275985030361579536) (lf 1269787) (lf 1269787)) (node (lf 129207314800843) (lf 945863680263340100) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057873069) (lf 134148203675684) (lf 132507057873069) (lf 132507057873069)) (lf 3408207))) (node (node (node (lf 7158066364012550996100) (lf 878301993096364056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 7822203208151649861676) (lf 1466531) (lf 1466531)) (node (lf 134704470204565) (lf 8707809033486695284744) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 9002893911361545863218) (lf 16712130743) (lf 16712130743))) (node (node (lf 7453250302387237781643) (lf 963877534855512118) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 954865381221662778) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510666338460) (lf 8707773006888699510796) (lf 121510666338460) (lf 121510666338460)) (node (lf 1056887) (lf 8707854105766852788298) (lf 1056887) (lf 1056887))) (node (node (lf 1220629) (lf 6715317483540607893520) (lf 1220629) (lf 1220629)) (node (lf 2072749) (lf 801722103908155412) (lf 2072749) (lf 2072749)) (node (lf 16040911015) (lf 8707754996888236507156) (lf 16040911015) (lf 16040911015)) (lf 3178789)) (node (node (lf 1286173) (lf 9297933715856727310360) (lf 1286173) (lf 1286173)) (node (lf 7315628045) (lf 990907373118521426) (lf 7315628045) (lf 7315628045)) (node (lf 16175194347) (lf 1062960569982205988) (lf 16175194347) (lf 16175194347)) (lf 3244381))) (node (node (node (lf 13221601413) (lf 878296495806578716) (lf 13221601413) (lf 13221601413)) (node (lf 15570616456) (lf 1116987273641525292) (lf 15570616456) (lf 15570616456)) (node (lf 16711852185) (lf 8707529812508821061644) (lf 16711852185) (lf 16711852185)) (node (lf 16712130805) (lf 9003074055346641010738) (lf 16712130805) (lf 16712130805))) (node (node (lf 6346382602072256233604) (lf 119859854393416) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8929061901273685835922) (lf 136347495694408) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1585337444088922144) (lf 909808493555646484) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 1958111)) (node (node (lf 954848892909928580) (lf 9150359758868735950864) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 120952655151140) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860028488) (lf 882796790993436708) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3244337)) (node (node (lf 10805813397) (lf 9150422813661565763608) (lf 10805813397) (lf 10805813397)) (node (lf 16107815056) (lf 9002641686692668473352) (lf 16107815056) (lf 16107815056)) (node (lf 13577380161132323209264) (lf 882798990016774186) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3309929))) (node (node (node (lf 1122313) (lf 94568939323436) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 9298239971626505338924) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 138003407855819) (lf 7231889365801174908940) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 1044956066809086008) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892968591) (lf 1080980471888609364) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855654) (lf 9298276037806919712880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892515) (lf 891794094777827348) (lf 1892515) (lf 1892515)) (lf 3187075)) (node (node (lf 1253401) (lf 9150422809263519252496) (lf 1253401) (lf 1253401)) (node (lf 98530627489893313900199942) (lf 111057050353712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726059) (lf 129749620228132) (lf 15906726059) (lf 15906726059)) (lf 3195205)) (node (node (lf 188431) (lf 9298275989428408090648) (lf 188431) (lf 188431)) (node (lf 8043744303020015894674) (lf 74770549080072) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 1098976173398310960) (lf 16443662515) (lf 16443662515)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 878301992559493136) (lf 1204357) (lf 1204357)) (node (lf 10805813401) (lf 954848888547246108) (lf 10805813401) (lf 10805813401)) (node (lf 134705007206611) (lf 891787497708126216) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982863588) (lf 1062970465587003440) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5033271307) (lf 95668451147822) (lf 5033271307) (lf 5033271307)) (node (lf 61026184060971) (lf 837769591081353270) (lf 61026184060971) (lf 61026184060971)) (node (lf 8389402717) (lf 1098955282677432332) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719085) (lf 8117477228414757322822) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5570207763) (lf 6346364587667236257808) (lf 5570207763) (lf 5570207763)) (node (lf 12550824091) (lf 76972189745164) (lf 12550824091) (lf 12550824091)) (node (lf 16443613413) (lf 1044916484390191124) (lf 16443613413) (lf 16443613413)) (lf 3424537)) (node (node (lf 6107144219) (lf 7822122132363240767512) (lf 6107144219) (lf 6107144219)) (node (lf 1053955576127045770) (lf 1098986069003329604) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091565) (lf 990899676335603748) (lf 139104396091565) (lf 139104396091565)) (lf 3195219))) (node (node (node (lf 2483101701) (lf 954852741401444376) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 819749695013699628) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12618104422856248573974) (lf 9003074032256896827400) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781943) (lf 8707755013380910923826) (lf 16577781943) (lf 16577781943))) (node (node (lf 3020005387) (lf 1116999922186387510) (lf 3020005387) (lf 3020005387)) (node (lf 11216124826914795126800) (lf 1116994970222919738) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 138553297895580) (lf 8560280119092047478796) (lf 138553297895580) (lf 138553297895580)) (node (lf 1007727) (lf 9003074068540780544074) (lf 1007727) (lf 1007727))) (node (node (lf 5704458261) (lf 8855139796094808195088) (lf 5704458261) (lf 5704458261)) (node (lf 516151) (lf 1004413777510744084) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 8560199058696801173524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309861)) (node (node (lf 85837127537679366701088780) (lf 7822203197156533583896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 43435743043599) (lf 1044956066809110620) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 1062970465587003428) (lf 16040943823) (lf 16040943823)) (lf 3440993))) (node (node (node (lf 2617319431) (lf 878304192388087836) (lf 2617319431) (lf 2617319431)) (node (lf 32438747488267) (lf 8043735273822407524396) (lf 32438747488267) (lf 32438747488267)) (node (lf 16644751512) (lf 801717702841630732) (lf 16644751512) (lf 16644751512)) (node (lf 16712114409) (lf 990899676335603768) (lf 16712114409) (lf 16712114409))) (node (node (lf 774704907278172292) (lf 131954482479176) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3422855189) (lf 1135043453861691464) (lf 3422855189) (lf 3422855189)) (node (lf 876647) (lf 1098959680723779604) (lf 876647) (lf 876647)) (lf 8658067569)) (node (node (lf 5838675991) (lf 7822203192758487072784) (lf 5838675991) (lf 5838675991)) (node (lf 97926681115941660810297348) (lf 882796792805621798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145189) (lf 882798990016725028) (lf 16175145189) (lf 16175145189)) (lf 3424565)) (node (node (lf 14832378013) (lf 954846690329395224) (lf 14832378013) (lf 14832378013)) (node (lf 50033618231379) (lf 6567707497755597504520) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194345) (lf 7231925411090868355114) (lf 16175194345) (lf 16175194345)) (lf 3375473))) (node (node (node (lf 40133852209157) (lf 94568939520044) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055131661) (lf 9150404811357684154414) (lf 26941055131661) (lf 26941055131661)) (node (lf 9224371956933029675162) (lf 9002776796880513089548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 1099005860212703288) (lf 16846250171) (lf 16846250171))) (node (node (lf 26939175837705) (lf 117660831187030) (lf 26939175837705) (lf 26939175837705)) (node (lf 100617327796375) (lf 74773166424072) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 1062930883168043028) (lf 1990851) (lf 1990851)) (lf 3293443)) (node (node (lf 10330428900450345598996) (lf 1134986279256653840) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 127008023109831) (lf 129749620613168) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 891810587452260388) (lf 16846250155) (lf 16846250155)) (lf 3162439)) (node (node (lf 1319067) (lf 7822194192156302082076) (lf 1319067) (lf 1319067)) (node (lf 51132995625029) (lf 990866690986508296) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315699) (lf 127550328602672) (lf 16846315699) (lf 16846315699)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 1080971122617221136) (lf 1204359) (lf 1204359)) (node (lf 1319065) (lf 1134992876326420508) (lf 1319065) (lf 1319065)) (node (lf 16443482325) (lf 1098953083654176776) (lf 16443482325) (lf 16443482325)) (node (lf 1135043461982748884) (lf 882803388063350834) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10403029131) (lf 1116988376039227438) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 1116992771199664182) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241820701) (lf 8707745985290935238668) (lf 6241820701) (lf 6241820701)) (node (lf 17249050861) (lf 8560280150977884684358) (lf 17249050861) (lf 17249050861))) (node (node (lf 12013707411) (lf 684626313029550096) (lf 12013707411) (lf 12013707411)) (node (lf 1126002723126591642) (lf 945832893937762316) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047274567) (lf 7453367392674450538516) (lf 7047274567) (lf 7047274567)) (lf 3391773)) (node (node (lf 10537361547) (lf 9150287705672744402968) (lf 10537361547) (lf 10537361547)) (node (lf 7315480645) (lf 1062958370959122502) (lf 7315480645) (lf 7315480645)) (node (lf 1080994218402152620) (lf 909835981346619428) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3342675))) (node (node (node (lf 4630618117) (lf 981891931351760920) (lf 4630618117) (lf 4630618117)) (node (lf 12282290311) (lf 9297978762848117375020) (lf 12282290311) (lf 12282290311)) (node (lf 16577650887) (lf 6567707499954620760076) (lf 16577650887) (lf 16577650887)) (node (lf 66528440295481) (lf 8560199075189475590194) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3020038157) (lf 954870335869190202) (lf 3020038157) (lf 3020038157)) (node (lf 3959840787) (lf 954876376337989704) (lf 3959840787) (lf 3959840787)) (node (lf 778319) (lf 9003056020057410568204) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 8707908158857985982556) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 117108257235091) (lf 6715389541134645952528) (lf 117108257235091) (lf 117108257235091)) (node (lf 565315) (lf 1062930883168428052) (lf 565315) (lf 565315)) (node (lf 66527500755017) (lf 8707809040083765051412) (lf 66527500755017) (lf 66527500755017)) (lf 3309863)) (node (node (lf 10478164982626875768844) (lf 9297942723055982067736) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16040714443) (lf 1099005860212703327) (lf 16040714443) (lf 16040714443)) (node (lf 16040714415) (lf 1099008059235991588) (lf 16040714415) (lf 16040714415)) (lf 3539297))) (node (node (node (lf 10134560903) (lf 981891931620196380) (lf 10134560903) (lf 10134560903)) (node (lf 129204361732267) (lf 963864884700430380) (lf 129204361732267) (lf 129204361732267)) (node (lf 67626072694859) (lf 909804095509135372) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615731) (lf 990900775847247928) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301739535) (lf 963883583041880142) (lf 5301739535) (lf 5301739535)) (node (lf 7852204069) (lf 963886874932985940) (lf 7852204069) (lf 7852204069)) (node (lf 1892581) (lf 765693304271880212) (lf 1892581) (lf 1892581)) (lf 8657969249)) (node (node (lf 10268893319) (lf 7822239221555506102288) (lf 10268893319) (lf 10268893319)) (node (lf 125357547602052) (lf 1062940778773078054) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 1098971775351734308) (lf 1925227) (lf 1925227)) (lf 3522871)) (node (node (lf 14832345229) (lf 981868288093667352) (lf 14832345229) (lf 14832345229)) (node (lf 102158438020455122562727954) (lf 7453151213295266594824) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952553) (lf 8117450191423830261802) (lf 17248952553) (lf 17248952553)) (lf 3539313))) (node (node (node (lf 9740205143286557491204) (lf 1080958476085649452) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403964941) (lf 95663954657326) (lf 59926403964941) (lf 59926403964941)) (node (lf 53332555817045) (lf 909804095509233676) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 9002902928456405270596) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10035244966473436872712) (lf 119859854442586) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 135252212596886) (lf 945830694914506760) (lf 135252212596886) (lf 135252212596886)) (node (lf 7315726437) (lf 7305712375291212873748) (lf 7315726437) (lf 7315726437)) (lf 3293449)) (node (node (lf 84122774184073) (lf 9298113855443775946768) (lf 84122774184073) (lf 84122774184073)) (node (lf 1035945575395639430) (lf 990889780932476978) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194667) (lf 1044932977064558628) (lf 7584194667) (lf 7584194667)) (lf 3293511)) (node (node (lf 1269911) (lf 8855211860285916020764) (lf 1269911) (lf 1269911)) (node (lf 46734814781461) (lf 8707628889501600137224) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389599349) (lf 909834881834975280) (lf 8389599349) (lf 8389599349)) (lf 3359103))))) (node (node (node (node (node (lf 548869) (lf 107214597963811) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 8855220867485170778140) (lf 1318945) (lf 1318945)) (node (lf 64327135043605) (lf 1098953083654111240) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 1098986069003108400) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 84122371432581) (lf 819750800632234030) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234445) (lf 8855392014166615818286) (lf 11611234445) (lf 11611234445)) (node (lf 51133398294557) (lf 9002812825677532119052) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025498824900700) (lf 8117513256112264724548) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 88520417976457) (lf 131954482479200) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120639513) (lf 666609717040283660) (lf 8120639513) (lf 8120639513)) (node (lf 7315693605) (lf 8707664924895688933396) (lf 7315693605) (lf 7315693605)) (lf 3408145)) (node (node (lf 10268876937) (lf 1134986279256850448) (lf 10268876937) (lf 10268876937)) (node (lf 1663051) (lf 127550328922168) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 120952453529636) (lf 8389500973) (lf 8389500973)) (lf 3342667))) (node (node (node (lf 1597579) (lf 878296495538143256) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 1080949679992864796) (lf 417827) (lf 417827)) (node (lf 134705007206597) (lf 8117477194329896861704) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130803) (lf 7748515314347014651954) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476885643) (lf 107214598111286) (lf 11476885643) (lf 11476885643)) (node (lf 130853629149326) (lf 1116992771199860790) (lf 130853629149326) (lf 130853629149326)) (node (lf 121510733455517) (lf 7748542315054057996300) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980484317) (lf 8707809069770579001418) (lf 16980484317) (lf 16980484317))) (node (node (lf 14161240211) (lf 9297843639466133225488) (lf 14161240211) (lf 14161240211)) (node (lf 16980074669) (lf 81370236092436) (lf 16980074669) (lf 16980074669)) (node (lf 15638257863) (lf 9002893894868871446548) (lf 15638257863) (lf 15638257863)) (lf 3359007)) (node (node (lf 12550627467) (lf 774702705234247704) (lf 12550627467) (lf 12550627467)) (node (lf 7315628101) (lf 1062960569982378058) (lf 7315628101) (lf 7315628101)) (node (lf 7584211023) (lf 945866977925742628) (lf 7584211023) (lf 7584211023)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 774704900767768604) (lf 10000343173) (lf 10000343173)) (node (lf 1900710) (lf 954857684640268332) (lf 1900710) (lf 1900710)) (node (lf 16711868629) (lf 7748299120674179547148) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259417144) (lf 8560280139982768406578) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86321394720901) (lf 1116999922454822970) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376620322978) (lf 117654187327560) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1585320401457348640) (lf 81367618846740) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 2056439)) (node (node (lf 7822122132367603810436) (lf 8043555114444149587984) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1630403) (lf 108858027065380) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040712) (lf 8707908119275567382548) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3326251)) (node (node (lf 121506572230797) (lf 837753098406936600) (lf 121506572230797) (lf 121506572230797)) (node (lf 16174932113) (lf 7231754255613330292744) (lf 16174932113) (lf 16174932113)) (node (lf 111225898279995991999184944) (lf 9002893904764476096550) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3342691))) (node (node (node (lf 11208417415) (lf 783720904101576748) (lf 11208417415) (lf 11208417415)) (node (lf 6862972516324592599178) (lf 1116987273641721900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 138003542139083) (lf 1098955282677268492) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 1062960569982206008) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706443) (lf 1135020368882270286) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 981902372954128470) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 801722100888240148) (lf 1925351) (lf 1925351)) (lf 2105593)) (node (node (lf 12282159239) (lf 837748700360425488) (lf 12282159239) (lf 12282159239)) (node (lf 56630687899719) (lf 6375800880) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040960235) (lf 111055640854564) (lf 16040960235) (lf 16040960235)) (lf 3350935)) (node (node (lf 778273) (lf 1134990677303361560) (lf 778273) (lf 778273)) (node (lf 133605361377491) (lf 747672307484622856) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 97860293378096) (lf 16577896691) (lf 16577896691)) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774698303698001936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 9150404801462079504412) (lf 2214797329) (lf 2214797329)) (node (lf 16443416787) (lf 8117369107938839773192) (lf 16443416787) (lf 16443416787)) (node (lf 136905641205973) (lf 1062960569982206000) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 684626317392527492) (lf 927848737299611694) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129753983303820) (lf 9150666020136072118318) (lf 129753983303820) (lf 129753983303820)) (node (lf 6510321749) (lf 990868890009927692) (lf 6510321749) (lf 6510321749)) (node (lf 139105067180253) (lf 9003002007648207601732) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 720655664502898824) (lf 1135039060579942512) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11585104751532957909018) (lf 765688908842614796) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906709733) (lf 909808493555810324) (lf 15906709733) (lf 15906709733)) (lf 3326229)) (node (node (lf 1946378259) (lf 6346382606463792283672) (lf 1946378259) (lf 1946378259)) (node (lf 120410416439435) (lf 990899676537126980) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127639725) (lf 891820483057057828) (lf 139104127639725) (lf 139104127639725)) (lf 3440975))) (node (node (node (lf 1089541) (lf 878304192119652376) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 783720899605282860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9003002017000365523092) (lf 9002956938666584981512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880279) (lf 7453376416366379712562) (lf 16577880279) (lf 16577880279))) (node (node (lf 1155085) (lf 981891933365026870) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 963872580610621498) (lf 62125695688721) (lf 62125695688721)) (node (lf 1135028616763703452) (lf 9002920912068589207564) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056879) (lf 9003002010946742485066) (lf 1056879) (lf 1056879))) (node (node (lf 1946329107) (lf 702640711539064848) (lf 1946329107) (lf 1946329107)) (node (lf 2072733) (lf 882786897200971796) (lf 2072733) (lf 2072733)) (node (lf 16577781959) (lf 9002902902068126203924) (lf 16577781959) (lf 16577781959)) (lf 3195173)) (node (node (lf 15944730714125) (lf 6715398552731947221016) (lf 15944730714125) (lf 15944730714125)) (node (lf 1495254456089526284) (lf 1044950569250971730) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16175194343) (lf 1098989367538040868) (lf 16175194343) (lf 16175194343)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 783715955829489692) (lf 13221666949) (lf 13221666949)) (node (lf 1900680) (lf 1135001672419442732) (lf 1900680) (lf 1900680)) (node (lf 16644751572) (lf 9002677717688710758412) (lf 16644751572) (lf 16644751572)) (node (lf 16712130793) (lf 891820483057057848) (lf 16712130793) (lf 16712130793))) (node (node (lf 702640716170477700) (lf 10939531336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3825623077) (lf 138546787385416) (lf 3825623077) (lf 3825623077)) (node (lf 843877) (lf 990873288056274964) (lf 843877) (lf 843877)) (lf 1153058960071049438)) (node (node (lf 954848893111279748) (lf 9297933711458680799248) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 5704851525) (lf 127550328922148) (lf 5704851525) (lf 5704851525)) (node (lf 136905372803303) (lf 93461709930532) (lf 136905372803303) (lf 136905372803303)) (lf 3326257)) (node (node (lf 121506840682645) (lf 83569326751768) (lf 121506840682645) (lf 121506840682645)) (node (lf 16107815056) (lf 666607514057605128) (lf 16107815056) (lf 16107815056)) (node (lf 13577380161132188991536) (lf 990885382684278826) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3342697))) (node (node (node (lf 13745036271623) (lf 107213927022636) (lf 13745036271623) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 9298276000423524368428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410684874907) (lf 7305676342096147333132) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 1062970465587003448) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187857) (lf 1117009268907638868) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 630578720997998600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990891) (lf 909808493555744788) (lf 1990891) (lf 1990891)) (lf 3219847)) (node (node (lf 31337759285257) (lf 954842291477479440) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217785703672605851654) (lf 115455096930352) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 134148203610148) (lf 16040943819) (lf 16040943819)) (lf 3260741)) (node (node (lf 778263) (lf 6420241642551826022428) (lf 778263) (lf 778263)) (node (lf 8929188018558074372242) (lf 882780298319003656) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 107756703383600) (lf 16577880275) (lf 16577880275)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 878304191582781456) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 85768350007324) (lf 10805813393) (lf 10805813393)) (node (lf 121510330785941) (lf 990866690986672136) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982863572) (lf 1098999263142838320) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 2885902347) (lf 107214061436974) (lf 2885902347) (lf 2885902347)) (node (lf 61026184060967) (lf 7822257256844736544822) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510321693) (lf 7453367388276404027404) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719069) (lf 9002920943954426413126) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5570453523) (lf 6420151563962208682000) (lf 5570453523) (lf 5570453523)) (node (lf 16845856947) (lf 882782499154460684) (lf 16845856947) (lf 16845856947)) (node (lf 15906676933) (lf 1062930883168108564) (lf 15906676933) (lf 15906676933)) (lf 3473689)) (node (node (lf 3959644179) (lf 8043483061248158040088) (lf 3959644179) (lf 3959644179)) (node (lf 1053962173196812426) (lf 909835982755938374) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104127590573) (lf 1044942872669356068) (lf 139104127590573) (lf 139104127590573)) (lf 3227987))) (node (node (node (lf 4630585349) (lf 954870333587488792) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 819749696624312364) (lf 12282355879) (lf 12282355879)) (node (lf 14430134471) (lf 666609713080860684) (lf 14430134471) (lf 14430134471)) (node (lf 16577650871) (lf 9002902918560800620594) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944059559941) (lf 1135014320695902262) (lf 15944059559941) (lf 15944059559941)) (node (lf 1369155862660481040) (lf 1135009369000837178) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 794719) (lf 8707854071681992327180) (lf 794719) (lf 794719)) (node (lf 974959) (lf 8707854110164899299410) (lf 974959) (lf 974959))) (node (node (lf 5704491029) (lf 9150287701274697891856) (lf 5704491029) (lf 5704491029)) (node (lf 516143) (lf 945837291984273428) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 8707773011286746021908) (lf 1908841) (lf 1908841)) (lf 3326245)) (node (node (lf 10478164982626875818004) (lf 783709904489005080) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12322920488879339945998) (lf 1062970465587028060) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943791) (lf 1098999263142838308) (lf 16040943791) (lf 16040943791)) (lf 3473761))) (node (node (node (lf 4764803079) (lf 107212853280796) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 954857685445673004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16644735128) (lf 76969572335628) (lf 16644735128) (lf 16644735128)) (node (lf 17249018089) (lf 1044942872669356088) (lf 17249018089) (lf 17249018089))) (node (node (lf 774704907479523460) (lf 136352529055816) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7852154917) (lf 954876377143345230) (lf 7852154917) (lf 7852154917)) (node (lf 942183) (lf 7231871355800711905300) (lf 942183) (lf 942183)) (lf 8658067553)) (node (node (lf 3691175955) (lf 9150368766067990708240) (lf 3691175955) (lf 3691175955)) (node (lf 125908377182341) (lf 909818390569893926) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016101) (lf 891806189405683748) (lf 16712016101) (lf 16712016101)) (lf 3359031)) (node (node (lf 10537312397) (lf 8855392002071987912728) (lf 10537312397) (lf 10537312397)) (node (lf 102158438020456222141603906) (lf 666607515399782408) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303419347177) (lf 9002812842170206535722) (lf 141303419347177) (lf 141303419347177)) (lf 3457393))) (node (node (node (lf 40133852274697) (lf 107213927219244) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416811) (lf 837765193034842158) (lf 59926672416811) (lf 59926672416811)) (node (lf 9224371956933029609626) (lf 801717702841729036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 1099008059235991608) (lf 16846119099) (lf 16846119099))) (node (node (lf 10035172900632860393480) (lf 1080981571400237142) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 801715506838388744) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 1098959680723877908) (lf 1990819) (lf 1990819)) (lf 3326211)) (node (node (lf 10330428896601853558792) (lf 954842292282884112) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1035945575865442498) (lf 134148203995184) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15772246187) (lf 909824986230177828) (lf 15772246187) (lf 15772246187)) (lf 3211591)) (node (node (lf 1319063) (lf 7895981168451274506268) (lf 1319063) (lf 1319063)) (node (lf 64327672045651) (lf 1062924286098178056) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 129749620293680) (lf 16309182643) (lf 16309182643)) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 1116999919636250640) (lf 1335431) (lf 1335431)) (node (lf 1319057) (lf 954848889352650780) (lf 1319057) (lf 1319057)) (node (lf 14832803989) (lf 7453367386077380771848) (lf 14832803989) (lf 14832803989)) (node (lf 2023543) (lf 1062947375842525234) (lf 2023543) (lf 2023543))) (node (node (lf 11476770955) (lf 1116999921649516590) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 1135007169977581622) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718556701) (lf 9002893890470824935436) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050845) (lf 8707854103567829532742) (lf 17249050845) (lf 17249050845))) (node (node (lf 14161191059) (lf 7822104113566684741648) (lf 14161191059) (lf 14161191059)) (node (lf 1532077) (lf 990868890211549196) (lf 1532077) (lf 1532077)) (node (lf 7047274535) (lf 7748515297854340235284) (lf 7047274535) (lf 7047274535)) (lf 3440925)) (node (node (lf 12550643867) (lf 9297861658262689251352) (lf 12550643867) (lf 12550643867)) (node (lf 5033730061) (lf 1098987168514957382) (lf 5033730061) (lf 5033730061)) (node (lf 1135039063399415980) (lf 945864778902454308) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3424597))) (node (node (node (lf 2483200005) (lf 107212585041944) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 7822257251347178405932) (lf 15503646887) (lf 15503646887)) (node (lf 14430036119) (lf 666609714423037964) (lf 14430036119) (lf 14430036119)) (node (lf 66528306077753) (lf 9002920932959310135346) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3020136461) (lf 963877535123947578) (lf 3020136461) (lf 3020136461)) (node (lf 7718002739) (lf 1135020364117164104) (lf 7718002739) (lf 7718002739)) (node (lf 1827035) (lf 9003074034455920082956) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 9003056064037875679324) (lf 2105595) (lf 2105595))) (node (node (lf 86321931657349) (lf 6862963493724590800912) (lf 86321931657349) (lf 86321931657349)) (node (lf 581699) (lf 93464864047140) (lf 581699) (lf 581699)) (node (lf 62129454227529) (lf 9002956945263654748180) (lf 62129454227529) (lf 62129454227529)) (lf 3326247)) (node (node (lf 86322065875085) (lf 819738699897421848) (lf 86322065875085) (lf 86322065875085)) (node (lf 13893197967) (lf 1099008059235991647) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 7231925408891845099558) (lf 1974385) (lf 1974385)) (lf 3162467))) (node (node (node (lf 11208302727) (lf 107212853477404) (lf 11208302727) (lf 11208302727)) (node (lf 102815948431499) (lf 8855401020266358947884) (lf 102815948431499) (lf 102815948431499)) (node (lf 104576584825608357357961242) (lf 945832893064970252) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615723) (lf 1044943972181000248) (lf 8389615723) (lf 8389615723))) (node (node (lf 5301985295) (lf 981897981551394894) (lf 5301985295) (lf 5301985295)) (node (lf 7852204053) (lf 981901273442500692) (lf 7852204053) (lf 7852204053)) (node (lf 1925349) (lf 7231889370199221420052) (lf 1925349) (lf 1925349)) (lf 17249050873)) (node (node (lf 12282175639) (lf 819734303461523472) (lf 12282175639) (lf 12282175639)) (node (lf 1026937276495052932) (lf 1098969576328912934) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255283307) (lf 97859890708516) (lf 8255283307) (lf 8255283307)) (lf 3359035)) (node (node (lf 8117288054694580748428) (lf 9150566928849641881624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 102158438020456222074355730) (lf 7748299118475156291592) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731837160) (lf 9002902914162754109482) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3277173))) (node (node (node (lf 9740205143287027277828) (lf 1080971124496269356) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 26941055082509) (lf 1080959575597318190) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510321755) (lf 990868890009862156) (lf 6510321755) (lf 6510321755)) (node (lf 14020102025499227619436) (lf 8117477227315245695044) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10035244966473436856328) (lf 1080983770423492698) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 135252212498582) (lf 990866691188293640) (lf 135252212498582) (lf 135252212498582)) (node (lf 7047258181) (lf 7453286327881157722132) (lf 7047258181) (lf 7047258181)) (lf 3326217)) (node (node (lf 10268893333) (lf 963849491537641488) (lf 10268893333) (lf 10268893333)) (node (lf 57729259987013) (lf 107758515421240) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389501035) (lf 1062947375842476068) (lf 8389501035) (lf 8389501035)) (lf 3342663)) (node (node (lf 1269903) (lf 9150359765465805717532) (lf 1269903) (lf 1269903)) (node (lf 64327135158293) (lf 9002776794681489833992) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131093) (lf 945863679390810160) (lf 8121131093) (lf 8121131093)) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 136352529055779) (lf 90119) (lf 90119)) (node (lf 2214830105) (lf 9150368772665060474908) (lf 2214830105) (lf 2214830105)) (node (lf 12544308438262509879364) (lf 7231925392399170682888) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664576213) (lf 1044943972181000240) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731907717) (lf 878301994572759086) (lf 9731907717) (lf 9731907717)) (node (lf 15906218155) (lf 9150539919346505515054) (lf 15906218155) (lf 15906218155)) (node (lf 8389369947) (lf 882782497342423052) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245805) (lf 9002956971651933814852) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9731940489) (lf 136352529055840) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 1004384090159480844) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 9002812830075578630164) (lf 7852564549) (lf 7852564549)) (lf 3440913)) (node (node (lf 10805780617) (lf 9150666003643397701648) (lf 10805780617) (lf 10805780617)) (node (lf 6107553867) (lf 891820484734795844) (lf 6107553867) (lf 6107553867)) (node (lf 110016824881924623630630956) (lf 127550328602660) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3391821))) (node (node (node (lf 1335443) (lf 783715955561054232) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 6862972516317008347180) (lf 1368227) (lf 1368227)) (node (lf 121510330671253) (lf 9002920909869565952008) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 8117450195821876772914) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624369291) (lf 927848737836482614) (lf 13624369291) (lf 13624369291)) (node (lf 130853629116558) (lf 9150666024534118629430) (lf 130853629116558) (lf 130853629116558)) (node (lf 139103053766813) (lf 8117477196528920117260) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 9002956974950468698186) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161436819) (lf 6346382602065745772560) (lf 14161436819) (lf 14161436819)) (node (lf 16980074653) (lf 747678908379611156) (lf 16980074653) (lf 16980074653)) (node (lf 15638257831) (lf 7453376399873705295892) (lf 15638257831) (lf 15638257831)) (lf 3440927)) (node (node (lf 14698111115) (lf 8855211858086892765208) (lf 14698111115) (lf 14698111115)) (node (lf 6241689613) (lf 1098989367538212938) (lf 6241689613) (lf 6241689613)) (node (lf 7584210991) (lf 990902974870536228) (lf 7584210991) (lf 7584210991)) (lf 3391835))) (node (node (node (lf 13221568645) (lf 774708756574732316) (lf 13221568645) (lf 13221568645)) (node (lf 15570616456) (lf 94564443029548) (lf 15570616456) (lf 15570616456)) (node (lf 14430150809) (lf 8117234002149041668108) (lf 14430150809) (lf 14430150809)) (node (lf 13872528070710125199416) (lf 9003001997752602951730) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 95117487743109) (lf 1135014320964337722) (lf 95117487743109) (lf 95117487743109)) (node (lf 1089971177395601554) (lf 119853210615880) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12987084341976450695200) (lf 882786895388770324) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2056431)) (node (node (lf 954848893111279762) (lf 774698307187736592) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1663171) (lf 111057050353700) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004680) (lf 9003056024455457079316) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359023)) (node (node (lf 14832345243) (lf 7822257240352062128152) (lf 14832345243) (lf 14832345243)) (node (lf 1966286) (lf 8117197971152999383048) (lf 1966286) (lf 1966286)) (node (lf 13577312605488510992432) (lf 9003001991155533185062) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3178857))) (node (node (node (lf 13355901063) (lf 878301994438541356) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695816810658) (lf 1135001672419639340) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 121510733373595) (lf 765688905688498188) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599019) (lf 1098989367538040888) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222791) (lf 981901280086278228) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 1080983764853325914) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 81367618945044) (lf 1990887) (lf 1990887)) (lf 2105585)) (node (node (lf 14429642887) (lf 7822257235954015617040) (lf 14429642887) (lf 14429642887)) (node (lf 56630687883271) (lf 107758515421232) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846266603) (lf 120952453464100) (lf 16846266603) (lf 16846266603)) (lf 3547567)) (node (node (lf 221207) (lf 9150666008041444212760) (lf 221207) (lf 221207)) (node (lf 120410953375891) (lf 765686706262540296) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 882803388063301680) (lf 16846332147) (lf 16846332147)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 774698305241579536) (lf 1106053) (lf 1106053)) (node (lf 6509830169) (lf 837755297430192156) (lf 6509830169) (lf 6509830169)) (node (lf 14295916693) (lf 9002812823478508863496) (lf 14295916693) (lf 14295916693)) (node (lf 139104664461525) (lf 1098989367538040880) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1138699) (lf 963877534318641198) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 9298239972726016966702) (lf 1433647) (lf 1433647)) (node (lf 68725987057749) (lf 1044912086343680012) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599021) (lf 9003056050843736145988) (lf 16980599021) (lf 16980599021))) (node (node (lf 1204243) (lf 1135043458626453624) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 76972189679628) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443580645) (lf 945837291111645204) (lf 16443580645) (lf 16443580645)) (lf 3375385)) (node (node (lf 1946378251) (lf 6420169582758764707864) (lf 1946378251) (lf 1946378251)) (node (lf 1053962173398212802) (lf 1044942872669577284) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091621) (lf 909834881834975268) (lf 139104396091621) (lf 139104396091621)) (lf 3457359))) (node (node (node (lf 872488965) (lf 107212584845336) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 8855220876281263800364) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 8707854069482969071624) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 7748524321546269409330) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140957195) (lf 107214598307894) (lf 1140957195) (lf 1140957195)) (node (lf 62125695672337) (lf 102261024423994) (lf 62125695672337) (lf 62125695672337)) (node (lf 138553297944732) (lf 8117513225325939146764) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056863) (lf 8707908148962381332554) (lf 1056863) (lf 1056863))) (node (node (lf 1946361877) (lf 7822122127965194256400) (lf 1946361877) (lf 1946361877)) (node (lf 138550948757660) (lf 891794096455729172) (lf 138550948757660) (lf 138550948757660)) (node (lf 16577781927) (lf 7748542319452104507412) (lf 16577781927) (lf 16577781927)) (lf 3227941)) (node (node (lf 51129237020685) (lf 6862972505321892069400) (lf 51129237020685) (lf 51129237020685)) (node (lf 1495254456089477132) (lf 1062964968028889170) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16175194319) (lf 1062964968028782628) (lf 16175194319) (lf 16175194319)) (lf 3375457))) (node (node (node (lf 882786900221427845) (lf 878297595318222876) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1400875) (lf 927836087681400876) (lf 1400875) (lf 1400875)) (node (lf 14363033752) (lf 765688905285795852) (lf 14363033752) (lf 14363033752)) (node (lf 141303956283625) (lf 909834881834975288) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 774698310208405636) (lf 13087014984) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3825623061) (lf 1117024657037197384) (lf 3825623061) (lf 3825623061)) (node (lf 876645) (lf 1044916484390027284) (lf 876645) (lf 876645)) (lf 2105473)) (node (node (lf 1237015) (lf 6715398548333900709904) (lf 1237015) (lf 1237015)) (node (lf 6778691653) (lf 129749620613156) (lf 6778691653) (lf 6778691653)) (node (lf 16175145191) (lf 801734195516096548) (lf 16175145191) (lf 16175145191)) (lf 3277107)) (node (node (lf 10805813389) (lf 1080947480969412632) (lf 10805813389) (lf 10805813389)) (node (lf 1966224) (lf 6124985639985762959368) (lf 1966224) (lf 1966224)) (node (lf 132507192107241) (lf 1062942977795948586) (lf 132507192107241) (lf 132507192107241)) (lf 3244397))) (node (node (node (lf 40133315338247) (lf 954870334929666092) (lf 40133315338247) (lf 40133315338247)) (node (lf 1417261) (lf 819750794525327406) (lf 1417261) (lf 1417261)) (node (lf 9224371956933029675210) (lf 8560054939110678544396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 1098999263142838328) (lf 16846315707) (lf 16846315707))) (node (node (lf 26939175854093) (lf 1135023667417153620) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407757334) (lf 666607518017028104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925315) (lf 945837291111579668) (lf 1925315) (lf 1925315)) (lf 3260675)) (node (node (lf 84626873552489231146975240) (lf 79171280240656) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 98531217821732469624815622) (lf 120952655151152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 97860293378084) (lf 16040943787) (lf 16040943787)) (lf 3293509)) (node (node (lf 778255) (lf 6715389547731715719196) (lf 778255) (lf 778255)) (node (lf 8929206032956583854226) (lf 909801896485879816) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 108856349229104) (lf 16577880243) (lf 16577880243)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 981891930814890000) (lf 1597573) (lf 1597573)) (node (lf 1319069) (lf 1080949679992668188) (lf 1319069) (lf 1319069)) (node (lf 117112149942421) (lf 1044909887320424456) (lf 117112149942421) (lf 117112149942421)) (node (lf 1117027414004498644) (lf 1062977062656868400) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5033517067) (lf 1080959579020197934) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 100062001168438) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725987057693) (lf 8117450174931155845132) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050869) (lf 8560235114981610897478) (lf 17249050869) (lf 17249050869))) (node (node (lf 10134659219) (lf 6715299469142098378768) (lf 10134659219) (lf 10134659219)) (node (lf 12550758555) (lf 891789698409218060) (lf 12550758555) (lf 12550758555)) (node (lf 16443547845) (lf 1098959680723943444) (lf 16443547845) (lf 16443547845)) (lf 3490073)) (node (node (lf 6107389979) (lf 702645111196188696) (lf 6107389979) (lf 6107389979)) (node (lf 8634058124478159274122) (lf 945864779774967878) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 1062957271447273508) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277139))) (node (node (node (lf 1409392645) (lf 963859940656201752) (lf 1409392645) (lf 1409392645)) (node (lf 11745419399) (lf 8855256905078282829868) (lf 11745419399) (lf 11745419399)) (node (lf 16577650899) (lf 6272559594774731063308) (lf 16577650899) (lf 16577650899)) (node (lf 9150697582724241866934) (lf 7748542335944778924082) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 24740957921293) (lf 107214866546746) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 8855392020763685584954) (lf 1466419) (lf 1466419)) (node (lf 778331) (lf 9003001976861882023948) (lf 778331) (lf 778331)) (node (lf 974943) (lf 9003002015344788996178) (lf 974943) (lf 974943))) (node (node (lf 83418980732527781374738436) (lf 9297861653864642740240) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2097312) (lf 990873288258060308) (lf 2097312) (lf 2097312)) (node (lf 66528037642343) (lf 9002920916466635718676) (lf 66528037642343) (lf 66528037642343)) (lf 3162407)) (node (node (lf 10478164982626875817996) (lf 8855220865286147522584) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12322920488879339913230) (lf 1098999263142862940) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911055) (lf 1062977062656868388) (lf 16040911055) (lf 16040911055)) (lf 3490145))) (node (node (node (lf 4765048839) (lf 954870333855924252) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 8855392013067104190508) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1794139) (lf 882782497342259212) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 1062957271447273528) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1171471) (lf 138551552344136) (lf 1171471) (lf 1171471)) (node (lf 7852154901) (lf 8043744299713359953998) (lf 7852154901) (lf 7852154901)) (node (lf 942187) (lf 9002758786880050085908) (lf 942187) (lf 942187)) (lf 8658034801)) (node (node (lf 5838921751) (lf 9297942718657935556624) (lf 5838921751) (lf 5838921751)) (node (lf 125358554259650) (lf 990883183862710310) (lf 125358554259650) (lf 125358554259650)) (node (lf 16712081641) (lf 1044928579017981988) (lf 16712081641) (lf 16712081641)) (lf 3408183)) (node (node (lf 121506572181645) (lf 9150539907251877609496) (lf 121506572181645) (lf 121506572181645)) (node (lf 102157552558725185994768402) (lf 7231790284410349322248) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175177961) (lf 1062942977796014122) (lf 16175177961) (lf 16175177961)) (lf 3482023))) (node (node (node (lf 9739988966106397196292) (lf 1080958476085461027) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 7822257252446690033710) (lf 24741897609229) (lf 24741897609229)) (node (lf 9224371956382669815962) (lf 76969572433932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 8117459212916736180292) (lf 2072701) (lf 2072701))) (node (node (lf 10035244958226898321416) (lf 1117010368419266646) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 100617260679318) (lf 74773166489608) (lf 100617260679318) (lf 100617260679318)) (node (lf 8929278100447367282850) (lf 801722101290909716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 10330428900450345598984) (lf 8855391997673941401616) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 963883583311200390) (lf 882803389875388466) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224444023324234301610) (lf 945853783786012708) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227975)) (node (node (lf 1319055) (lf 8043555121041219354652) (lf 1319055) (lf 1319055)) (node (lf 51132995624981) (lf 1098953083654012936) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 134148203675696) (lf 2007157) (lf 2007157)) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 1135014318145765392) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 8855392004271011168284) (lf 303139) (lf 303139)) (node (lf 16443416773) (lf 8117450172732132589576) (lf 16443416773) (lf 16443416773)) (node (lf 8121147479) (lf 1098976173398360114) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624254603) (lf 1135002774548742190) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 954863183003811894) (lf 131403384971431) (lf 131403384971431)) (node (lf 8389369885) (lf 8117459182130410602508) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527069) (lf 9003002008747719229510) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12013723795) (lf 684626314640162832) (lf 12013723795) (lf 12013723795)) (node (lf 1532061) (lf 1044912086343999500) (lf 1532061) (lf 1532061)) (node (lf 6912794663) (lf 8117450179329202356244) (lf 6912794663) (lf 6912794663)) (lf 3473693)) (node (node (lf 14698127515) (lf 6715389545532692463640) (lf 14698127515) (lf 14698127515)) (node (lf 7315628107) (lf 945866978798223434) (lf 7315628107) (lf 7315628107)) (node (lf 1135037413930598572) (lf 990900775847247908) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359063))) (node (node (node (lf 4630683653) (lf 1080971123154092056) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 837764095133827116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16577650839) (lf 7231790286609372577804) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710259515496) (lf 8117513246216660074546) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 80999653353768227677749252) (lf 981891933633462330) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 92487031319406406267060242) (lf 116554675683400) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1827031) (lf 765693303332306964) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 9003074078436385194076) (lf 2105591) (lf 2105591))) (node (node (lf 117108525703317) (lf 774698305577123856) (lf 117108525703317) (lf 117108525703317)) (node (lf 614467) (lf 6375735332) (lf 614467) (lf 614467)) (node (lf 66527500738633) (lf 8560280123490093989908) (lf 66527500738633) (lf 66527500738633)) (lf 3162411)) (node (node (lf 10537361557) (lf 7822239225953552613400) (lf 10537361557) (lf 10537361557)) (node (lf 16040714439) (lf 1099008066416705644) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946281) (lf 9002812839971183280166) (lf 62129856946281) (lf 62129856946281)) (lf 3195235))) (node (node (node (lf 13355786375) (lf 1080971123422527516) (lf 13355786375) (lf 13355786375)) (node (lf 129204227498123) (lf 981879283209945132) (lf 129204227498123) (lf 129204227498123)) (node (lf 104576584825608357357895706) (lf 990868890009763852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 1062958370958917688) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 113262784675918) (lf 9731956875) (lf 9731956875)) (node (lf 7852040213) (lf 1080980466318442580) (lf 7852040213) (lf 7852040213)) (node (lf 1990885) (lf 8560054943508725055508) (lf 1990885) (lf 1990885)) (lf 17249050865)) (node (node (lf 14429659287) (lf 8855256889685120040976) (lf 14429659287) (lf 14429659287)) (node (lf 1026937276495052932) (lf 882798991828877354) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 3758489636) (lf 7315742795) (lf 7315742795)) (lf 3391803)) (node (node (lf 270363) (lf 9298140881439586730008) (lf 270363) (lf 270363)) (node (lf 120410953392339) (lf 8117233999950018412552) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 9002920928561263624234) (lf 1990771) (lf 1990771)) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 1116987276527599660) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416805) (lf 1116988373153153070) (lf 59926672416805) (lf 59926672416805)) (node (lf 68725987057755) (lf 1044912086343614476) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 8560199085085080240196) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 79724190736521) (lf 1117012567442522202) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655833) (lf 1044909887320743944) (lf 3825655833) (lf 3825655833)) (node (lf 7047258149) (lf 7748434233061047418900) (lf 7047258149) (lf 7047258149)) (lf 3178765)) (node (node (lf 10268893321) (lf 981863890047156240) (lf 10268893321) (lf 10268893321)) (node (lf 40136939708425) (lf 108858027065400) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389533805) (lf 1098976173398310948) (lf 8389533805) (lf 8389533805)) (lf 3162443)) (node (node (lf 1826971) (lf 9297933718055750565916) (lf 1826971) (lf 1826971)) (node (lf 64327672045637) (lf 882780298319101960) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566549) (lf 990899676335603760) (lf 8389566549) (lf 8389566549)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p26253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f563eb87d48f1f1f5c3c7479d8fce1e723a9c7e70ea51e8e3f387a28fa31fcc3f847a78fe61e9a3c3c7f30f0d1d7e3f9875e8ea31fcc3a847bf8ffa1efa37ac7fd0de91e963fe87a48f3f1ff43cf47898ffa1e223aec7fd0eb91d563fe87548f8b1f443ee47ab8fbe1eaa3c1c7df0f051d2e3ef874a8e931fb43a447298fd61ca2374c7eb0dd11e463f587908d77200c35d47c38ffe1aea3e0c8010d751efe3fd86ba89b31f0426c47bd8f7e1362394c7bd09b11c9e3e284d88e4b1f0c26c41f18e5207c238dc72703e11bd639281f0801b1bd400646f38de60032377c6ef00191ba6374800c8993082c25a84c90f621fcc38d8191036a1fc4330867f0f5e1ff43ae82d706190c261988308861b0cc4186430f86620c3a219c4b908650ede25d83b687b70d041ed4fa1896a131a261c4b50985131625a84c486bf0d0c1af435d86860d720a6c4bd02993dce1148f729edf0d247b74f4b84223d2a7a0c3471e813cce1a38f329e5b0cc47964f3b868e3cea78fc33d1e3d0d6e1a1835a9f3f012c76e4ee38a223b8a76cc4a71db13bae0268eea878713041e1426584520992134c22904d1099e114826688df12f4237435986860d621abc34306ad0e5e1a3839687230d1c1c8438f868e0e3a6e7c22b1b9d0fa61a483e8847f089c11f426b845209aa161c22b05850b1e11582c687d70d241f5437b868a0dea221c4bf08850b2e11582ca858b08ac16242c984560b22136c22904d90de61a2837886eb0d141ba4377868a0dda1c9c34707250e561a3839487df0d241f74477897a11da239c4bd08e511c625e847088eb12f423a4ecd868e3b327b1c2291ec53e760258ee6885701342154f9b8a1e184a7ccc1731f2f1ecc389c7e70e253e562d882a49f2700fc1a94f9189ce184a3acc7e70eb13e3e2d885dc9f1b14bc293865686bf14541af4f8b8b12163c27b435386760d4a7c4c0e11df91e860c881b488bb0ff474244318db212e422e83d30f4a1e9c3fe87f30f5e1e8426381e108613e1e36c84911ef63e1610587bb036a1c8e3b3872288bb065c33183d308b93e0e10c8188899712d4265435d808e0d722d6c5ad0b5613da7c0c15d05ed3dfe25a86d9098e18fc7bec7b30fcb1f9c3f24f7b896a082c24884c69ef30e6c1d48cac9eef350c74683fb1d6d38467028cf507f638427bac6df1e5214ac27b4f73868e15d427b4f7183e607ec0c447458eca1d127b7c11d07dd14ae297852b0d993db6109818887db0d2408e83ec9e531b7c7944f6b86920fb27b4c7cb0df71eb437d4f67868a14941bc4f6581b20a627b1c575015209aa7b0c6d10bf619fa2dcc4fd0a8d16d615185b90b6a13da7afc2230122095a655c99b124602dc4d44c95992a32ac64b839b196932ae64a8cab0732326a7aec38309fa0d4a655c39f192b32ac65383a519293d6e1d0839d1d151dbe3d6876e9eb30cb430a4f578a261a84309470d8eca1c327aac3a5074e2f227a9c13503693d46286852701a93d3e2d38335055a036414b4f4d8b4e16042e44f4b896a1b6c2644f498e7e1caa7a3c0d50dba1b327a2c09704a93d0e2c1857f14cd140628085090a0a3a42280cd970a023662176c33305d91be637c876a9e83027c1c84f3f897e059c015819904051d1e3fe8746836712d426481b31e7b1ec4332c7f30e350356333866509ed0346068801101a93cee04f83929e731b9419b4f378ae20e4c1c780230cda13da79ac19308bd3cce04f83949e6314342b4859a8f6f1ee43db4f2f80923bc40154f2d8cc6065c1864f2b8ce63ca62d586cc9e4f12f433a86cc86b701341ad4f2581c23c8e10e810c9e43179427b86270c2d3c7e28f805706dd3c761168f1b80f23c6639686f98fda1be278bc10701993c5602a8f1382d601ea788c1db01a53c3e36f86a69e1b1bac3b44f0b8d4a1672784c27104591f3e3ef87ce9e0f073c08280ca8c9f18d40b482fa8c93192432786cc9e0b1914781c7170f721fa2780c423028d3bfe0fb81f5054e1b2417e4efd8b620a9a0a6c66908e5051e0a68013028d3bee77d827f04fa2f2277dcbc305022fd277cc09d01953bde2ac8ef58c9a19543664ef3868e15d405483929de3046408b82029da313042dd83c28e7b08ac76846f78dee1cf23bfc73b0ef71eb43bd47738fd61dfa375c6eb0ee53bbe3b987eb0f8d10ae1a1842a8e7f1fac39f4eed8eea1e026ecc15f04051e5e2b0855f1bb11bc63788796800b001400087c98a360db2376c6ed0f911d3e378874e8eeb1bb43ba4eeb868610841ac47398fda1ce2774c50f0a223662215c51708553b9e1a1851106b510ae215835c9dcb1ce43f687409dc71084770c34306b93b7e62b851118c11cde3f587369dbb0d0c1ad47098f6a16863eb870882cf058c0b3802a8b3b168426e859c82c305940b0802a9db7056c0ac802a9db319a40cf8472875b161405d83ac8fdf1d743fe87ee9b9f046c163461b8102021c01546158c36137c30a4c6798e2319c1418dce98e309fc13e827118e135366288d6b04f6353276bcdbb1ada0a046324ed5850609fc6414ed3991a03cc60a4ed1823617ac1634ecf9d9e394c1ce8e629d9f0e841d38e4e9d9b066c0cf83949d97089c00f84e9047d08b610f822c9d931b0c763c06100ca080a762c04902953b0e7618ec5005e00cc61a4ec59d862f3401c8bc09d8700c401b803d1785) (q (ReplayFast.packedGroup 6 0x428e04e8264a1430e0428d805506dd427e28b835c8b730df428d85b8a13b14941bd509b823a052284cc517083e0d7284bc0471db940c62d39030a12b0cc433087be9fa73f4c11650939aa60df46aa50918dce3f0a7f8c6e30aae17722f9c5f31fe10bae31082b906020baa847c6610d01423605c8209036d422e28b8f9ea113187c31f50878b4e0ab42e550858d7e1b242ee50838c3e054c219502988fe197c3ffc6d50416409c3ff419b835219d423940858daa40a203fc19b0332021403f802aa10302c40c781b6a0ff064483ec661061941ee10487af0f6a1bd42d081ad01e90bbe10884ca82af188c0ab82eea0f3087479c507784a23f8a83ac497036d381e703837f1c0141ce2858352a0e33cdc342506f899641b43ad87ba9e5f02741148f2e9d570c0c755506d8606054431082ee98ff31fc14182811ad131fe63f827f18c141ae8358c7704fe3152835c2830502357a70bcc9104fa362265ccdb71c2e09f465c50698b021a12833c1690885267623f899ca0cb197c7a65063841e05da828c61f0c813aae0a89050824b32543f38e7d07523aaa090c1250242080a830c6611f6d417e2c1857f14d941761ef8452a0b726ac2bf89a6a0b316142c189e8a0af0a046d9505587860f1a829c493092a123451050518db23f6e1078fdaa09f06741014fff80ea3ffa810c157204141362ac8248a0970274824c56b04d10c3e3ae830ea08f17ac30b471f8172082438ec7ff0e1203e215ec13b028200aa15dc2bd05761bbc37883da8e37010c065416f8e3e06c2078c1910662082407881b101de03cc38d871302dd03c638e87190e261bd4078816ea08b144c309504380a608ca820c2870b3940fe1e590238b76408a81ec07502ed40ee2b9826aa07306341e55037825e081c0da503584161ffa819c65f0d0140c615685c89f773eec0dd502f825e0ae480ac66103220c3480a81b4a05b15fc7a644c98daa1322815c0450119379615c8de49e5b0ae479642c382360b0a814cfa1204f3cdc33f4f4d8daa3d32812c349068e11c2811c0eb054d408631182eca03f006c0a1501d8bfe04d46a1501b8da608242c080b70e1540660d18202a02f0cdc35f86c11eb9405639087608ff3064433087f9036d3d16389871a8fe7160415786d51e963d143da86b30fe5404e391867ea023012406544c9892e13227aec235054e080417e425984b206360758f5c825b04b40c6500f85fe3f723b5c6ed0ed5403679b8fa0a017011c1ac500980ce10f4296837aa00f137427686169ecb3d941da50058f4e1ec2801c1990336186a79fc0c51e7d40060cc819b00553ffe0a881769ffb08bc17e478b8f4e1e2a383c70701f53fee2658f9702f13fbe2d380d90f5e1ed43a385a10faa3d3c7f780f89ff331f463c839918f53fde1ce8e029feb18b43664ff3870e16a41da4ff18bde1b327f7c27b0b913fb6376872c9fd7017c0464fe99fd20e9c1d08dfa9fd337fc1ce8e0a9ecb3d9407c4fe78b421ed42624fe58daa3e827f1c1910cc20c3a7f0c56b04cd376625f8dd8827b04f409c802a9fbf01d407d4fdd842201d47edc4cb1f2e05da7a2c6db1e8a3d2a7e7c0b71f9d3f6602583588e0f1c4c3834fd783223f560db86650f6213127dac4bf1f693f4e39a87709fa301d407e870909953f3e15780d904a203e47a787038e8e1c0a7e6c08b04323efc7e5c20103113f26331838708bd3f1e24b87d29f8b19d423b4fc384360cda0c6c18d03691f4e10582af016e3d2c3e987b503d2168407c40c78b2213da061c0c7018600aa7e0c62302ae10ca7dfc08b043204327dec04901993eee38e871302e51fe634087238e461fe27dcc15d05f93ede36a84930b0a3d327dac6350d993ec628a83569f4b054c0bb4f75833e11d23f5c53106f51f4e1058fb08d5b3e942e445cd8cc21fac2d382510fa61d1c3ae8f75052d171e2e686ad0b8d3ece07082a49f633d2c79e81b69f5f03847ca4fad832206da7d5c09f01a53ea60db8fa79e7a3e827d2c7d909953e8e0bf82029eeb07a418747d98f6e1f627b2c7890e053d762dd82a49eb714441ab471f81fa168438f4f518de21db27a6cfa11e8b1a0479bc7d10f613cd60098f6a9e531d143934f1d9bea37b41d48c769e131efc3d74f0781b203ea401c217066d200602c805b04051f6e37987248e1703e42e4870b0fb51ee632f87b88fff1b5424b8fa08ffb0fe467447fb979a0ff45fb47f38faa17223b1c5b1054517d63b187ba824f049c2fa82c88fe3089c7ba44318c3e10c20d9c20b03651fb60198f1c898f1b6426347eb8da63d323f3c3a31eb51f7e01a8f5c8ccf199c79447dd866a3d923ebc2271ea11f262b18f448f7312dc79a47ad867a1f223b3c0431e0d1d961a38f36871313fc7844297866a0a5a12bc22304ad09561118254867f0cfc1c44369867a0da21b7c33d06dd0bbe19982ee846708841194231844208c214cc33505310bc619982f085d70ccc17542e986660ba2185c33106150a6e19a829a857f089415f43d986820f621b5c33d06d50db619e836c86e30cf41b843d586820f521eec34107b90f5e1a083d688bf12dc22f43b589760ed20f8c76703e11d8e3b387628eb71d9c3ad470b8ece1c2a390c7b90e411c5e3dc8716801b1d94006474d8eca1d3239ac7650e691bf63b286fc8de71eb437947018f5a1c023ccc7ad0f31) (ReplayFast.packedGroup 6 0x1bac5838d2706f20dec1e0843d1666170467646dd88ae19a41ee86cd0016002436e4ceb8952067c2594b339a620f445998ceb0b0e19dc25484b31a0b067c23b4b339a622ccc2c38ceb89a6150c31e8d0c96672ccc33b84a9096611a40e98202960f0e0402a912300f20ec407683c891930a0c116872b0f221bac2f083950726115c1d89123119200241ee842f06f6399a464c283045a1cac22b8791043e17841a088c90dd20f742178283045a1ccc37d844f02d602bc03b48c9850608b439586eb0762448c25e87330e021bec1fa800b077234a423283bb19d601dc36e816b0d9a1ef622a8629089d1b7605f8077035605ac25986dd08a915f66a48cd11a6a15f41c9872b07621bac89183b91a5518061d18d4919a218042b18ce10af616fa300c57d0e561dcc1fa8d41043e178404983410e52146c695837907620cfc22b82d5223a34122bec57d0b7f0b54682422589be13e426d8341189630d4626821f0bc218041fa872b0e5e311c3e782251882146c394855f0b7d08963de837906f610bc21e82250772310a3e2c16b08a908961d887910ee617842af822508ae0cfc00583dc844b2c1c1e084a9095619dc2c385bd079e085416a904f059230ea006c4df09ba13e426d802d0026004400783411a8a00346ee8225189630d4626821f0bc2180439586eb0f221f14621855f0e52146c620837b085e0b541ea8c3b08ae116488e8c468f8b0e541c9845707620f54891842f06f631023dec27f1871180626f84f905aa08b461d82790af630da112c2251a92334416d8d148afb08b413b8ce10af70c44164422589be137427c84db044a15ec669857d199244641d18cca8afb17841a0851b070223241d18ccb072a0e4c22b83b122461de43ba87c50de21ef41ea857d085e180431c844c8af70a0c116872b0dd615ec1d18d3707260ee41d891231a5915ee141822d0e5a1bb4395821f0682178488683a30af61784141822d0e561e44693837b085e0f5422b83ab1a62447625484ab064e0b22886c5e1050608b439587910dd60e541c9845707620f6c1ea8009085e0dec88e8e6785b6342a675c0f319d5089626e84f9044a1cac87f8cc30746332c1ca83930772115c1d88cc9221a146c1c080550f261dd41b6422589ba136c1a087911cce334c66185e1044a045488683d908ae10bc1ca837b1996332404980550dd1399e3c884dd1cce341c88683a308ae0e5469b4e67850613e4116872d0dda087c1a085e105aa399c67d857b8a360e04394857b0a89399e88c83a319f937765e68be305b62f52006c4df09ba004c008800f022600342f08ddd05be2fd45e18e670f361d1416b8be905920c1c1888e6117cd399e1ed8457072a0e8c5f74ddd9bba399c16f85e10226447c16b84dd22421e4c3ba83a31aea0e4c1dc83b11ae6448e28d838100aa0db2890c3db08ae0e541d18d74a23f0b5c6be4e6789b613e416f85e10226137c26e834105ba0b24733877d0f361f341ec83db085e115c1bd8395223e146c1c0805506da151446483870e4e15ec6d5511f9b420e8c6cd4e67860e1d146c48e6106223542730c56104f63d7a6eec2df17fb0b7462a400d801a04da386c51b0702151a09bcc6505b2324a006c00d1b760b6473a400d89be13e40168013001a2fdc058c28305a6303c164830706223d245fe400d8226137c26e84f909b600b400883411bba0e8c6d683950726446422b83b11b46146c1c0805506da23243be87790e1a003437880b107ae04dc217816b089d3776089802d0022003c10f8283045a0b6439587330f221bec1698ddd00aa39841bd842f07ae115c1ca83a31ccd37763c886eb005a004c008800f06821ba40488093223e0b2489083811bba0dec21783d708ae0e547334ddd86223772890c0af00f1447e008800f1c7a0e541c9845707620f5c217837b1c6a44761c087ac9a8b137c27c802d0026337c6a28e739b720b647394d4585be0b746c34cdf9a8a351c6678c4905060b5468182c9060e0c4466f8f498ac208b47a48f5ea23718d4833511989ba136c1dc8379222f00641c95115807200cc5e251138042034a888c021019d443e28785e90ca6185a884c6a105164422886c1150bc60f6a885c69f0a261862884c5130ad2167a883c7370461441600c80cea187010c86151038026008406650f38a1a43ca880c05f21d943fe141822ca1fb01e47b48544a1f7146c2a250f980ba43aa87bc50f083e3b8287ac4ed04d91be601a83530df201e2879c5d70ab143c6272859ea18f099c8638264a1df13942cb50ed820e43ae0228185011943a60a9905121cf3c0c0b950e58ad23cea871c5130d3e18421f4c46107d1438602a807aa1bf18e42a150dd89da184a37fc6ff017d436e39686ed0b71436602a816d00f53d9608383ce8b7f146c1c080550e561ccc39686eb0df61bb43d6807b00f2151410680db0b8216fc7b250d78aea02a413650d58b821512869cfed0a8943462b08728a19f13941c950cd822617841ec50cb8de21de278ccf19045943262988069047d431e2728019047d43162b48f32a1870234860c019019942fe026842706b142f631c8454a1770ee477950b98a360da285bc4611e6542d621a90b380be0dea858c51706ad10962128356a15f15a42cb50ad8a22425a771c04d1dc542ae3e78586a15317ac16250a78a1e185a852c1d71d89))) (q (q (ReplayFast.packedGroup 6 0xcda784c6631e1146be1568a309f7704bc1038fbaa35b076c06851aba24e132a8d4c23505f9469e11a8fb8a34b04cc4f951a3883611528d0d1a11b260e7c6c751a187360e946d3519f80be3d9a8cec0e10541170e3da87d50b85466e8cd8d8f0746315a8cdc3a90736316a8ccc0190119465e0f981fd021946567488eb3073a32f28c9c11f058d46460838043019d463e1dd8f3aa31b017c1bc518b842a04328b1c1990251435601991629ff7083c7fd4fef855e3fba7e8c20d1fa1419627d90d4997311fc8324c7f98fe32e2834c6d320d141d610590749fff08347ff501d893a407241cc20b107145462409150a1ff00e487f514f89fa453a7f9c0dd1fe53f260cb8fc8898f12d4263518784f6461a8b4c6e7066d05960b29168a0cf18d483351898066089288ac04122291f7e19d87de8f93088c3e4504b8512412a76cc4bd1db13eae0258faaa30f02442b08254a30b11841ca51839de2052a8c0c045030a05228bdc4a522f545fe31082eca2fb027404c82a4a2f70f7c8bb50718db615fc8389034a2f30084009810903a203328bbc19f08e545d627484e10ab145ce0338376a2e307ec0fa81dca2df15b41cb516d8a520de28b5c063040545a611d82fca2cf14741185165a2ca0b541698d2ca2cb33ec16f8e349cf339e472482df1a0539e616a82d31a8d39de73c8e7b0cf239da8b1cf1900ed45862f982c8898313040718202a0cf1034833483989023e8241bc837107213da242c3d3090a34e2170c2b905c1457e2d984f6a2bb036c2d283b6a2b7029c2338394a2b302741355019897a40628abc6e51f853f361098fcd0116031406091559db606228a8c19322a1454e10581b4a2a3082c0db514f86fa3e4a8a6c289019d40460ea809d050a40428a5c5eb0c2500061b7800106a545263bd8732a1b300c486c51478236052a8a2c1d52021450e021809d1e2d450602481d5028544fe04e82689d8b046c0ea84231d8944f60ea8ec4a2771bf43be50d1844613ec86851398bfa2b8a89bc0530fd944d601c84ff04fa08b23b5c76b06a544ce28e8053046144c62b5826aa25f13f41c1854686bf01341af47d98ad616622e4c7d90b9144b62f5912b82360b221b6c0570a3e0db2377c6f10ddd44a610786d91f42449e7be8644a24b3e647d05121865a12a2878c4db21e1447628a8f9ea21b1454865c41906ad0d76205835c93cb17ac16449df8c72114a4cac99513ca276c24b89de93cb120424589e49ff31b0c0fc83369fd307642554f499ce63e82789c5e10fb539ce3ec85ca9ccf07842654ddf813a37762b5859d064209aa6a2c0ed079934a6148823098371b543424bbf9fd23fe25d4c4930c822cce7be8fa0933b089c12247eb80d21faa4cbcf7d0c8126564ca899d132d0d9e023804d1752306c5d482df06cd1fee02b823086cf2ea4023804d19be0044026804706ce1fec5df8ba90a12178438083f1005a08b4395879107b6115c1ca8bdb08b22cca5dfc11317520b6c026804717a91fee13782770ff62f421b3cba90e02011c0268bbf06ce044c5ed83a1166710645ef43678e022ea45df84ed0bc20fc4023804d005a004c0078d29179a2f6c10f850901260d9c3958cdf05920c445e8827704590d9e272855b06821e4439486e907b210bc1b38b329a531c045d482df008e2efc5f783a11a512efe009802d009a011c5df4d2988322fca5dfcbbf19bf337c16a82d71799337e5e982df17d12efe27682c9060e2efc60dcbcd05ba2faa5dfc5750ad20b7c2848be117a20a0c7a44ba9808e2fdc0268be305b2306a599c37b17b12c1e86583d48ff70c4413546018d4a1802380c07d06ad1b76334846e8c0315ac143859e86ab15ac2cd422589fe08b209bc569072502fe2ba839481633fb4116407d8096011c026802d0026004400784f909be145c28a83550a22003411283fd00de30cc3fd80b1179501be0078011002600b4112806f07fa04da037c00f0022004c016822507fa39cc0378dbb09ba0e8c6d68393076213e488c8da30a360e0402a91230efa1bac37e87c700f2151407688c880df003c0088013005a08941fe8e7309ba13e426d860100de3acc1c983b100fa08b439586eb22460ee4750407d802209bc13b8de304d60c441698e4a80df0ff4037827d1c3101be04983fd07ee3afc10f8113005a003c1a0822d0e561ccc3b987910dd21bec38080551d420de41bd842f08762c1c037807d01e63862037c3b100aa3a840498bbf00de02fc1df81ab095612cc22b86dd09ae0cfa583c13100da02fa300c00f0022004c016822507fa39cc27c8283045a1cac399872f0dd61e4437d87010e961f3c30048c98b7a0f3a300c3fd07ee137427c84db0c020e4c1d89123119204cc09a8077000e02fa464c0f322323822300c60107463ab2300cb070c0203cc1d18e0e8c030e8c7078e9506f20dec1df842f087617041d18e0f17520acc1478601035602fc0488ddf04da0c8c1344601896612ac33b86dd09ae161a112c4df09f2089466f457d88aa1ef437186cc844b377426f84dd09f2136c11286010afa23246698d3705060e4c11683b10e561bac89183b91a59232626e84f909b62324665839307622ccc1d887c70dd6448c1dc8cc8966713e488c8cc907020154891870d0efa18e437e8f1308a92326141822d0e561ccc397872d0df61f3c37688c907ea) (ReplayFast.packedGroup 6 0x125c3c647238a26165a12ec2070e4502ae12e80aa951b0694546528d814a4a0a945c11d02894a260a882e8a50f15fc75f511f873a348a1f1c3e308ed11d688f8cd087c711d41f184b2a0cb146c8325285860a4962511c49508fa288a941c56f04d946ce26083c6a02b0854064810c9ccf07d48d9478d825e4052290c5f91d1910ce2868520876f15b41c9436386c60edc3c687890f461ebc7338432a503026c04c8202a4ff018c1bc5229a4522fd293ec56f04d149ee15c9020a4f3029410151ed841647b293bc1bd01a549d608e8142a0ef00840a24ba9841e0c145d44723825e1c8a3b0c49720ee49d43b082810e42482293ad0770fde423a939c12f040e1b442fd90e69e1312d478488388e47197c24581930e452ea62fd86d9175141d665f827519a13e9e24b8fa720e949c62b78266a4df054c30f91b9860a46e2936c27f04fa312a184c20b0322481c2fa8308a4d7210c19688209c2f41ac70b4ce184fe09c4670506382a218848315127a44a187c893526988f210b2933c6a10c3149961908a40a38714a48e1524f93f648f652484910262083403a84c5249e1ec40f3923ca4c700741bc523b844e090a3d3c4bb1f92198c3d34723836a1c8c7b050e782a2188487351258daa44928f7c6d5025e47ba24ec49d247549663689258a4c3057c2265259841649627a9c1911ea544961078133091e4492796c75d1e5947be24b91eea4bf01240a1525d844e08ac17c525b8ade44fa7becf7d0c8547be1038fa10f661ec4389866523de05ca92cc49724af17ec5d447a78f4e1f0a290c5210ab149562b2859aa4a70c0c8e8515f8b6e457a928c6d10bf21902927c491026213147cbcf9702e1493600b802501a546e609985fd21cd46760a8820f05fe46e27c2c2ff12753bfe80b82351dfd208e411882509ed21d643f888109ed21ce439887509ed1aae11482272339191e7c289a3026a2632321c6470d56190a925c6d50926130a924c6d90bf6130c923c7b30f621f943e886410d623d82922c493091a2962921c0a104d1490656985fd15851e2e7e4878b1fe548fe83c8454a47b19948a9523b8cfe48e639181b4a46f0c7c4e5430b8cc20c2a806d00d211d48d62048476a457114c9158454a46705a411f523182a248be36a8fdaa45b1b048d891fe975302143588ba8a4570f7c88d522984e22fea638c267189f31c4627522780ba02327bac4a71ee9439e8738640a44b1b642655223817227c27f3cfe701e93e667cc84c4a44304bc10691ed01e6475a8ffd1ff243316bc1e451d7825e40d424b87b30f621c4c332817103ce454a60dd00d18353cde2fd8f36a34b04bc0998a1e9f0b04bc8d24e799f0a3e826dccd5b04e63192667ce79199e48646dc41bb8376475a634c5fb0da21c4438b87d10fd219f43588640940b281462a827118d1281613e82731aa124ce49982a91409487e2fd8684a43b09cc62b5205817a0644902521b825e05ca90cc2d705be35ea90bc6c10d92195a4aac2ab055e25524a7c2ab055e253a4a8c2ab055e254278fcf1f0ff548562fe8f76a4270cb42ce52118a1a0932907c6d5091e3e822e1c20f0b8548361a6849b192d482e0a8917ea413082c7d6506f8db2083c83752078db6132a8b2c6db0985333e73c8cce951f4594547520584163ea624a8fa89ed301547b490faa407188418186448b871b6c2e184ca9e8b3d140b94f039e0605da900c72f0e960ad282ed05d08a947fe1e791fd8d8246c28aac4e309c245528fdc51f06e147e620c8e9a9e3700cc8c4838100aa3c6a8fbc1771e0619028fac16905f90ac6116872f0e960ac28f9c41d2375441e883872aa3e3006c04651d3857224f2855d0ab0e5d1c2610884cb0e1203d23fdc51f0ff5337e09191d28377337c5f182d3181d06e60dc81df037541c62fd907083c300f411641798c8e1fa438b817582f207840ba4f87826a3e1a8f7c1e703693cde24b90351e6e41a28f6c497206a3cf40dd40e786f2039c15051eb92c20abc4e051e9885e114a6acc45508a610242214aa784ea3542546c1a10c35261e54682a9130d25864b083050602245a4b0c96105fe248a494c929025e24524e0caa7060a0c044e04aa7954e0bfc4f34c4f989e35628f3cc3505ae314a8f2c41906b1478e16b8cbe951f368c66482d71ae5262654782a91311471e04d91c6a3c3027c06751dda3ba365a8efcd9718c60e746d551dd8502315a8edc2811b4146868d08dab1b2e0e646d94f058c423c147ff5093a126355a6accd5904e6318a8ecc27517cd313e1408275189d475e66f8bf6932f17ec4cb84caa27317ec89c51d58352067c197492192420aa44db4a7d80ce10f41bd497192e20aa453e51d386260b228e8c20f23a1403e0a8900ea3a318840a886d909961ecc831c7130eb21f948bf817305ae1902176c9a7146e29a40a882ed20c6298a176c6210e1e1c5c3aa87e905da0ae4520832114d6473e36885fb0c81473636c91cb841e132a8dec5350c892fae6c091bd17d536de6db8da106fa365a8e4c1d501a1471e0e180ca9dcb05447ed42319dca08c278fc73b0ef63c7a8e2c4191fb1470e1df806906f146660089198a3832fdc1bf8da2a37f015437c51bd86fe360a8d5c6d9235546ee0ec8146a37304bc7cc84ca88670d8c21951b786420b228dacef1028546ce100810c9ed33da403c51b1843a)) (q (ReplayFast.packedGroup 6 0x264a3e1c4fd07061be231dc6e72361171610b85c51e72275a2e2c32d13b217144df8fa9063e271a2e2c32913460cb44ec85fb0c7218543688217066e0c7c37389d3138e275425a83310cc2160433e87f50fa21f5477f89b30b4e0aac3e185c50c7637da050c265014249e2381c0d90b4e1f7438180fa9ce70ab42d386db1ce6478a7e7c6db1fde478a728c2091f9d381e7038e50a6e315a41ca536f8aa2155427b536d89e2138c2cf536b8d8a110a9b4c4eb09c615629b3d2f31c560b4c69253658b061614571505fa0be29a42c28aeaa6c713bc2708596a6c3136c1bd535f89ca13742ac45ad8b5a17729aec3b9233d4d6e010801102854d6628e8544a6af041c94b535584460244374535381e643f2118c2910461306e36a8c1aa6a3044c1fe934f8bc20f6a67fd34f1a0e0fe467f534f880a0fec721534d8a2a42ba118c091269a133c266823104a94d3611691070e56134c39f8254a54b13fc8c48fed0e19441e883822c9f530c0415c86210cc23ea4952534b8dce17727d4c7550eba3ea23ffc4970ffd4d260fa83368c1b04cc10781728c0b183430284f6834f14941ba41a3834e068a984c04326114d1e8488558a68b0c149395343942a04bc4e6534188362b72846cbaf07f62e42809d01321194cfe29290b2a67b1a8c259533b8382051299cc4df06ad4c8e1a385132645068e0d1802a9e0b0c0c78253378402110a99ac1fd08ed4cce33484769f8b06a47e253318cda19c427b4f518a0e3d42997c0a707294cb616f8b48a657076c2595329896a2afa83bc01120ed4c9e291862d09ed4c96025809f01993dbe7b78b42a64715a427b5321960a4c7e16f8b08a63b2cdc98dc2df16954c6659d931785be2d3a04bc4bb096e025c2b1833ea62b13942cd5313886a2e7a988c01b02894c3e08d81489edf44d45b34415882a3dba7a8c3f906a63d44986c4b7097217841ea530b85be2d0a984c09f00554c1e04e802aa17312ec25c90b8a60b11147ad5303896e12e408983d686bf01541b5419588420d7a04ac73f012a095c0ca86e8a603142c11652ff805e01e297ec77d0dd61cd43e391890b0643ea97dc6030c12457a97cc62b0d99031e2c580c6817f02a405f52f580d24bd297bc6290cad36e66dc827d04e231ca888c01322213b1e763823ea5e74bcc16f82d519f1488e05d9222a5eb14c41bc503b863240ea979ccc705ae35c2920c5f305892b0692085ff0bf62b02978d2f111de17f448752f18bfe17ec47652ef9a82348c1cc8d34a5db0a140684e0b85be33c22f8ce131c160e8c63e45ed8be217b436652eb8c5a1b342f88442a5d30a2c8d652e78a2a3b72972c4111f614b8e6568cb7073232723f7c6611fc61fbc7b052e18bce17943665027841202dc0db448f8daa123c2ff8661204e130a96fc50d0ab14b76313862509ed16562c68594a5b70a147d752d98dc63e2c31286030cad40f6106903ca3c71b6c177438d871a0f0a2e5c6d705de1ecc3da87e50faa18fc35a85ca9a9f478c6a752d78bfa17fc56952d58a5a1b32969c52704854b461bf8e04a59f05740c452cd9b3e0df46d8504d844e13ac271904ca597090c2938558a4c7139c2ac486d89d6498a435c86b10da00aa93fc4e724fd4b2626d84e50b3101360268358871f15c41c752c78ace1662962c6c70d7a1772961c6c70d7a4ae42ee51538dae454a95cc54f0aa6035287ec0550b8213ec28d838121f93bf68b481f71df93d2636d820b1e91044608981111c49173615585cc886311ec2184c67989e319a95bc579257110ce2e78432a4170c0c90550ff8a0a43fa7bac6691ee947d631a91f4a31f15b48c7406f87e201ba15dc341057545b66f98ded06fa37ba7ead2b7240d3e5e1df916c9a9b083c7cb4c679a9a3f54633827719014b0602391e491d723d447e83d311d54afe02f916c9c2314342cd4dfd8a2a425a3fecdfd0ffa38428d9c6d721d1172636d85c8a227465c73391b29fab353413c8c669f33083c7cc4e699db63e0a728cd091a2e0fe46874e079c0e10141fd8e689c0f39641fe8e508443015c11080970fb537f670883fd080a37f26fcc0132225300e24a820b1fa9300688d845297ff37e46018c0106fa2ffa6fcce0707020e0c6fc52bd88aa11340af8442a577315c1bf8c58a573140c2804dcb9b9609e46b052b78db639ca95ac25118d549869308188a1cf0c0c87343eb82420faa011c0150046034a8a9d2070a8239ca69ccd3907f2347a677c1930902454a3fec7fd19dd1ab636d86ac8b93172426252b388aa0f842295239a4721a02958c7870f6117d681a85f51fc50f8e0d183e2a51b0224126517f8c420c044cbc6d9132d1b2e2b683bb071d15be365856f04da4a3405082029f5345fc0f3830c9d0308447d44c958bf2123c04247e7992a04943f383ab074e3a027d4c0b91f514abe093911aa55b015c1194f0382a63c0c82852ab883a1152847c57f211d4aa602180cc8f4f120c3d352a7855a2a0a952c7e1239d4a8e103902ea54315942cb5225842248922cac59509ed19ee3e8867aa53f09341228083047d4a761269227848a010c91351278db2449a94dd10324bd4a662fd8642a3f7015c8fd52978086023294ac5fb0bfa25ea78cc21123551c8639081b880f73c6403d5293866e07d417e50c1801e4302948c37d21f54a3e1be8a8ea01b125c806478d8572) (ReplayFast.packedGroup 6 0x1dc5bc8055180e264c101817f233203b46f38d710b82480489a49938216061c8cc4739875200341d18e23061e028c053801916f20ee43e283c906ee36f439c843d00a6080c0858c069067147428d8dbd0f8a38823a0c3a9001a01dc39c8e210fde379a39cc3a9001a0e8c711830f0152374c03b87c51b7a1ce46f34111883a102420d8cf91c4a38ac08883411e250c3e00683a9106636f403b83a31c46379c1878c0700a61fbc39c8e212176374a187c00d0752379c4198dbd00ee0c3c89a8d70861f01dc2e0851d09f60ea40068b790756389c1d18e230e561cb439f86eb0dda0c3c2a18dd30c7215d477990bb22b60ec41de8e2100ae0dc42178453030e3e8a39cc30f05221d0439c9166906701dc27d83a30752003471183ab1c4e15e43e28e211bce17043f78c0700ba379c3e28e210a36089c29a83471c3635c491691350e5a1bb42a186390c7a38ac20d8455011605fc0448187079e0f2401585dd0dbe0ef480c84a88fdf00bc9a94427a2b6080a03bc00d075201dc2138cf88fa715c423283948f8b0ee497a44279ae20b6470d4077875200347148077084d12f605183bd0721109e00683a916f20eac71383a31c4612f423287c51dea0ea400683a31c4636f421387d307620ee4710851f00ae1fbc1b8877d0e6a43fc6b847ef885e11323e9c3a9001a0e8c7118ef3078e0f246e985bd01da09ec6f38291061e1d263a0874905651f162e983bb078d1a0627384df0ab112f61d583a9001a389c2138fe880ef0ea400680771c510e3e232838e8383119c0e084aa80ef00341d483a31c460904603802f084e35c46f390ff01e61ccc37d84bd2232155471080550f8a01da25ec3a307520034711922d0a4e089c21383470756389c25e868101aa4cc4254468196f23bda25ec3a9001a35c487f872f0e9609046038de701e60a0c2de82b4884f0ea400683ab083a389a006c3ab097a0034213804c801b0eac00684bd1a0620d4680442786b6109c2888e44897b00341d183ab0d0212f477584191a011a0627d800d0d020e047758cc305063c6c97e80ed22460ec41e44681801a0e8c1d5868100fa33ec85f8e308d0338e485f8cfc80fb44641dc8edd001e0044867837880df0ee41bc400d801a01f420f806e80fb1064006406f875635e416f8e46801b00340098358801b4ce4340806b02560e8c1d58579015a01bc3e988350fde0d5c8588359001a01f471b47d380de4ce4340812b07460eac056806b0af220cc3f7853506ae42c41ac800d1c7d01be99c868100d604ac1d183ab0af202b43f787d31c7e20cc29a806e8fa71a0409583a30af202b441a899306ae01f626e911906b2004403e83931c8238bc1d883810fa5264e0358e3700df0d5c858806f06b11fbe7b584350fde20cc25f8e3b106b144486548339eb639123f7c7ef070238c425f8e2c8fdf13ec7b5842f0fde12fc4198d788fdf13ec6ba87ef1c5920ce71887efa5fa42823e9c4fb1aee38bc97e91228f530ec4891468187460eac25e45858bd212fe23083ee897b0d5c805835909ba3034604801100fa4614605445f846a0a9a1efd2af0c9d0eb626e84ed0c310c3e1489186836b13b41f741a9836a279c0d4830f23621b840d4430f92460abc19589a885e312fc7fa41b583521b7c8d881b503520cb4655899b0642272c0c8892313c60f2424a8e81031a4824354824f061e1c620dac32b035306a44f5924b13c506a64f189eb0f621f440d4899b036a0bc419489a885e327ac36a858509261a020dac661246d06a63d887d10f5e1d743d98759245a06d449180e1054a093c4f589e30daa125c7f189cb063a26a42c290330d0227740d483ad245a0384153822f043a1ac432f89dd097a080c0a782f108bd0eb64f5922d036a248c07082a5049e1ebc3ae8fe313960c744d489e3092e1ec433283ad017a06e21d6c7b10fa20b5c834863b13cd06d64f589e30daa08441d6831d139619841ef87af0f621d7433287d10652266c24b819120fe06d416b867e87bf0eb44f183df206a27aa1efc32913350eb64f1821113d626a415789e7075a266c18f906113950eb64f581ab206a3cf44f589a91336125c0768cab1dfe1b9c9169151241206e44ee89cb1e4e04d44eb83df075a18dc2a790f11f1d0eb625e8497245a17b41d643df892e0f7c1d6cfc5070a40d495883ac8f1f17cc165445fa02e270a0f1c4df0b2d03f61c38663032e3f2422f87a903c61e3c1da40f781ee078c07e45c5866605440f8445f9f42401422f41f993a6271c4d187d313aa42f44eb86e51e7207e42ab89d30b8a264c3f7891d041220cc41a80d1211e26cc2d88f8f1dfa08e496c89d91f6e19642be508f93a617144c984950fde247405b87d313aa42f44eb855701b20aa438f8c7d13b21a8c3529071a42e3fc23e9c9d30fa6268c4e3c5c513260cac18e89d90992271a3e9c9d30fde24742e28993092a1f4a3fac2a901b203e23f7c5c51326087483c89d70fde268c19589d90fea45a44e9907113a91fbe10e908f0fde093c07082a50d820cda847c7ef136609444e3907913ae0c844ec86150bf618ec4ec826f13aa1604155859d1c313cde369908e8fdf087479c89d724f227643f789a3043a17144c983370dce274c79b89d48fdf49e44ec87f5043a17144c9831d1e72271c3f789d6a4f31b848d849bf8d1e4b0a3fac5c5093e)))) (q (q (ReplayFast.packedGroup 6 0x130a3ffc8250f4213cc27086130ffe423c447820f06521b440148343002e0d240a18fa3085a473c23c8b32911f1ffc42e832910491ffe27984e10c26005c01481ab028620943d091ef025e345c2fd89068f430d1c1a487ff10820ca448388610daa083c24b812f1f421ec43328cef0f4245423ffc5fb060a20f419488210ffe198432f88ca909f38dc4478825076622541d98829250a0ca4427488f904a13cc270861306860d242238b071c6e1b442fd83b3111e225482892590fd2213c92bc7b7027e49a42614b07960e38de1d9889c960f13cc0148301076642f4443483789e6138427784e9068a0d2430f8621106e446c4154825a66e13cc27084ef09d22c1c71b882510ea212c94288729c6f2c1c01284ef076609a427080170b3e034c6334dc99b92357c13b8c76960f138410b92d9266e13cc3098e37004a13bc1d9826909c213cc27483370d9e1b9c2cc8c67160e209443a8871041e11fc18292569c6f0d0c1a481db1c6d4cde983808b266742441e75307849a13842749346a5fb04fc2164f8381163e0a96dc20b224d4b662528e1aa09f0d141a4861f0c42413a7e9c81d11c603647e948f1897212dc47851df81b603648ef48cb868e0d2446548db868a0d24453911b11b54afe89190829c8b0d141a4815302a23912958c6211c894abe458854111494ab61a28349110e446c4474fa3868a0d2430f86211f4519ee33d87b0a4e70ecc4145239868a0d1c91bc3c7079e038e07183c2a447198432f88bea42f0cd41d98894a41323ec7e288c0960f13cc270802509de13a4583887304d2319a583c02509de2c1c14652018b4a169c8efc8df1c5e22528e8c2ad076620a48ab889ca3770f1405c88188f730e1c3dc5151918a3f1447f41ff83fe1b32877c62b05f13c5e0ed8f16a1bf12e425b83dc9fcf08447f34ff58b4e16944718fd39c5e22727ddc479092611f448786dd11fd3d1628f92ac9c8b22d488d88f8917b0ccc19a888690ab11f43c54711a66e0f0a24ec34706924cca1d9ce4521be454410e8f39002e00a4877814309e6215418e82c91c5e13841a183450692184c24e88e310c2243c462884106620644103812f1dfe22cc15c902f05fe054467d8479085a12ec27984e10c260d1c9788d3707663d1224ec017005243bc0a18855063a1c4424e8eff22e9127697884f309c2184c18e83450692127446388bb105a1b4409a8305040e43a47e9911b117912762798029063a0b2477f849d1fea210a24ec191040e04bc68382b9115222d433086d109391c468778855063a1c444108843105a19842fd87ff10791c4627984e10c26005c01490ef02860d0c1a4842d08f2215418e83051f763c940358eff22ea04bc7e9817503221c448cdc665206d45d642988631f5221427ddc305002e00a4877814306860d24216847910aa0c7405692db050a3ecc3648fbb10c6492442e4fbb860a0d141a48207025e3eec0a781e702a6110c45e88f911ea1984368857f247143be42a80e11f863efc36082851f65215642a808b21dd215610e8f391dfe005c014814309e6138430982c7043a45a480291bb23a245d48cd8ccf0a8221528cdcccf0a82466c18088a4a3a322cc4308907233a210271fc31120d1120671f848110c546ee4868905121620fc942885ea3370d0c1a28413151e333c1be88a511aa235c939882ea2a349e472250efa49a3c9286fce45004a13bc194831f04d643768fe8fb2a17b0c741649068a11f0ca44304fad815a3eb2834c21b02ba275c17d48cb90763f1441648b7868e0d2445b8fc5119541861a2834902a2054c827c8af223623ca819c191206d409636c84c2a02f085c79c5005a00a241c36d890aa00b1b5c36c89049feb3ea44154fe989c200942778017019e167c6de4481890224227e9c8a3105a231493988c69f47214488d8858890312044804f138656166a36ec34706921b72788c66114e5391671783c89c8322d48e889089c7f38fc245849711f538fe42e847f10b538ee65b8c3101e6385271bc1d50859127609a85ff093938be2dd8345068e03ac1e14e2d803e005c714d091011938961a283470b5e0f0a711c6c5257938861fb83f317ad386e0cf90249ba7126424189009b7b0d0c1a387e69af303ac76849e593ca049c091814c8b5b18ac17d81f51e71153626d84e70a9a16b26bbc2d720a134062bf85c899fb084c8274caba336477a346c6990d1a1b32606c3b9026d302e2f683ee98130fc422a4b798d1e43c2055c1a501552c1e18e826c94e7125c1058f4c93d714b431490b293cf15cc18c826c93c711ac21649dd8b5e4afa209d2f3082515962b285670d99276626d90ee93a7142c4e949d78d7e0cda304c4dd21b9180e301860909ed274e0208fd306a5272e17f8a72938f408c77949c38452017c1a28043260d0f8e1f184ae934710a48dd499b850e4122419c28b1e211d0607180df07251ce634f8722854f038415347018e020d622c2c56b05124562213d22d0bb9104e9b38d9887d7086c967430f8242118420483eb097e10e4276842684f72c1c8504111a44624fa03bc4130b0900361d4800d0746388c03b8833061e02a46e985610446028c053808f09f62de41d58e2704f61d046038993040605fc6f385c11ae200e489a81110e5a115437690de84f700341d487391c420e8c711830f0152374c13d80a3014e) (q (ReplayFast.packedGroup 6 0xd8c06e88ef08f6409479687ae8cc70d1c1a486590cc63414480467f8e2e198407e81ab01ba1d6c258878b09e6138430883630cfe1c5c1b186d103220374474820b201a3e9c2bc80ad0e2119fe3688343068e0d242fc8ead1d6e3a3433f839d07f61c843fb471781fa03743ad878b06620d8c3d089010cc6242436c88071e121ebc2d187a51f92239441287168f17127c24d88ee8eb703f406e8345069220aa38bc025002e06ac06687110af2064407e836301ba1c5c47489091032126c36885f920251c5e0c886d904163a04806881e8e23037407e81ab096636f207ec0fd093a07cc06e83450692275c95e40fd86c603f447d87170db24814196885a8b4b1aec1d9889081fb03f41b180dd0db211f42d2836301ba13cc01484e10686005c1a4832d0956185c0a592148d77084491280bb0f6a16843fa45a5865621bc902832d10ad03f607e80dd11d20ecc44a8025060e13bc136848309e613841a184e9002e1e2c46f83c51032233c195834d10e6033c05d92b481fb0f3c25186bb065a0ecc80287110b4a03f447d885b240a1c5e19588708e23241447e8855113103f6388847d01f91c46198836301ba413c3d388e88d774014198836301ba236446f88e111ba12d4218847b0cc6236c26186210f6e1f042d383b31119128e06e83450692209436492bc86c703741a28347069223b448384b50eb612341b184a3121640147fa91650f5e1ec43e88711118a3cdc35d4711894603741a383491f8a1c5c25487108e2f0c9c1b146bb921e3dd447f86630e2e1efa251c34506c60d2425188ff068e341436280dd2579128e1b180dd08ae448440e83c50d76238a1b1c81d01ba23b43dc84ab11fe128c1e288e306c62352251c8610f7223fc0c984a3120e0374476848d200a04d40d947b9868e0d247e288c50946241c430820b01ba23b42468fd689471ee443084f309c213bc27480bd09451ee648388610416207406e88ed091a0d141a4890f0966483c38887af078a1e9447187b911fe20ae71187e8903b241c06e88ed091a13cc27080250686005c1a4881d106218444158861019a12cc05c8c97195e0fe465b482b903a20ac27784e109e613a419488749063207441584ef09c213cc27484a29057241c06e88ed091a084426287b50b4202ec3fa8e368fd30d1c1a4847719d611ba386ceef0e191d6e19a8e368e2f187495e471181ba13cc27086111216037447683430692243c9b184990afe1b1e75a8e8b07f23afa35dc8d501ba23b41b1c343068e120c1c3834d1cf9037606e890701ba20e440e83b3113a0364447884106c60cac7dd88d5110201d405d8fe689470cac43a40dd911e0372123c6e11f85037606e88b306c6128c1a2834908a6446c6778247239a1ebc3c486bb0e220f1492986c68e230d141a4911b24a61c26452807510251aee1b188b301ba0d141a48453223633bc12386d91d561aec40983c91c4a035c38480bb0656219a35dc4a31d5622b48e687af0f120f1435d46c7915a1aee4538ff307664ab2123c363094603741a2834908a6446c67786bb101220dc41582470a6a0c0478c424786c6128c06e83450692114c88d8cef0d76007c00b808d09d20f24717823f048d1aee1e286d9107620c423e84c30f5e1e247f992728c8b0d141a383490d8a1b1c38841978656493206ec8b306c60d141a4904f11e6446c22388af107a0c0c46b80dd200a2414900819710ba1aec38b87e90c8a150446746bb888e20f410383450692446c45781512435065e45784a311f612dc90b904f064e230433182b90d761d6c90540dd81ba081c47b40dd878a237c1818151094623ec25b9217140a1d54836822f1f12225406e86f50326065c465885c940b1c3c0b9812f11ef0cb442e48d7888e20f41a28349223622bc1818151094623ec40c820d11ae1c3c7ff88ce91af20648ef84b7242e1bd43ff819711970c9c46048b3a3d2223e8488839079d213e19580ce907349e41b14825868a0d1c07148078db220e23ffc85d242e20640c991df0de9128e25186dc8a73081c106880a86c70d8c48785391086114c18283450692446c72047a1868a0d2430f92b08c4732fc66c82d519c514f65028dc88a730d8c48784f309c2184c29c8301116a223c441890906c6424448683b3114214f440f808b260d14f61088fce8a73111c47c861f06860d2448488d70db214e496d864510c6495c3f445398a8242444864363904a1e8422383630a7223dc311888f116514e6223861f0c42223c4554363904a213c3d084470ffe1b5427984e10c260d8c46587e90f6e1b541a18349098640d423c842d027e223c18e917486c7213c3d084470ffe1b5447b88d50a7216a406e83628a73213c3d084470ffe235427984e10c262c1c3da87d50b42201c59986d5096a0ce44718fa3103a3f4c10885392122242a29cc747066a169c1568f4f210e40c43df909501f239842b0853d0a72196c7944fa3878a33be91692389667209442787a1088e1ffc36a84f309c2184c3d787e111962c1e36a83430692130c81a847925fa2182465c5fb239e18fc180821b22d24abc447c4f3005242f23ffc335120e23cc82788cf0da217ec25c88cb0ffe1f8431f8541111d232e900888fa12224123ffc34706921efc84a865f24111e8641287a10ffe210441e8837239e1fa43db86d124b2208496c883b08fe) (ReplayFast.packedGroup 6 0x21442e40fd86920d1c7e2834507660c8418f80fd063a049488d88f1002e00940b580290286081c09781310196065c0c9814b1c8a2284441881f066a036405b86f50e3206c20cbc891102e21c415480b71871052e1038193091640dc38c86650f623f9483087fe826341e406d4125824a0bfc10388bd01b622d445488ad110e122c22284b7032622ac81b81530e3241e437a80d91025049617f885081fb00a41f8816b002e05141908349068e3f1427984e1068a186407e911b02660494431885b10b217fc1e98d3c824b00a41f88017028a13cc27086190692049448088f909621212092c3f1095a407207ec2ff09e600a4163832107e2138430c816b002e051445a88510bfe04c468382cd19a50376310830124a1036e11080dd024a036c11080fd06c6037427984e106860d1c1a4814b0c2206cc25484b31f8a231c2fc847b1d4e3a0c7bc83fb03ae34da0a5c0db04420d8c06e84f309c20d0c1a38617029617f4741414b8656088406d84e109e6037430b81b302960d340cb414b84de0d1c1a482951d4e1014697814b194a0ea43528ea4852b09bc1a1834707f20fec69b814b0d4a0d420d9c343068e0d2473e8ea307f23ab20cbc029003e009400b886a8297075c92640db8442037406d812588f20d3c36e866281b703f41a3834901b63f14460812506920d1c7e28ed9093a08840c580fd0b52214a092c34901b603741a2882a81b7088407e836301ba13cc270834301b6052c47d88b7024a0d3430884a90a4224020a5c19701b6088407e80dd02962304467834d03660a5419384aa852b233c1e280250686005c193885d019a46ec90641b384420d8c06e84f309c20d0c30884a90a4224220a5c4b7032e036c71280d7068a0f14717822101fa0d8c06e84f3003e138401284ef09d2005c1a486d909861ebc3da85a1024a184425492bd089a187488d823f117a3fa40a580ad019a0c8c4639223102a09b444585f90f7e084407c82931bc1052e25b8e2f06860d1c2b1845b0f7e2efc0a585f907f2228414a8dc082973a341ce8cb6824b065c71281fd068a38bc06e84f3005200942778349024a19ac192826906360cc41634125832e0f1471780fd06c6205444586bb060d036e07e80dd0366036c45c88dd024a0d8c36c822101ba13cc27083430296184447285f90cbe0ce4746414b81fa22e4110836301ba13cc01484e10686005c1a486170bfa0c9c0a58f7681b703f41c388bf06660c841b181970442037427984e10692184448085f91d6e18ec06d433381fa22fc06e81258cf612aa06dc3630db2130c3da85a1102e169443880db042203f445f81970442037427984e1004a0d0c00b83470646216c06680b9024a03d464b859300d60fe43088e3a836723ec1c388de832f088407e836301ba0d141a38349032e230c7e288fd096e120c8028905080e23ac88d88b10666188426187af0366116c3df85a3247106ce110819706920d1c07e88c31f8a037447e8483094606cc1a18e7d0cf70c9c2544407832e2414802822106920d1c07e88c31f8a23f424183630bfa130c3d9879d080e128e1a688d28367065c482819706920d1c07e88c31f8a23f442f81930442120c1b180dd004a0d0c00b86d91ef612ac3d78789076622647f988e10946033440d85630172325c1fd81b28cc71e2c24c871110c519167678c8c8ac70d0c1a383491d463a141ce8cae8663446c2264197832e138427785630662165c1a1822106921ff406e8029002e0cb40a5456381ba13cc2708616866308841b185fd06860d1c7078e19073638120cbc1970692187406e83452579065e07e834706920cc42b181971f8a0c1a2d4cf8706c5065e19880dd09c213bc1a18347065a065c2558f130fcd158e15583b30642222a1a7c48d090623ea198c3630dae088406e84f309c20d1c1a4861126c60cc47e28dd309520d3c48484c30f661f942b185c125e218fa2b1c34306921b1a1a7c5f9250d0cc627984e101ba18441b186d7044203f41a183471182231c24985f90afe3acc7488ebf067212a432c87e8860f0cac434422181ba088447780fd064222ea110c0dd01fa22ec33b8349068e3f1425484f309c2037433b861106920d1c07e88bb1f8a239c24392f1060d03f611080dd0cfe0d8c19886d109e6138407e861125e223a4249885706860c1c2b185a9069e3a422d4c343068e15e40ed83508ac719841a3833908f6076c7bc447b868e0d3c759433989260e6c33d924a860f13842778343068e3ab4746839d07364b8c75f828b0b3d088619884f309c2037407e8611060e0d8c014801f004a13bc19c834309d20d141a383490bf2126423d82cb076609b411f822101ba03f4259833106c617e427984e10c220d0c1a381db069e0d468ca8f791d060e8c64e434f89c213bc2d442219d5a3adc7468e9f1c8e37846e385e3022a0d3c1a8851f0ac608822d4c3290b3d11ee1a28349223603742264431841a439a198c0fd068a0d2423d911b11f20d8c06e88ef066224042188908866303f406e88ef0cfe218c3888345069211ec88d88f90972198c1b187a10662191448488e50db216a2388c4791c36374a23dc0fd0cfe218c33183630f420cc423d8e1b121211e425a86d90c8a23942d4c4c30f5e1efc2d483b31141191607e867f10c60d1c1a48d0501ba1914226447b81fa242407e8901116a))) (q (q (ReplayFast.packedGroup 6 0x1d6e4d38751a4a628da3a4c4190e011c8620d86188e3b106c2544719801e407a38bc653208d1c5620e91808e230c0c870470d8d42167a385c5150b35189e00791048c4b189c31286c9018e3fc2384c46513c516fe36a8fdc88eb11d416f85be8e0f046c8a047058e1a428237ac11307f60f6236ec40b1eb51aee05b871c89d70eac701401d89d6007400a8e2924750c8e16f8cf68327064c19144eb8d7613aa363cc5118ea0b5464146c3840e1e3235dc01d002a455c046923a89d7138c11384eb0ab2091207cc21101f11aae33290268d53144c933468580ce45aa341c53903b915d6054857504d103a6074802a8cff02748a6467b84e61d248c3466b82260f6a331c6c30d82080c764815d08f645f411f465f813649da311c3df25ea47d22a5c45b0cce15622a4c4931a0113362a584cd0a9114a629492d48c07147c02b829106e21dfc3fd4017802e180a2cac0170b29153600b854c8c37005c4df4605802e4dba2e6c0170c0916d600b93088b53005c99845a5802e4c9a0d1c0170345160e00b92c28ac7005c79f4539802e4002290c017257113de00b92dc89e7005c97d40c7802e031a277c0171cd113a600b8a8c89c3005c80144c3802e457a258c0171f9901fe00b807e827b005c09e42bd802e0af2256c0171e5d030e00b80c28947005c7c5449d802e1fc2245c0170b69121600b87d68907005c7a34481802e3c8206ac01701a9058600b816088f7005c76d4167802e059a22fc0170c3500ae00b802a88b7005c27b445992aa261a1c3c3871dad101e61b82df18e50f4e8f38c64876709f413f8c9a870f09f413f8cbc86c7010c78b434f80824c021a4c5b108bd0d1e20f90b0836302740d843458da2491a1a1c20b1cf10ce618090628667082c8eb43318daa1d82193c0bb0b061c2a191c48b206d0c6e1cf8c1e85f308ac1138f8085c307dc19b40238046009e3558227204608a43b183ca8047008c43280270656227a013c02310ca009c194884c804f009c413820705f2221418d8889066640ba011c2f9110a009c413832311360c0c011831b11120ae47d4920b113e1d5c1968751109a04bc170432385f22214013882705fe41e4408822704a2225c15782f9110a0c6c444822b1bc90be6115822705f20bdc35f9348804f08ac11380271f022212013d15700460c6c44484f5045608a444d82b91f520c0470f8dd11ade227c7ab832b1c3a09e44324023804e227c2fd889b0046213410b831b111208ac27184f1044e43bc4428329057221948b488970b32160470e82db1af9009e011832d1099008e19388270646227c0d585f70456009c1148015025e050c3118331065621946608273004630d2198c229045617dc31182d5065621941388ce4864f0c8c123889e864706ac013801506460c9c413814306610cce24b889286630c6c444822b044e43bc44282ff057204bc67b4327a2ae0c8e2fd889a86370c7c190831d10ca08a4011936d18cd0c2634286a90d050c1e21a87ea8577192c32886cc852b075c129c09f1f79092e2e885d925c1088628584fd1ad106ce23b84710cd212ca098c1690c6a356206dcc7b1bf60ea470640298a1a165a012c50706a5005e06d90791192005a00fc3811c99005e00f824b10fa00a4458801704420094098881b041a01d47ff87150b4206cc1d988988497005c1108029004a007c45881510262206c03a8905245e0cac486414b88264a3c667401f8766036c2ab8029003e13a411f824b01b6005c0b5814a802f00a406d801f09d2005c1d9823f20f23ce410d883f011a155c12542518aae0912110c8d304424244417422191a60ecc014801f09d208fc06d8557002e05ac83c808d049506ce06c82a901f506c6142903a832f304c1be8c1681fb0dfc1c18e5c8053036c07e9079005221f42ab8e2d049900a618e802881fb0ecc06d9079032e03f41a283492236009406d8557107e23d444c881b11a6054c10680d9055240f403a8706832f093406d80fd0297007c00b90790119009606d91570049049615c8308804b036c83c81970766052c092802509e6007c27084ef068613a400b8345105220fc04685a70362208c195832917fe210c410883d0a6a125c7a441b1832e009441f80db20f220241d98829036220b472885cd24d506c60cb8025107e036c83c8809076620a406c85a702960c8418f8843203620820cbc0db0dca46c40a58125003e0d0c00b83452122155c0468bfe8297009406d863909e6007c27084ef09d2005c1d986e52362455c404808d10524744154883f1046155c18e824b00523b2a092c025105e03f68ab80da816b1b8c2ab8656804b04c40124085a5ee113a012c3b3004a0214014c0db09e600a416485ac804b021417f801f09d208fc01484f305960094277826d002e05ac04688a30e12204c443812501fa1c14332885103220834402816b00520d0c00b8345068e0d240a1812f17a240dc5e78bdb17ba2f645e981b104a6388422c8057016a0aea092c4e109de0cb410b88b5065245a44338599116209442c08bfa81fb0364106816b0052005c4288143025e2f445e7829101f5032e31582fc810b036c18f832106920d1c7e2816b0052009400b831d028603f442590790a72032c09282dd10b6218c32f84810109049606d90791016216c43180bb0cbe0d1c1a48c35188a310c16d8459010b) (ReplayFast.packedGroup 6 0x20fc34d832d1f862132139c88d10b20df413142719b72101c1e982731a9d098e131827104fa31b2479c107049923c66278e1706220bfc2d688dc91df09bc47588ed91da375c1388d8891db09fc55348eb9df2027418f826484eb09fc13a8d571aa218f46ad48e98a26092c30c48c191821eda304c5130c121662069c7c101a5239e3df9044916b36e4446863d0a79216642c827104fa31aa18cc31904cd2236446827104fa31ba319caaf116a2a5a1bcc63316f20de2472d22d269523764a788dc91c7262415782ab12ad238610e911291bf248415782ab1229236e46d8921025e24ca46ec95f055229c246dc2af055624a246bc8d711b62b3c4e792531531236e15589b114de494c53f48018dca200246cc68506f5235e53d82ab15912356080905491a709f48ed48cf8a561ee234ed22904fe4762348c6910d3923260fb88c89197042408082029193490c27287b8918f09bc6279145113d23162c486df0b1e1a3c461c62f0d992306362831505f522fe6c58d6f05ae331245dcdf924bd22e645c8c5690b348746a9426398b209cc6aa414b84c6052c42c488f9b6e09d484948599f5e06341e4476b88020fd22d8c3f5080a3dda11bc66f08b5052e131826f049a052c36f8f8f064208da266cacd11762b4a0a5c2630b624d2c126826f029608de898899322d1052e131814b1df906a6178863108b5052e13186e70b620c64366934b0ad6424414780230472052c27b888f08b5052e1319091049a08dc77f863b011a00b42d890eb22d2081413783190afa1b9c3668311063e4d2c2b588590af213e428981a9099a27ac0a544cd88a610ec0a541a987e201ac13185bd035218e466784130ed6133245ec9d105fe2a720d4c453086e10b423c88bd035228645698333159522f645e8acd139a2a5c9a28a14917b22ec2fd8c1a917727449298a9c917331641be8c60810b021422a48b78f7a10b421b8452916b3ea456548b386320cba458c5ed085922be6518c9d06fe2f2a456c1211ed51a7634e86cc9157447c69a48a9987e312c1cd8c42914f229c20084031cb1229e72984051cdd22961ff8d108c6714a41bc462f8c6618bc22d4261851e008c1308317114711ec101426384c60f3a450c68b0d99220e30a8883070d227e6709074913b15c4366487d9bb21faa439cd4d2395098e12680810116021c03588731dfe41e410e91b10d7a1b841318c7f1c2e22444e085410b8206a422a845305fe2aa4552820f066632e4506917b1545098e137922d1f660384147802322fa114c2b1887d04c60cba1d9c3b323b9226e1788f72913313b431b4281a4da30d41408cd090e709bc1268897113221cc7e1489984de40e48cc8ddc912f09bc19bc21d10e60cda44acd811b0e0df46c14893808619fa448c89115360bfc0d4489186020c144de488f85e2114a446cd5704e63182445c13302e9101e138827d080d222607583ca910f10fc22948859316260c53989349107220c4428979055e2b82442d295055e44e2441c5ff0bfa262c1578aea90fb0a3c011826b02ce21f2440c317014a44c243ec317040521d6347869b0d9921ce34d859c90e347d4229486f83f613a4050486b806a13f47b440bd89ee195a05dc0bd017624b2434c17d0306080a433c0a7026d21962f982f50aca116a431c4af096616a491a41b3836612aa430c20302c21ee2151d255054507160e881c50405217e289883d0b3d21761098dd890b7046c0d0483d8b1e1b7c12586871079216628a859e90af13dc241485586421612429c7bf08b50d56286835490a305fc0c38202909b466438d484b8ace1e72421d3150ab12106295823e907f09bc2ce483d8a56116a41dc993233205fc1014839801e0124967823e8a7314e41014837823600aa418c831026604d44884831923a04bc49746a781aa1a9a417c2d905ba35b2416cd6d1daa3862415c2d905ba3b5a414cc5f20ae359a413c16708852096053820288df16a423740cb81960bf4291855884f3359c6e682791c25208e70b906b1be9208628285091a910e5e08f8202834b34bc16f8da4834317cc16341818ae20e5a0bdc1a5034200aa09ec04902f606043e0813d019a06f43d2481f8a1a42ba40ec1f71f95206e0ae82029033149453e4671871619c499a83c2902f111c0984815a3361ec2409c311024d04f600e87c1009204f406646f58bc21bd2408c5071f25202e0de8202901310a48524807808a1ff21fac80707ea34f41ff8d1c87eb0fcc1fa8d24900f34e46a148018c56195a1c8c393072215c42394485890a00a214fc29f2505179e2868485258d179630888010bca179c2e988058bb61b32400d2630c211a167fc86848a533fe4294454b9ff2152a125cff904950aee7fc82ba8fff3fe492047fd9ff246d22b2cff90ac91fde7fc8c0a8feb3fe467e468d9ff21a323f8cff91de902867fc80a08f1f3fe43c7430f9ff20c3a3f4cff925d51f5e7fc91608f833fe494045ed9ff217b23dfcff925c11ee67fc8ec68f6f3fe497c47a79ff2460a2becff90af917ce7fc85f2895b3fe425641219ff204823d2cff91001199e7fc8666893b3fe424e452b9ff214aa241cff9090519267fc86488f433fe4795479d9ff23bda3c6cff91de11b367fc86cc84073fe4101478b9ff206f48da477f9ff21a141bc457b8bd615ea3b1c72d0dda43ea3b0c5e121a1)) (q (ReplayFast.packedGroup 6 0x2848ab88df0362313c18c87f111e249c20d8c10501c209bc050915711be00042a8824304fa06c41bc427da2ae451438380190b5a08fa050c27d04de0004140821b0486313c154817d014238fc18b83d285533dc496783d2850309f4070810508b220fc46f427d81c209bc00e800104fa086c7e182430a4e20e48e386630132451440e427d81c2041413788df04fa47241bc427d81c2237c22c826f11d644fc851804909ba13b418f832111b6238c30985fb060a345a082c001055204141208efc820b0aa477f90910002155c2588e17112200041548efd0962041414085cd1dc616640b6c7c50fcd04160008557212212c422a8e171df605b4082841f10550416258800105523bf42ab854f0aa64244283916903e63bec2e6827d08a61b9c91680e1003a166408287c50882160c4ca45cd8002155c848845305523bf425884551df645a40f98507245a154c2a780e1003a10642cc81050f8a160c43145a5888e18dc2b9c7bf11610aa684882a8820b0004082843b1009141e10b9168855300042ab845304de12c462783190002155c9168e1705521b9c7da42a981c225841548507060a272a283c807137111062d4847708821b32258c413039e45a2209c26f01c20342198c50d0ae503fe07f88508627193424142a78ace1fc2070c00104de41e49168313054e03848488fbf26be0ecc20940e1800241e49168313054e08748b480e1063e09a6000826f26be0ecc63840e1843a45a40009079245a0c4c15380e1000209bc9af83b3189e09a492180110ff90c4e070826f00920c4c0be865f11950c4e07081d504de22ea070c63b04de49e42ce800120f248b407082a7043a4d7c9b488e1189e15d4921886f04060f1c40c83c2854f3c9412082a681c309bc83c821d01da0004070808b21220fac91d81891ee249e4258815f1f3a11341f882430a4e0f4c3f5855921ba13e4287832f062206ea155c5070a164adc6dd42398a1e1efc30940e184de48b410e800122d246c435e82ab21ba0a9c11c80e1063e456426e879c81c30004155826f20f248b415382411f3a08748b4823921ba03848d886bd24f203b41978311062e080c3ce8a7d08aa13e428783f103750aae083821d000248ec1218527055603040e180c502022182155d1b10d9e49e410e9169015a09bc18990a3055616741bc43138002090c29391b10d7a08748b49079245a3e743ce845309be143c18981690c9e337c465431380020f4c86488d70626101a155c3310b4a0aac4da89bb135e082c24b85810ff1169619882ab131d16660828efa8827490c62740d382fa034a0ddca8f082606ec8df8407951e104c1bf81ba87a7149c3dc43c5a4aa1fc21d9c50d108506c60d8925b0fe10de634e88ed02da227a13fcd2b06fe2f82139c66f0ce6181211bc6cd0f4208da138c5770b49099e362869a820b0ecc1bf88d307660dfc95d827f194101fe72b8c1906fe397a016c0ff020a010c03f80c111450006126826f000200b4131c14b0086471c4288099019d052e02183d2805b099c01686df084e099c01686df00020074126814b04de1a842c7868f0b120f1491686cd0c5e424419683210ffe09c4128c71921d500b60008267049a052c137802d189e4d2c2d5927124fa490c18b883a805b09cc137814b049a00041e2802d0b32098a016c26f0296093400083c504ce09444468dfd10b213f42de90fb0f961dbc848824500ba115404683f1005a0d4a128c24d04ce17440a580010dce09bc1288f39080e01742b181f70a260de2139c001049a052c13783c504e6166612682670002101c0a5826f078a17442ec857921e242cc21d85650d9a167c32c85130002099c0a588b522d2081410b888505522a2c7db8a90880f176400e825113d6195c29885650496173435443c5a09222042b5924310750de62cf83c90ad20f0a000c24d020e000213ec82904fe09f465a400180022394133400184de41e4916824d0116099c0a580010632412444080df0dce1b34085888704050006446826f20f2093404380810116099c2de83c50bb24b9c229845510b210bc1bc83f109fa098c139851b21f61f1c3e586eb0ede0002139cc4f049a37f4139426784ce455c133826f0296213480b86e5049a101c122805d0ac60234325804511b61664140488f85fe2372426d07904cd166635085130ae715942cc440784ce41e420345639f1a195c315823e84eb03042b1426784ce09d42b9821b049a052c1378c4f048a05fc0508e3f062e23241014573829615cc22c88df04ea099c41fc3051c2d201e18089ac8ae7114c137899d029609341338275043a313c43782451c2e15cc188831f0c9e27044648c7f055609340a5880711ae0a042a089b9025e281a304c10304050cc64cc89c9136e278419889e88ae7052c1378c4f048a431c0b480a0863315cc18c427584ce09340a5826f00861824045845911d6086c7e186bf0dc2238c2fd88ef060223747dc815d0f82231c16c82750c2a426422387eb109a223c41f484d829625442c08db6907f052c4b8427584ea36ea34dc5770c5d18264798407849a010c13783d3a38e466494b87670f49099e0a5826f112e11641e982670d420c847f088b484cf09bc0a58897080e4b241e98459253e182445a856b1c7e099a203c26f0296225c126919913360f4c22c860911690f4e1378897049a) (ReplayFast.packedGroup 6 0x46446542a181e63192013c18d25ea009c93f82a081d30394074426b86e609aa444d15b1111229671e839d19091a3610691b28a47148c34643ed8bda0fb244fc6bf113d228e007931081ef02e407b45958c0e1a1c2948594913f1b1436481a8913b0e741d48eae9107220c17f83051471225e7aa8c2107562f12448c5a908ed1fa621b86cc8faf251c05c89f88d77084435d462f871618ba3bfc15f0fd11a1621190a686ef0f043bf437586fe31020cbc68504061dfc072802a8223046c3eb40fd86ea0ddc2729116803f007c07e8196817702ec088488f8a423c3a446c0f3183d222e90c85dc91130ef410148858ada3cca441c99f060226a2435c8a71a12229468b401f9caa007c608486190c221ac1d383a91cd921ae64883a519191666441886b074a1662441ce571cda0e64732427d8c76007486b827d1ee52206104891e90fb0844105891090df264426684c91389183e303860f08b521ae729839f1c9d218e3e080cc90c3395c72983ab190d15de2bb82db05a22fa22bbcc0f059a2fda12fc0cd013e097c2bb4859801e0dea426d0ab045914b697a852c9087048c16343c98c760f2241fc52511b120f631782fc8a5b47d41ba91730a5a0bf241cc3b11a8920be01a803f17a9145e73a8d8905be0b5468a8dcf1c39109628b84248b8f00042c085c68d5b169c356482d82460b22415c41d2675206e20d84b28f731ee46c940ab815600aa3dcce8d05aa389a0e3c1d3038e080a3c6c56922b518260e781c30405099e364826688bb136c7c840cf819a0ca406744038c7616720a4c78d02910fd622e83f508061822322cecf0c8a1ee41cc8c8a903322a445583a30752346a403d0db2269201600089d2872f461427684be82c3058480c8203033212ba091c123072d18de40286368d5315b41ca44eb8d5231e42758dfe8d531aa41d283a719011aa670983a918f9036e35480da8ecb15d418e90d68adb15b444e468f84de1a3a1dbc3b70ec911ce1ac91e5072a102c2394181830245bc3db4175825e05d2402c82f19820b6c67a426584ca319a391c6a10e450eb61d687228fff3c4c2cb47fd8dca18ac94947f98c5615923ecc3ab073e31ea3dccecf190d1a6e020869a8f4f125450d47a18772433c8c646a98d523fdc64047658eca1b32354c39b0d511dae3e986cc8d530e8c63c42cba1ea0b2a34ec18d1ec635e2140c03b05011a6e01c803d187d1a3e2ba8c668ce73bbc2dc467185be3812337c4db2629078e27681e284a30614128466786fa21aa1c3c387105909e6000827883630a140d8448b860a222a242c5670909009e013848a856b000415a42b380020aca2d9c5b30ce1198e36c8f7a8cbf0104839465780020d3a193c461082213741ca802109be0fba157c2af064d025611180948563000415843458bf60d12325c6d1243d18de6738d5f05be37da319cd611c060a0c63c4631800233046798283187118b66748d6105a6379a17bce051ac20b7c67441298bd604a2134c269044e0bda308c6e90ed20d4a304c3f70ed63a1a302c4532566446a2f3cf9d049917367298e5b06fe30522d8cc03094516661cd8e628b071b8c32b44a38946286229ec53d142911a6431846903fd029627480a48a9b18cc566453d959a273454b92a3155d11a623484ae8947283c50d8fa9141109b65698a1909922aca052c0a504d911767bb85b108ba0fd2178c5210d9902f62c786df0946035417840178aae267400b80bd0489005e4ce86df210a15348388667002d02f636f858f0b1220f405e4533821618220d4c1a90d9912c64d08a4b1466494c5234483892a1312094c5e9025111c606080c5005511669228a5488831b3418a87d68827118c25443c58f7e429a1d9c493135509c6362827086f3206c66f8f8086ab324c1d58e6e863311942544317885e277a162c1a308e10aa628986108547068c997429d8f7e1842140c03f186909f6316823684d718c4299426180921e9a098c13108a5013e000804e8297145c76e404f809e380a070c5230c6d032e6b48d6306fa3582027cdcb00030004137804f04c20a0406582410a1a09ac15140cb84c2013c000826f053a0004140826f01c20984027850d04fa090446f82a91e72052c0fa853d0196223a154c261000209bc1d9804e854b0834498429da2ae0eca13ec27d0fb10a06137800104c2013c1d9850d0486179c1e2427d86423f82135c04f000209bc130835484d318bc17d42618002175c0274105830a090a050c61d2251013e000804f0aaa1544050810501c200741378261189e193480b83cd0b761fc424188b284c3013c80b841283630c4416284ed22b1013e050810501c200040d8827d1f861b8410d8269189e0284121829d0002149c08280e104de4d7c1e685590a2209ac13088830282013a135c29d1ec609ac76880a510f909f6134810501c2385c0508eff23d509a6070826f04d20c7c068426984de48b4050810501c200049af888922b20a920d8c241207d028613780e1020a02840d88f3922ae1b948cc81f70296313c1e683190aea49f41e189eb0d9906c600080a104de0384082922d0362313c70b857504fa086c9af8269079a490c18b83c31bb24cfa13ec0e108b20c1446f41b181c2041422c826f00020284120804311d623b40d88fc30d7e3ee418088dc836309bc070814a814309bc07081050002))))) (q (q (q (ReplayFast.packedGroup 6 0x27e404a801700da27f204ac309124e27e4424884513f61b6c8f187af0f6a1eec3a385a10faa0d244f78eff13da237c2d390311ce601b404a434993f20c2449389f323c61ecc389815105fe18321a2c9ed11be3c1a184c16b247d05560a9903c81f3455c4c6409589f6083c25a833501b21f747a780f901f6014c28e8561005e024403a85470f8e1cdc3748095208605540f840a180da263401690911f8627ec370830913fd01b6036925313de3bfc8e683050142237c493927913fe07ce2498344814347343d987e524a627bc91686d9108e1b9c28b89ff0c362314366934b0c3a46f2036c06d13f618ec8489169124e2634929851703e607dc8e689ef13fe0d243da80a113da168423c848d08fa036407c830513e627dc1d3814d081637b2036c06d131a00b4184824713fd01b6929820f13de3bfc4f6806d0d5a249c2bf927913fd0286123898d0dc2494c18289ef23623bfc49389ed00da27ec0508df10d4a37d2036d1cd0f6a168410780d901f601b407c89ef0faa1ebc3c487470f661e8c36c90310b4e39cc1d183b5053214dc117823323ea1cec4fa877b257d02862bc86e1108e42444c683050c3648b421386cd0a6a028228bc493175242444c6450181b203ec03a89f08613124c36a892704223e843d887d10afe140418485fb13f914062bf849320f2249c10886e51e9a19649168fc30f6e26344f782ff09ea41e449344f582a216fc4f844f18db21b5453643c7881e426a176cf0108463d62140c69b05010a9e2c682a70051039e3148826814b41e401682410c760f1c811810705da4da49af80e7051a02943b288bb23fa038a073c63b01cd0bb631d935f1c2242b401682410102041c1e3902305da036c2758f1d0d1e01bc098888285db000431d935f1c221a04035927909e200b431d88e31f36220c28b857f05d913c6016824110e113be8f28e4680df1494037445d88ba4b7a244c039045901ee019807a87930f241e344598ca61792100cd79078607f40fb820126d6233a135c26b0b51110e6148367178d0f4e210814685f31b6417c437983aa0dca17cc6db14d10b0e4fc89a514ca4d1451a42bd8d6a46aa133d3611db908662b8846b1e6506ee016863b20b1062e5198a4b148e41bc4d0415b8b820aca07fc8f314461222064c439115903163178266811741e422a802d831600b448182bd1206062c0e180ff0316240c0ed81c3005a022c7ad80c90182031410c863b01da20747b684ef1bb2056c278822b09ea413484e8e11115a194c1fa813f0375022e045824c857b04e489e42ab91ee1162130c52906f507fe7488c3306fe3a820d8c5410c85062e0459157107e0404016821904c249820a0c6950d1207fa09fc2ab0a0104ee531854114c9034e44f8442805b022c016883f0182031409f923b09dd00b6045802c80ff3e047dc85ef06f100b6016815d0432240c3e08f8305f20af411d8242805b06c40c281b101a60c741618903050a43741958423083a112c145826f0432111c09d80ad005a05ac31d80ed049a48ec12185270ab20f4c06187eb0316014403f85b10a9901fe27c807f0f7215dc0a083a506fe36841668e32828313e44598ee905a235c203fcbeb00fe17341d288b281a706c40a089030432034a3dcc9010aee0dfc3dc41b1811606c2124c63b066d06c62258f710432111c481802d07e218ec07682490486093429383d30ab2437427c850f036206ea459d0d51165240e045883e913b22741d18e7e907f08640c4c63b222500b641f81890182031409f82191f3e138c01691548313086441f808b027e062420c9170907f022c481883f043206240ad81590186138c7cf4903907e08640c48fab0c763e7c26d8a7d23fa235241fc2191cce06262108188849320fc3f58248920338c46cf82d51d3d238631d88e0891312245734881840e220211bc237022123fe0ea929a8c4324ec4a586211226251c894894a8637308418d8c1c91fb0e941cd8d30844308846b084ff1c0123ee11a902291f300048d78a6887670ecc4d248f7a48a126453348f588c61fa2432c5130539215e4988493126d0e2639a83888f1f17642e8823d0f1d121e42b897f090e261242bc49308fa260211ec23d10c916362c6885691e7288c51248f18d3e0eb2415d077251605349b84633800218ca35dc0010d7516d686085b48d0b194c34245b7823220aa135c5b704d520de115883691df007431d890291a3007431d88d090f3007431d88788b4b1afc2d2485f844e217a138c6c904e1219611588648bcb143c2f2478b83e61e2a471c8e3135523b643e84c691d70ab4531488d911a325a471ca6d1476494c53348df800227b415689fa90fb083c43e48dd938e15d246dd12b1b9e05743fa48d9847a0bf246bcbc317820b7c5e541cb881e30020dfc1cb037e1e922b7c56f0785234e00991f0919338044e98d68918f18840a891f68b6b007488185b48b2b1a4c2ca48bb8a6610f422948b59c124b4460240e78a1a4d7c3ff4027a192063401392f509b6039a459cc2305aa301a455cd37073a3132454c8a91156260a458c9c721ad21be61180f31939133626684a30a9a21bc942826c915724d44c584c912d522a645488ab24a624ac9428962914f229c67848ab930a25747d489689153245c49189191f522492320c6d90c81229e5ef80f3188d0dce92f929b022e) (q (ReplayFast.packedGroup 6 0x15c67b28c4c886309042ed85d319ea175c6a490ad1a4a10c46968cd70a3e015c000854f0aa6334c68b834f07361cac69b87371e8a34a41738ce3001a17cc7b944318bae35249ae839b1a6d01ee66b857100f610c462683491a4a012c03e911d1a6e14766a491e5073e350a218ccd70ae201ec2188d4906de0ea4692436f80fa0e8c69b407b8a3a014c01982250e561cdc11987330df61bac0358d2d00f60e04952855506de3c6c388868c886300cc66b8571044a1cac39b80530a3a10c467a8d29050e338a218ccd70ae213fc1a48d2525ce004401982250e561cdc28e8053220e0a3c8248574869314740298033044a1cac39b82330e5a1bb439986fb09fe0e0c897807926b20d2436b84308afb0e941cc8d491a6e15de1dc90e48aeb338c6948cf48ae3000467a45238ad211848c286cb00420fbc3fb84df0d32176485745178b5e15f227bc4f7093e124c50a44f78f4e2b32135c26b035110ce28684330ab2148c4ec4065a52e430c02c805b03890186860806100ca0712277c4f708a512fe19680ba81c310fc443817f259e0382240c6530471060e7ca8183047d0f867458c2f06fe3a721eed2a715bd0cc635f86c50d9212020a2c41d02890bce000882918fa0a0c70942b38842402a133c18508a9095628692c904aa156203dcbe300f634b212ac6550c9a0cc2118c5690e15048e9aa86fe8157089c0918231015620b2118c22702460bcc412802a8307153c126417d805a060c0be886282cf1014408415b809643da011c4ad21fd00366f58d7f000208c47258505001a1cac32b81e11c563bac683400d804638f41598d7f0462392c282800d1b7e000439f87370f221fec71a807d21760ee47158dd5008215848c38255190a001c0058f41220e115c07e84d5085e0f7421a8e4280470acc01182311c9600346df800107c232141cd8e2b1f3a012c72484bf0e561cbc39f87370e961f243fd91672266056c6ea8e3500a2303c076809d2286099c4e18167011912fe1188e4b073638ac1cf8e471afe141400081e1217e341a1f0c2310746392a159c2311c96145c0068dbf0522375414782b31c7a0a142ba42b38462392c1cd8e2b00960e7c2774231801a090c1f08d7f001a36fc1598e2b0cae1cac39b873f0462000408380430cfe375414887fb0f9238d49ae8e3c87c3003412242b3a23a08c66bf82311c56142c32b88a505661cb407686ed07920f3c1dc85bd0bae38d49488e48846335fc6428039001a36fc00085151bfa432c76e8c0f1f62391c008805308160e8471e9371033622c41188dd48567321445283a71c8e35fc0068dbf0cae1cbc3a5872b0e6e15a435283e11baa0a443fd82b31c6a16f488c859687c33bcc054902313350d6e022818524e90c5e07683ce852b484c068416782ce402c1f08138801b0a54725835b181e01746bf8e1f001a32140839297027a0b64683429586b6303c02e82271bfa38ac14a8e47074e0e646428e3d008643942b482a3020e0ef44289296852b0d6c607805d052a321418b809b013221449ab431786b6303c0218832852b35fc6f58001052a39241ad8c0f1bfa38ac1a7872d0dda1cac37580ad114a1f143c683c91c6a0ec41de851b0b720df4428831706d10d6e035824d052b35fc14a8e2b0a220d6c68382d91c3d12b6397874b05690a566f58295190a090460780f31afe00041a787330df6229424d8e3500d201ba24dc05506fe4bfa14ac5771bd600046bf8571095a38d402a82951c96447414584031c56391c4e984010936341c0ea806c852b35fc00085050fda03b47ce8e2b13a60e6c1d283f11c7a391c0ed8295220633fc25f84ed216d15c62b88e35095b01a4293837b25ea35fc70f864f2192009c075809d050a0b646839145043a12b22b8c37f0ae115de1208c0e8ae33e74715455589fe46241c0876280f713fc1c0805500f514de7c289128a531fac327802688074ba435284028a2f003464245018e320164007878b03921e92053c0a710750dde0e783770c1113ee0d4826089eb064474044818d9a0aec8038480893b108c8c0447d8bd6236c98744279efa473209cc13922c50ed61b8805500ae2fe21a4c05300f50d16282884c86270d5c1ac84db10b10c2697788fd1a3e0e7c68d40c98192080a08bc11711950826296911a82df082405b816e853b141c19741558a1e1b34290829c81f30d043b040b5805a0f3a050c5d71c2101b64fc806d014227f2036c0f900da27c204ac62b1eb901b605a89f9012a27fc36a806d13f6472c3d987e520f227f42a08305253102d64fc820f124e01b404a89ff0daa472c3da85a100ea0d241a2406d80da27f4184815513ea18ec493809513fe27e491680b509ea27ba05acff10c521b8c8fa87f910be02d20aac9f9012a27fc36a820f09961ecc389863b124e0c240aa89f0861301b44fe85570dc648b417f89ef0c5620043fe8ff10aca217a04ac09500da27f204ac309012a27e483c860b002e249c40089fb13de1b6c80789f080db01b44fc43098dc227e4107853506120c4c4fe86d9239a1ecc3da87e50b42480c4f791b11dfe249c28089ec862748b442385550aa20c4a184c9f9061227f483c8017124e27ec46f89f10db60d2677f900f13dd0c2629a86e113f2083c916884724a60c148d889ef224e249c77f89f511be193c8fa86350a42154c2f9849c812b) (ReplayFast.packedGroup 6 0xb646818cf906fa33ea2e6c2db004516fe0008a29127e0ab45244543841a3f7a058c0b10a850af68a98541057914e610985388b7301d419944278a82109a178c5930dbe0bc42ee45b18656034207ec3b901f915be86b856e8b4b07f41de889089cf0ffc011443d8e9a0ad21dfce3b073e0eac65641b388360f241df81b3089a113c3f586530ca202d412190b309ce442c2ee41b387920f041df8063083610d421e843b0282071c0d94141828233aa22fc6c907920efc95e40df814a037c4ce845e8afb34ac0d78ca08aeb06bc617449ba276126a2b8c5db0ba608e2280c33b00aa0dfc30844ef80aa147c69444bd881201420dac037006200fc5e24199833211b40da8ecc875f225c1f08c1f07522f1a18ac3150f6d0e5e1c183ae86bb3ccc805840b020e4c948bb92c5079d0c9e0ed852683af0d7426d90b4823304641d581d7064e01f474d80131d2d0c9e1d581d70e0201f48fc411982323182009c32708223b840088013072d04662b883470231075e25e839b0746045c64c850109de075c2b8ceeb1891075e212811985be32ea08bc4ef097a0e6c2b881170092075a08bc4bd073615c428084ef02323a3c08b81d79a420b6472a411783ae045c4044119897a0e6c2b884ef02320b7c6904119823214022b8d1c50a0313bc25e83a307360e7c7448cb31fb23bac20f8d3f05be3af209ec107027a1402277c4bd073e36c425e839b1b2a12f41d1839b238a3b7c86544bd89de32a41d58ea90af2227485f84ef19520eac7548579113a34cc6d48419216212f2277c4ef1cfe0e9475481db09de39fc1d28ea9028a34cc6d484bd0a4f1a8c40d451d89661ef4348417d8836206c34a86890f7a1b320a2c0490233075c0be8145022f046408b910282fb075c024817c8a03140481544ef89de3bac69944ef9b52422c25ec2df1d6112160dd802d0c76416a239c4fd252101fe10d807e82b3011c7f5413982b204e21c6c10711250a061a5828081cb03941c6444b84162202201c28b08050a9e31d82a68863072440543ef889616920b0c01302c1097e12f80d084eb085413a41f18f5e1d1c3dd833503e20a640a78ffc871f13848cb436f83d23a0218bc49705cf40d478885f50f6215e412786651f5a0a32165c4130d990a9e93c90408243215482040d5a596093203dc89f09dd014685b846109da12f41f791790241008e0308d2500a23524281802307520e6c1d28c4d1a6e350c8c7809f1eca1f4c5f180631a5a015403d837f1a8e1fc41e780ed005a302437c407b80a235240308d25004633d401a85c121fa20e42ba405180c234940288d4701aa0df46968023070601ec5f140d580a2351c0308d2519a601042858cf5000208b439686ed0e661dbc39586eb0cbe0354696851b054e10bc1b483b107910a9e2dc863907e2113206ac051049a01846928051004601ee12287c51a6e0e742b8405185962f8c286802300c201ec692923b00a20dfc6968525048615648e182a680a3008c18b8cf5000201846928cd305962f8c28680410a1608b439986fb004644dc03c8cd700a2015429384851a5a3e5c3ce407b80f60b2c286922d004648ec12a92d301aa1e7203dc023049a167405e807b189902f6083829480f7018469283a70d4a350a030c06105963e7401188e1079d0186011806117c615c40308be31bfa352403d83ab1a8501ee03092c117c5018667a8061189a01ac2f340619a8e01846a4851500f610c469b407b9a8e03cc000807d1a5a3c6c66940618fde0dbc6964023871e2f8c67a8061189a03cc05e8d490b7a008c669406180c2334a031c3b9079101860308d2500f634dc7ce8cf500020e3c5f185bd00c501ee0308d25009602f428e40639a8e155403e8d2c80c30e3c5f180bd1a9218ec1cd8d3700c20e0c1bf8d471a5a14940378a7d00c61824860406199ea02f46a4838f17c600044108033045a0e6c69b918f013e1cac39b86eb0c760e946a187d300f6351c2ed86cd00c2335c02982e71a5a01bc804806306db071486042e78a3e0db469482e680c333d400080bd104235241c78be3006608b41cd8d37013e0e946a187d3231e274c03d8d470bb61b341f887330df618ec030806f1a5a43840b587bc80f733d4000838f17c616f42aa807b0f8a34b205ec5d719a60e3c05e8be2871f11cc1c78d2488e737f40238d4908e631341d591e51a8511ce84b84dd1bfa352402382cb0c7615f400c805900b643040e28d43073e34dc76692c508e515f684b84dd1bfa3524023863b26ae15f48e28d428afb00741cf8d37013e4c9479d83bd08f618221c7c63b069616c4696805f13ba0e3c6268043252e15f46a183c9030e05fc1e081c510c50e3e31d801d075235242ec838e8b63334c69282cb1a8e16f467a858d808213fc00082251fda4a422bac4fd22463bbc94844fb813e007402185b500ca11ec0e2438f874e0e746a18d37223215a41dc838f09f502f667a8d47000216f42aa918900f634b4399876f017a145403e911d1a6e3134218c3a12196350a05ec5310ba2351c31d801d1a4a1f7c1f887c50fd634dc05e839d073231349958d4285cf0ec47798ce285970b2c8568d24859702941208cd319ea335c68b86570e561cdc21888d3233215d469680570a3e1fec7a28d29051e0b941738ce3001a0c4416545758862029402f935d252e22aa218c4310169))) (q (q (ReplayFast.packedGroup 6 0x6a452d40e5896e12d452f409380ae09ac28a909701264b9c7d8801126e2106420580e50c76465c0a690ae81cb00bc02b80e504d6024c14a8515212e15a403e92e71f62102c19280f300224dc420c819b002a065425c84b5079e164c4be8445088e034c88d917111510c961b38afa852b0654990409384d600bc02b8195264209ac0178195012609de59882df168d024e135802f074214540ca8fb107e2024c20590cb1755024e049826f097612dc986879b0f2a1cd43c18097067e133c13b8489164909de16f8287167909ae1488325052a09dc072839d04d62d045c08b85100a0df40318b7e84d70a4414a839d074e0c9413b826f005e09ac5d98ba3169a0a2c3958791261a0cf45d6426b85220a541ce802f0c7a09ac16d8b4700c62d12148c291005d0c9614a8277005e175c1ae850d04de0d245a18b8d05160e843958b890f2242bc986832517160b540938b7686bb175c14a802f074e0d245c182db16950d2628686a50866165c32686550ac90cde28685d70ffd0a56017805716260b6c584426b86fa19cc85c40a786fa0e0c5cc80a715f908060d4826b08ca16a42318531040109de02b802f01ca09dc148cb7d05b62d0a145c509091109de1ff8277163a0ffc1fc8bab01ce0fc41ce8ba105122e6408e828b23022bf2145c0f309360d8a144c43501f909de1fc83f104de09dc58d852316320d341448b0d012e1e143c087450eea1f241488b0b060e2c5c85c8363163e09045764289896e12e425a8229054e15ac1e791ff158e2b142c885d908c606a213bc3f9080a0fc4352839d033a148c09e8b34833b1a94598813d83b212ca090c37d004a03ae78690b881cb00bc59f82db16c9015e14580e500ae0cda073c3ff080a2cda072c057052902ce1be90b8815f2ca416f8b3e80af175c31d828b0c4e424494b824c80a70a246ef904b0b0a0a2415380d10bb206749168001097612dc25c84b5149e296c52f80eb10ba19d4793917b0f7900be25a835d177a015c581802f164644745c98b75000202bc2eb8bbb0706014c1448a46815f0d745de802f16460484029cb6316a20d745de802f16462dd4000911d1726015c581850b0b8e0d3c5ce872b0aee1dcc04b8ba6805f2d441ae8bbd01ca2e9c02b8b03043e00bc5b190bb173a014c5c9813d015e02cc78d8bbb0bae0a1c798405381ca2e9c0178b6321762e7402b8b030a16186a017c09104ee087c0728ba700ae2c0c09e8b93074e142c5db8389176200bc317805716060d745de87c5181a0ee45ae80191ece0d245dd402f867603945d38057160600bc1fd811301ce1404029860b17390e261ae8bbd067b1024291413d81ca2e9c02b8b03005e0d745de81951f6201f401183f1173a0cf402a860901cf4c0c08986ee81cb0d745de839d1726065428a8fb100460fc41d08bb725ca2ec498187950f061804308405781ce0d745de80e51776015c5d38dfd17262d44020838d16c6025c5ba83890f09039e591835d177a015c5d38dfd073a2e4a072c0a50bae0f3a02bc06316a22e741ae8bbd1bfa2e4c25d84b901ca2eec1208b5d00ae147c1b8877d0e6a195c5ba40e5973a0d745de8dfd17260df485c87770dd61e0c3b4865f01ca2e9c1ce809716460e345b140e586ba2ef46fe8b9301ca2edc1d384e7027a2c8a072c35d177a37f45c983f1096e12e425a878d0792148c1dd83bd158a2b1c4668bb110a203941fd845500460114073462f973a186e2e38b748c23025c5b1460b8f8a2d721aecb5106ba2dd21b1c4bb097201541bf836a86bb0d8c5c9839b174e0d7428285c700c62e722e5c00104590d8e1ae80330a0a0d8c591860b0e56172c116460b9f3a2eec25d84b709721bac3b9879122462e7403e8ba71fb2157c19f83f1073e002c5db83d708222ec21b1c36317763d6c77183f1004643fc3958791260618262058bb086c70a0c1ae84bb23121cac375912307462e7403e8ba686bb2c0c1ae8b2306c60ea45c940a78f42028e05180a686c70d7459183ab25822eda1aec36317260d745d38609073e2eda304c363238a2e4a1aec107008647841ae85b486c70e6c5d3809f074a0d8c5db45cb80022dd22e3c001008212ec25c805506fe08b48a4836a8aab12ec25c860286bb3e745dd807d173a09bc2bc81db16a22dd42e0855516063e7c26e835c8403446c100456fa3823662272cf3309ca3ccc44c88848a7335e42b74089805a007404480830a710af6016801d0782017c29c414982920004515808b12a6171c4d9832914060cac54192211511052615e81490b8e26cc15e832d140604bc0458953064229dc0c8816f00ea29e215ec2bd0dca2a242e5880314062a245428a830b8e26cc04589531f8e125c81a8a2b0f62199418e903314ed172e2838a0314f22a0c2e389b3011616e44a9417780ea08343d987b50e2616840bb81eb0a85171e8ab82bd88aa42445428a8714f22a0c15e8a2b06560c741948a8914ee132450142bd8a82022c4a986d905de1ed43ea87af0eba084400085c71faa172c15e8a890d660c841968a7714060b44186427584ea462a0a4c32b145504360168149008a012408645f5a2722b822e4c2a721b915f600085810b910f1636f83c4864715f474e42d3917e0c8c01182d300190c8e16a83228aeb2f842ba8bc8861b064418645ef92da291405b8a1289cf100427345dd859a) (ReplayFast.packedGroup 6 0x2d1c13d807d168900e607380251fb2102c8e280931f3a00e401784b709722cec59c8b35166e17841cf827b166201f459740e7804a3f6420591c5012600e401784b7096a039c5778b3b166a2cdc083930d0cf20e7c3ca810d1661039e0738107024200947ec840b238a00e401784b7096a2d245a78b4b261a19e41cf8795168e04363d5932503561282073c255005d024e775802480cb12ec25c835e804b009403280390522076404980e7074a04340ea40e780ca0a440ec8025012600e40ca8bb481270194148809301cd07561cc8ba481270194148802f05be00e40498b4a81cf00e402dc0e7166d016602d8059086106561cd8ba1021b075412940e7874a2cea049c3a5169d0096032819504ee00b4032803b0072009458a8b91171a2cb40248093021a039c5c5410d805e19e425b84b5261a1e543d584a103560dca073c02d078d024e0328277004a00ec58a8b2d020204241f8810c804b00b401d802f012600941ff83f901ce2c745d58049078d009601a802f07360e945d0806317320dfc1b18f0d0049024e01c8b3b007200ec5908b73000200bc5da83ff00920404084806b005a12dc25c8093175e49d420781bd202a032452983e514a1024e01780351ea20dfc0494277805e0b7413b806516fa00bc187809307360e945d080631731024e01c8bb517360e64049430f86fe0d8c786816684ef01940cac039032a076408381d283b300ec01c8b21074a2c720e9cafd074a2c020cac03b162a041c57c412185be00ba032c06502420514596930b005d019609081450242065403281d300c60764577837f165d076601781d906fe095616f8af083b3018c01782df1689074e01781d3073609da0e9c0391676061e01c9317005d01960838f6500ca061c8b44195807200bc25c84b5032a041c032819d158a111c55f8405061d065601c802f097212d40ec8f5103a609540318ac5032a10d41cd8bae83a700bc0ec8f51067a074c25e8b3483a710140b381d3064a1da219ec02f03b23d4401c830f080a059c994876908120c96375836315f50c3e59d839b1661095601c802f165e2e5c5cd840503a60e6c5ca41d9806a00fc577419d820e13ec1de83c8824300ec072cb09007600bc16d8b1281430fc47ec4057809610441ac403b80760ea40508291033a00ec017812103b2015c1d58b3680af00bc0ce829101420f4407282df00ad076620b804c82430f4423c90bf0026015c16f8b3081430a440ce803b005e02841d58ba1217e09da050c291033a028401d802f00fa076409083ab0832108498e412189723d6c8058701175a048457d41d98ef21bc498683ab00ae2eac16f90bf1669074e25b84b508c2102456e419d874600ea050c3f1005e00ec050819d079209540e98b8b07fa2cb401d83c9023a0ef41dd81c110d2076428e41d3823a11841de84ab03a60c3a145c00116cd09561d4803a839b12ec25c91fa833b0284072803b07522e3208ec3a307522e22050c0e5005e00ec775811d263a0f447758013033a0b7c050419d8746015a08ec02f07e23bac08e83fd265904868508b96823b1c0459a40e5875600ea050c3a3166100ee01c803b172200bc7759318807700e401d8b9b073a024e0318ba4807700bc01c803b175e0fe4986879b0e6a2dcc000828b169d00ee01c80a1177200ec1bf8b01014a00bc1d38bb50812024c2028b3b030a0d6c87580450b6e07343d24093896e12d41ce8add08c22e9201dc039007600bc1ce8f51174a2ebc04980af874e2ed2049c4b7096a024a050c03b005e00e425b84b506fa04841ce8f5107fe2e945d78bb5012711845634057968e2d2c0098b488073024c02b80af014200e408e8b15165a09540ce83250ba2039420e85ed07da23d420a4325815e0474049803900ae2c54785825481cb024c057811d005e00e402b8b1501422cb412a841d096a18ec5b3800101ca1f5c52a8ed90bfe299a12ac3a11719071e5c7838115f1047601c839d007202840498057005e2c1419283ff163a095402b802f012600e40508b05064a0ffc58e83f91636047425a8b1f0e2a2bb41c181c7148d0c9625a8399163a107452a81c780022c3a0cec5d90d3216720cac4b9096a3d449898ac4807300e402b8b19015e2e240508b31074e2e8420e819c814302bc01c809300ae00bc050931f006e06545c4840502422e540e38295874e2e820e3c3c9078212d478586a50c7643c45b58a7d0002071c3eb4195805e015c0498039015e028498f839d032a09ae3988f6e832b4c7c050839d025612dc3789351171606543c2809716be204c97941958e6a0e747b740a1832a028458f4195832a2e8c050c5d70a1a028433792551095095628685d708660954326925510e906561ce930a815f145401c8057032a02bc5988b050742432c59b40af805e015c01c910d263e0b7c5a383a1169500e62b4809300ae00bc050826b015e145488c8b0f16e22cfc5b38b6900720df40908f5107e20ffc5b6852316dd02be2b480a10b36167c5878b71052a2bcc1928b67032a02ba192c63b0ad202845b88383097d0a5631d801d0bb217442b484b9096a37f40518b6726e21e843348b6903520df4562426b812609ac2ce9279079d09ae0498569029a000401784b9096a163c52d8a670bfe295422285fb14c905369168001097212d42cd859f0b7a176443c80e50cd2)) (q (ReplayFast.packedGroup 6 0x41c46980b8801300a4577814515f9000e00187690dd61e4498180a68007009425d84b70972028498183d707aa002c0018009021e135c26884d50bbe0d4c1b8837d06fe1ddc3c1833f00b62bbc3428afe80b700a405c8b39166201dc0ce805a8173127401240a18f261dd405080a78166073401280a7015e194c1208b270846099a057c02916722d6408390f8814f0d8c57780a715fe0df401c40a7804a108c2878653208e2bc457b82cd15e902863c9877506c6028457b82d915e1028605087930eea029c5a682d91709029e0e68029048201dc5ad839b074a2d540ce80a680ef01dc01240a786c6073457e824116ad01de32985d70d421172014c077096e12d40538ac7069a12dc25a80a715ba01dc01483a7015e12dc25a84bb014e2b641dc8025083612dc25a84b915ca00948338aa1088a111c57489db06062e0a057c0a7027a0532053c0af014e01dc0148025096a02e4072863b12de0d3420d897481cb0f3c1e4802d014e0394012810d077605f2086c02900ee0ea41ce80e5004a2e9434f881a815f01dc07284b5014e009450a834d08362872053c0e500ee00a425a810d0c7602bc08a80a7142902be014863b00ee12d44b780a7874e053405780a70bae2eca08ac0b9005104361e48025029a02bc1c5872281cb039405780e5004a144c35083290b3e15a40a640e5804a045434f871d004a045428983c900ee12d4252812111e216f42ec824b0b5e0394477810d040104561e4813d094a129c08a414186fa2ee208ac11500ee0d2c0148025096a0e741d48ba516760ee42308b9b211a2afc1be8459177104f603b8025096e12d4563834d2681045608a8141029a00940148077073a0ea45d2869f0279053603b8029073a0a520a0c141015e0094211814c832b12dc25c84b515c9061e28986930bb2165a0a6c0250d420532090c4b9096a0484562414d804a15a428988e90b2d050601283c9077a10a40e088691345048625c84b5069a2b6a08ec56d072502be03b8029075202ba08ac4230049039e23e914681cb1a7c20d85d50b9e194c4324077804a0d1c01280e7171e143c03b8b8d005204541d58b910bae039208ac02900ee04545c640e780ee00a4073826b171a1bc40128423081a2cb408e8b8a81cf00a403b8b8d01ce009409086a1075904865b380250a2601dc5c6802907422e242b4814d0b2623a208ec3f7260501de01280771722144c34f811d03c61ce4950810d8ace043208ec07717220094125869f0a261c82086c69f08360aec154407780522d0c1418077021a047431d8579004a12d487f872b0dd6050457c8121171e143c2a785d30bb62d9c3df80f31ee60a344a34141804a018c5c381cd16a609049628b8f0282106c28b83c8828318ec012853508360f248ff83bd210a050442841218702018c5c3410d879200a41e7811d005a00941dd841b23460aec344831880ef12e425a8ac500ee024c5968029096a04340908b8d035e2852090c10d004a106c99e8024821b01dc0498b2d004a12dc25a810d158e129c2528abf0c2a12d42248133139904561d08b88821b01dc25b84b5158e067c10b81dc80ef00a4086803b00ed043601480250856043401480e717190436012842b168604340128513085604542de85d70496162c4688b8f08b62d9c27f851921a644d208ac10d004a144c03b842b171a0e845c483b9181a42bc433886d079600442ca832d005a20aa086c025085612d41458a4681cf0eac5c84077804a01dc2158b8680ef009403b80e70a1e04843be8735022a2e4408685d701ca2e22090c1cd00ca2d4c1208af8822b01dc5a1850516ce000424440e780ee2e3c85c877d0e6a039a086c0250a261ddc3c1809707422d7c3008b8c81cf3dbc5c740e58d4242ba03bc42b004900e685c806515fd00a60128029160a00e42158b148073009403b8b21074a2c740d98b1701ca2bb401a836306fe1df437e8f1500ee2c841d28b1d00522c140128039163e194c9554039804a01dc59083a5163a06cc58b80e515da0d8c3bc86f10a0600a4582842300722c6c073845122361cf458880eb8bc6045486f40e7897218e438240e5804a01dc59083a5163a00a45828185134501de0128029160a108c03b88e9075901de3508024805300a41f8802500ee1bc4981840d163501de3988b09161e01dc58a850b0002078203bc029083e0092014c02500522c7403b8b1f08b21a8459083a501c901de0148b1d00ee2c5c0498b1508020282049c347004901de0148b1d004a01dc1fb840116362c542f484351e6a052a03bc09315da00a458e802500ee03961a38b1480ef0e0c03b409380522c74012909f162a1004012909f162a12ec25a839916320ee456a407789762aec1cc83b9163100a60128029084a2c52014c02907f62c6c01cc0250bd200bc590839b163201dc23083e9004212a421b86950d5100be2f4869f075a438c20985d1057500a6012802f162a00e4576803b162e024c590869f00522c7c050c37d014100a628985d7254200a2050c0eb229d024e1cd8b19004a12dc25a83c915ba0ef4233846510a2468c1dd82ba8053175c2f280290ace192201cc039162e00ee0d98024807300bc58a84b506fe2afa017c425004b00ec0728025014200947ce802f238a3f6420580e700724cb40178187263600bc2f08025096e12e416f839f169a) (ReplayFast.packedGroup 6 0xc2e240a1800641ea04dc0032129026600180f0812f1a5c4504093848a43e41264089830a093203cc21303ba45c40fe80891ee101de289870c80cf244c10781510606019c3d98077129a0cb4036812f02e61c3c3aa832123a6482a03bd03500da0c7c7d4893c80cf1b64107833880cb251c01689a4807716a453e81c5095d00a62e985db0af20024014806500ce37fc000855f1b261f9c01d85bd068a19dc2cc823905b63a32033c39f005101962888f9f1dc60d1c1cf83a300a7311c62f82df196d00a62bc80090a4a174c2ed80290fce14447718347212e3b9c7ad86dd1d86003c1f8909d085e014c00080651b4e0eac62d40658c76007423785790d4e1414116872b0f22019403384870cf20efa033cead1d46433469840658c76007423785790d4e16f41a2855b08b617cc0328ead05aa38e2032c48707560efc16f8c4280a733b470782df1ac900a60048f9d1b1e00a42bc80091f3a37ec000852514fa18ec2de803b068a014c3cb405b8a1e214a029d2ed03860dda01dc033007a0c6c8808308805300247ce8e7d0cee19e42b88e82804b28ec5268a67129a29b44d584f11e0900262ed806f077200640d3843b0239000e012802900a6143c00185250012056c329855921e600ec31d85db0ba62e445c6801d0f7e116c1cf8b890ada016621d80fc8013000c01d80530006009428785250ca6156431d801d0bae00a402c85db0ba61efc22d800908de16a40379177001e097a004c0530006009428785250ca615642eb85d30bb618ec00e8029096e12d40ca843b02aa111c0048ac713b625fc03a81d28007000c014802500b60c9c5cc405b8006014c03b8b9b00523e741d28b8680a7014c035824c80b3009420684350899014e001802900a62bdc0178b7e80a7014c5788029004a0b641668aef1d8a2bd2029c00300520094029805b165e108c876818500b2228a02dc00300a60b645a24053805200be083800b8072041c00e8009008611ec95482bd0791002602f9296800f006400e8fbd00ce006c02481bd0392065a001c025000e000c206802f00ee00241bf805303a600a40128043020e00e404c80cc8013002c0498b89005e01dc0048b9080a700941938028805f001c049802900f2016c032838d005e2d9c5af855500a62d4a017c02500061034003805b00ca00bc005837d17460e645d940658126019202dc00b0126016c0048b8880b700a4003800b06fa045a005c003000e002c02d807980f20df41bf8afe80f3024c0e3405b804a1034887400b80520094001840d000e024c08385b50132002c02d806582822e4202dc029004a103408385b50332463c862856921ca11ac0c383bd0d9a21443de400b8052027c8c88093097612e40058b6700a62d4c301828516bd014e014810721f2016c596400b80520094001840d020e16d404c8385000e0df41d280788007001c049800300522e2c1be837f175a2bec03b8baf07362e7c0ce83a51755001e04980030052001c5c58b6d00162e7c1cd8baf00a601dc5b08bad012e3bb4059400b8052001c0018b4901262e2c5b6850b0b8e2bec012819d17560e948848bae801300a4012839f0015001e049800700122be4032877d0dee1ddc3c1809b17221bac3e38025081a17a425c84b516ce41945c7850f08b202845c4839f012e2e345af83c90d121a541148ac509861fa2050c029043200942068093000e002457c80650eee1e0c014918f0dd61f1c3be86f701362e445b39065171e17a415d90a68137024c01285e900522d9c0298b5f09de025c5a98b89044e43142b4932308d6061c2954009800e024c00480290086041c01c80cd003a009420684b7097212d455f8acd158a0f24563849908720f9c5c680e9038900260148043020e00e44274007804a103401480090086041c01c9191019a09bc0038099865a116201cc099013620ea003c0a100122d34012840d097612dc25c834f13a61cac3758773039a0dac1b480af000e134c200833f00f100260508009004a10342f480290c2e194c5c2803915fe1df401a86fd21c243640b58b390092426a050c009004a10342f484fd0a3602cc37587c70c2e18e42a34079805201e45d14009804a103400480250a1e144c0148bb9022e0e9403cc05117650026012851309ba10342f4802901661bac3b48079169e197c0508ba5013e3ccc79d800908da0ef420080c9167604240e48fbc814300a40128399064e2ed203cc02500520e6c1d28009064e2e82004c0b30dd61f1c3b4877d0dfa146c012851309ba103401486b703ca07b4357918f00a23ccc79d8b4b08d611b41de80410cbe0aec00481d3225e46e4870400990a21152001c0290006012c0a580248007000c03c8009165901e6001805b96fa0b645a1400b864e2e32004c00307a20d84014814500122df41668b428013009425b84b9096a2ddc39e912d2236066c572400380060fcc1fd83f107a2002407587930eea029a004c3610d7207940f786af001200d41bf836300aa1df437586fd0e6a1f1c005805b164a462423982af00f1016e0148025097612dc25c8049028a2dec115873d023644b4073911b033603a456b400b8052002c0a2802517662dec28787168017009425b84b516722cac59b84590a1e194c11583c90d121a5422f8121158e16cc0d44009801200a4012800b064e2cda005c1850052)))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc1a983c901220ee416f88b481230b7c70c839b1c1d00fe1a782df04de46b41c340318166106c20e8031198235b416e8d5e8063174c2ed85d7005202cc20d813f083a0fc402185530aae153c072806307920ec4018803f19922f3402a8035021d00fe2a785d70aae154c02180290166176c2e980e500620f241d88063083604fc20483f1007e04540488d9d17e20154087c37f06a61da43b886eb0dfa0dac08d90e081230004048810e822b00fc2b78bf71b460d4c3b886fd21b2362a048c03f0792018c09f863b003a16f43ca86f10f321f3c3b683530ade03c42f083a9012231648d6828503b6027c0c68d5521821f4c2b086cd0b0e19dc25780c51082090a048c33b0c7600742de837f1786027c8d6828503b61f4c5f3818d21821b3411185610e4a161c28f867717ca12bc06288408063018c000841b027e102420e83f10c762fb46638d911b323634018811300aa045462b80f30122045c3cd409198ae17841a08d97269e0f6422b80bf051a354c49f880d0ac202441b287da822f16f421e4115883a331c2048d9117da018c6c6841b1b320f241de809f0fa61b3408a845302d604a49a8879b022e076c881412988ae139416b80af1ae1045e01886fd21c2101c2f980af058d045604f87d30d9a36341d8842f102e226c21f8d53031a071430190c11082352a072c0010ba6176c2eb80290166106c09f8409083a0fc402185530aae153c31d801d0b7a32ac0728cc71b2236646cb8d8f0bc2044c2af8115085e0f643ca87cf0b0e19dc8d6828503b609c423441158792114c086881d078503962eb80291956174c2ed80b3083604fc204841d07e2010c2a985570a9e04541cd8bef1b4a36b4665811701c9043608683c8822f00c41e4863b003a10bc37a86f10eda0d4c1bf8d9b235a0f0401dc43b0d9a0bc401d41158792175c0148cab0ba6176c059841b027e10741f880430a9e18ec6dd8cd1007e0454378876d06a603c453e83c1038a440c860909d0876110423a41158bae02cc20e8cd1081236bc20d8dbb0aae043e37a842f01c9043653e83c106da4272064cbd705be308a059c3c90166155c22685530a9e18ec00e85af0bb6043436681a9087603242d991208167154c2a7863b003a16a429084a880c3318c62582df197900a677180430aa6175c2a7863b003a3b9c7ce86dd106a0d1c761888f0052045c08a810f02420444059863b0242044403083a10756048e6d582df1a6904861468c67129a124c4a34061868201841c38113035e0eac1d08eb300fa3a8402a81111bc6024409141118c76007405f85a90221043e2eb80431dc63b9c7ce86dd068e00a408b81150ba6176c76185530a9e043c0908cbc824f311462e82df196104862eb8f9d0aa6153c2de810f00c20e1c6418c650a0a047e25681e0821f043c5fe8c34821f0b7c318810e822f235c1b383ab1855045601485d30bb63e7477180431d860d1c2a985d70a9e04540308631022e33040798c34822f043c07983ab19e5043e31d801d0b7a312c33c834505aa156c0878c3a822b00a42eb8347106a3e7408a8117023e32f416c8354823f03cc1d58e18822f0a846b6411585be2ff407983ab1ad500a636e8835068e3b9c0148f9d0086110c7718117022900a6771834b0aae175c0148db31d7e047616f8d40822f38ec45382df022d046e0b591e8822f317c0798d66822b3e742eb883505e618ec00e8347111e1b742ab85352122114c88d863b12c21884194831d11510446243917710ae125424f898481b706fc0a14043a122155c22981110482155c8fa804301b6220a088c2412122155c2eb8111051a114c31d91990ba6176c2a9854f0792408c13e89e70d9a10ec1e181f722d1044684883290c76430a021c5db008609042ab922d0c76424428388d308a647d412881a105a5043e2f9845a821b113421b85ed0a960b2a084c2d90b99036e85682410bae09bc000810918ce237406d410984de18ec13140f19b42365c1bf8bf481a7174c21180b98aae02e2066d0910c7603348e4855708aa033477185570bae10742758861083a1f9c00087c50396220a066cee30aae154c12085d70a9e4aac22a8453081e0332024c049047605a432787c1106d033631d801d0dce141c8b4831d03ea07dc9ad8719019a0a3414f81110c9e08fc12d816d01a5033631d87072022193c0c1409d813a4512064c3c90b6612aa021c0c9081a18ec329850f019a00e49548043003a073c0e1832d0f4a452c94b813900550336064841b019a42642eb80eb851a03a62eb854f0a1e1f9c91685db0f7e3dca066c653048203348fa80e5a122114a066c50f0ca618ec06484230bae03942a7841b0482426400e80cd01ce183c303854b0b560fbc8cc88831dfa0c8413240e78ca615c2072c01d008600e48e3871b0ece1e941969297005605fc0948612819b175c064841b21322182064c4590192153c31d801d0ca6143c36f854b02aa17a44ee92bc819318ec00e850f066102e61e28614815f0bd412140979a3e348c1d58c3e8043025c2f58cdf0042232c08f91b680430d1c35186a10fce0c8404b802d017217ac66f86a30456049c16489e500420e4405783b90c09025e06480b9012e47d43fe8452812f02e417a91ff012d032634b8fc281730c8485440b387420eac75240af8d2e1a2c3db84f30301000e00181f0814f) (ReplayFast.packedGroup 6 0x1aa2003c029006a00c42eb8007000213aa003c007004a001c01a8019001200c401480430aae175c2a7863b003a03a43f3922d0bb60a3402d856d00b215c41f882810c760cb4036803b064615d41bf89d30176318a01dc3a5075200fc62f40358076001a012d22d0171006606980078062175c31d80070002006417982791ace38548088e0a8033153c2eb85530086001c00c85db0ba60094000826f0c6e18ec8e4402580020e1c16f82d50c6200946f482830d8d009631d801d10b602bc11b4019800e00042eb80410011001e00480310052175c0038019004a0e948d080631b4100961b085570bae010c0148009000e0064916813f0062154c2a7863b003a0e941d391a11b762fd40788c6307fe176c01a802506a600cc01e4041874a35aa00cc0090052010c003803117e600d42ab922d0bae36cc6da85530a9e18ec00e80191b3e0dfc1d491a118be176c0128ccd0066059c01ec45b0ee215b437e8f15116d006601480070062175c03191a0800f424400c80310052155c003842d08a9001e004803d000e274c1d2839b0062010c2a985570a9e18ec00e85db0ba617b422d8453086a10dc2b6804e807b155c1f884550012155c02180290062175c0038019069a0fd41f883a5069e0e6c39986fb008218ec00e888f02d62b046188ead21c20a2474f4019800e00241d280310012001c00c83a9004a32da00cc0310012001c1cd85d70c76007444785570752006496b89d28033010c01480310012175c00c80250079013e612837f1d2500f664f837f075d006601885530a9e009465385db0031001e2eb8029001200c402185530aae153c01e80071a823afc0668105011e3ad41fc89d307c2176c01287e7003301bc07e83b90032013a003c03d0012010c00383ff074e274c04880cd0485024600480310052010c2a985d70a9e312c184827f013e03f41dc85db009d023e2078454800f00f42eb80290012010c2ab854f0c76008c06681051812274c1d381ff073232f4003806f1d65013e21d83b6807b04ac2eb810905be39d2019c57308aa1dfc2264009806200a42eb803d09d6013c0048029007a023c01983ab18ae0b7c64e40338bae00a4047813f006200f40198009008616f46c9888d023d023e014803d0bae00c42ed87e70aae48b40278009008606d4019854f0c7600742de85350bee03a402d828d0ab615b430e808f1b26325c4468ddb068a43fc4a5867b0e561b4431f82930e7e1f8404d8f5e811f153c2ab922d0c760074014803d0bb6016c2ad804f0012010c0da80330b7a0eac62b83450cee15c2027c03d0066002401880290086154c2eb854f0c7600747018e8b1842326c91687e701e606bc2ed804f065a223c075806c809f18ec0908f730bda044201fc63b003a16f433b860f0ab60d1201ec009005200ec01e8d8105be396201ec03b00120b6401482dd1b3100ee31d80e7065a16c2019c0090052175c31d826f000218cc027911102560bdc2bd862c801300a42eb863b0066002413780010c66013c04e8ce8806700c401485d71b26331c6cb83ab004a315a004c0290bae00240128d230052010c004802517ae00cc0188d1f245a153c31d801d0b7a176c684803b00b6042201dc55b068a19dc33c84810045009631d80cd020a23fa004c0430052445401885530aae175c2a7863b003a14d491687e7012e176c1e48009019a041406983b12046114c22a888f027e10bc13e81cb045a0a3439580250dd639dc1da851f1b82370c33c8dc4806300a402185d70c7616f4059841d083604fc018803f007a33a45eb8115006608b4397874b007630fc07982b4807700f401480b3083a00fc018841b0bae348c0218bd7006604fc31d8115045a1cac39b8ce90b7a0f242e985db0aa6153c00e803b235a0a140ed8d1919ba0634860856109de0d1466a8677047e12bc2d480c50d9900f62eb8029007e18ec01e826f235a18ca01ec031007a16f42eb80290166102420d803f0792174c2a9854f0c7600740488e91011e0d44741803b0abe0f0c1a285a50cee076c257408f807e00a405984090836024474381130682175c74883f1006216f42ab8043083a00f409f822d0ce21cac3c880c90e5e1d2c1e4821f0ba6176c2a9854f0c76007403183bd1cf60154374808f0fa61b34070810d08ae0e2c08783da81c316f443782b4807f00c431d85d70166107401f811507e2274c02180e500c609fc07083a906ea2f02070c5d7008602cc20e803f00620fc431d811513a60394031827f07920ef402085d30bb6154c2ab801d0b7a027c3e986cd01c24304086838b1186090c976818281c3027c20e84a5038a07441ca84ed01c1039605983f1006218ec2eb8029083a00fc08a804301ca00ec40c411584de46b431840e593a603941cd827e81cb2f6c1bf8d26807f00c4059841b07e200a402185d70c7600fc00089d3012203941a8803b03fe0e6c74a837f184d03962eb804301660fc4204841b0062010431d8029083a00fc00089d307920d3c04880e50e561e442e985db0aa6155c2a7801d0b7a018c1de81ff075222bc04f87d30d9a043422b838b0cd6043e2ef845a821b027c1ca855b09da0d1433b84af038a074407040e5985a3ae41bf839b1d320ee4753409185be00c201dc3c90782153c53e85d30bb6154c31d801d038a043401d80d0807f010409f803f0e66)) (q (ReplayFast.packedGroup 6 0x544a3807500b20c142fd86d1007e04bc0ba817918d214d409d857911c9005602c83050bf61b4401f816b000219dc00a806d040e4a14097825d058643a452f821d14b6475482e81690982082200ac63b00b20c1401f816b0002016c5318879041e005402a899714ba18740b4831f02ca012c030c3df0c460f0413a405b80b20c142fd86d1000219dc02987e30fa2109c18f8a3f0cc23d0c33e4059807e000402c8a6914ca1b4c0308a391dfe28c447c85a7129608748d886bf02ca013402d806c809b04bc8f6804d0665016e0008a6510fe124c02d406180022994172815105fe01147ed822f00d6090a01fd017007d016e10792070f621e1c10a805b00d606242bf80ad072e170a02dc2150c7619dc023859d031215fc61780c108e204040b0403fa45a1b9479c81f50cee0cbc460805b00ea41e400e800100da04bc0b59221146a0bfc7ff805100261c3c38c902b088a0f4c01f879f1822296c60b837d1f81016e83c800100da48b433b816b128e47bc29b85ad0dca0c5419740598c7600044a5850700da00049108a6480af141c848800100da292c52689a1250a291a02aca630eb629a2029c5fb03610136056806b031101165328a3905f2472c0a8919d0f6601b43ac82e90572013200dc185008a02340c2801b008a036a027c687009d014632381470025011e31d8249008e49e483c80510376417c18281071045014683c802d008e00041248df500a2386416d8d6a80a30bb467982d91ad5011e83c8249014a18ec076804700ca291c5328a630a820c1473892791e85011e01680a5133a092431d927923621afc02389a7135226841d98485135615042fd8ebb23463b02023d2790c760be4035820f09961ec43e88047060a29b4534833309263cdc036804d863e290a023c63b05f200b410784cb043a49e4040808700d63b947ed8453029e011c17d804b065e05ec16080df0405012e10e84e1063e1304311404791c607cc51c404380d63f6c7fd814f025e14cc270806c808301b40d78012802b083c36c84cb0f661e8c84187130c3e3e941c091aa8023077c0f381e900ea03d40d68170801f001c0208551079e47f41e485111dba0054008800f00860dec07186550c9a0022021d3050083144484b92ca8073179c08385e7009600e4067402f80860104017824c80870d1c0218047009a10643808fb11dd60142026c04d1bfa0104126404d9dd6011c0218347009a014675c8daf05be34ea020c0411eb50136380842100860d1c030834700860134380842100fa0e840918eb2809b011c02183471b663afc75a870108420472023c43508160c4a021c34706c2013484b900b05664b04023805f215a075c02184e30c7600bc028807d058a015c08c85c101fe014c1d180551d59015e026807d0af24b0401787d90be101361a380571fb21c041ab84db06b2003c1bd843500b2013403e81270746069202cccb100fa0e8c75340578082093202ac05505be01f4698405580fa369a021c159088e010a028c2150d05010e84b84db2165010628885251dce01040078445213901060038558807f09cc3f8403d89fe02c2009c03f007a342400984250045004e01f803d1a1220d40208d15007e00f46848d13002630f402b8042808300fc01e910d1a11004e01f803d1a120e8c68680130e92343a01ec03d1a2a01042eb805b187a00fc1ce8d0d0d4a207a020cd1319ce016401e8d1500822f5402d8c3d007e03cc1ce8d0d0ad21ce403387c300aa0142033c03f007a34541a583f10a46381a02cc05b187a00f468a804117aa16f467380f3073a199c02c405b807a3454201803e80b3342c0318d0c807b016c5ea803d073634346738cc5000201644e9405b875230f401f839b033a343202cc37f00a3018c685403f80a230f4688805900a230f46888067198a014461e8ce7007e344c89a872b0dd6344497380110742016c686403f80a230f4688803f1a2a175c03783a11a1a08c4195934c80df014461e80591a2100fe028803f1879019e1d58d1480b701045ea807d026e1ea46854059874e3422028c0511a12344402c83991a1a15dc87285691a160ec402d83371a25016e0208bd519ce20bc27e91230efa1cd42e58cc480b334440288d09074a3452028cf9d1a263f64845911d0046102c021c5f70a6a34540218bd5212e041c26e8039238a4aa4688839f1a1a3cec1de8ecd10a2489a021cd0f0046010c685807d00a1010e1c0851b00aa010c37580f90f5a336c1d88ef300a34714686839f1a21010e1c087c720ca339a020c0431a26014431d85bd0082339c6fe8d09198a09142c68d0b0f8a34341ce8263187901460208dfd1a12167405e8c3d074e1a94688404f8d261b32020c0411bfa34240218d1304de013c0838ce7187a0e7468680631a160df4662880713a618e4604404f879e37f4684801d008616442c5804123324a7461e83a7073a344468685d90ba21f4c03d86cc8087029400383ce8083424405a403f8756344201ec03d07e2008c01f8d0907520e9461e83271a2100fe8588022807b0fc42fb803d007e343c0218d11002634341d18040808717dc01e83f1075601067ec8c3c807f0fc4380403d87e23424703886b07520e6c61e80511a1900ee2498ba8806b1b0c5684031840e0c1490d4029800e18ec848929c804b001c122401980ce24ea004c6cd0b52) (ReplayFast.packedGroup 6 0x19142b480a3072a005403c832d00ee0aac216905d1b0218e401e40159bda006c00080408023028c09b400f801e37f41264003a2ae113c80b9157028e00840fc804d0062000c50e812f00260bfc54f91f51dfe2afc117814907ba01d43814003804200c48ab81f9202e01340018321063a004401f864714b247b400a85ee807f00c480b802122ae07e4026800306420c7400886db00023f1c05b8fd115850046510806d20a61fca001c031028e000c50880111442198402d4011865601b450986db03f20bbc8078fef14163bfc0a44003806218a40fc86e5007e01241ef864f0a5a0adc8f187b30f5e1ed4389875d0b4200440c8830d0cb21acc36685bb02920ab406c800280232ae4555832b025e01d40088067147901260fc804900621b6c27a403f807e1324024ca95025e0bfc009403fa06a1ebc3ae864f056e41fc2dc8aaa8043455c0fc9017006225d449786db004225ec24b803f063a01244b3403f8062405c4ba892f004225ec02c89408043405c8ab814706562504000803f0b5a008431b403f83f2256c17f803e806301ac0398061143e022c4bb8023016e00040688c3900c200c45718247028d01ce0188ae300e6091c4ea407380c24692018cadf00c2287c045897700d600c4011406b80c2287c1958ae315be0c742648ab680c301841948a5680c30004137832d26ca167419682171e7217d430a8e18809f013c473405f80f621d2028c05f04c10136225887d054900fe0a38831002500ee1368aca8063125c0304023804600ec4a4803f134e081c0188a4900ea03dc2d087b50906298a01dc03b007e269c83c830514d100ee5318023092a00ec52e803f134e054c0978f98804701b4011803f134e01345314049841e3e8479e9032807f298c01d8a5d22ae29a417c8073005a2524108803105de1ecc3da87590fca168401f8a3707d601ac07d80d701b201fc11a8a2e807f0c040098d77204100ee531804914ae0144036803b134e00fc8ab8a68807f00fc01d89a7092200b44a482110cc61ec43328f5324c90146196803f94d600fc036803b134e00b44a4803100f9012601d8447134d00fe01d89a700e600b44a4821102be00c42238f6d14ae01ac90787b50b4203ec06b87f5091e290201dc03f0076298a01fca63007e0134535403f80da298c01f8a5724f248f44a4403fa4f200fc182844514d100fe4a48a630062111417c803f149100c6531803100da0cb453586d5009201444d3802d1292111c10882ef14ba1ebc3ae90171f8629a418f86bf22fe187c5208a37013641a48d382b7145e0a4c1854051806201b401dc32d14d6405c01d8a68809b005452440318062252401689a7009a49e49428a6a806300c44d3820b009221ec43b915704363f0c53482f90d7e1b845359035092e1ecc3d787b10fca1d1c33287d11492111c52e92490c9617ec1808f61099215748149089146e1acc32d8a610a7614fc0ae8fb9234e47543938203045e28bc3a280d70536420412b4031892a0124018815314ba111401881e702d603b40d58a69102a23b2018c16b01da06ac0288a6911da1ecc389803080a3082c9168a4900ea13143d987b10f6a1eec38986650b4200440b881b701de02840538335146e0254517404994ae012431c804d22ae405c4a4924f134d012652b8a6905f2123443d8877009200b47e189490dc229241088a6b05de17e464a8c1b0f661ec4358865b0cba19843a987e50cca3dfc520853b0a7e0c7c39484d900da1cac3a780dd026a04b40dc90ff057e0b8a024ca6914ae12344d38049129249e45d48a6a809329a44d3875114ae29a424689a7041e131c3d987e50e260be418285fd0c1a04cc937848b00a219040a7801314ba01ac10b91f30c3a0bf40248ed280470cb4535400d85a6003416d802280fb1b541b7871e80e7022400380b480870a0402140718156210a037c63b11a9019e000816e80470b4416e8cc2801b008c00682cf05a501962ec852a80c31aec81a81e90d561ec202dc4932059016610584970b0215f43598a7280ab0a8c4284053800e0932025cad112e60ab4540400987760022022c6e31115010e34d8c57006e331a00cc31d0656128a00ac6d5041e005402591ef007e01b400c80431dfe141c02d4043a0f205ac229863524ba0594021831f00c1006602586d502d6006431d91cb0f661f9483c805500a628e4918806b008a08bc12140198096005436a803f02d6006449d894b002a1b54025803f02a244944a091ef00da472c3d98759063e111449e927b1285012e0b5804b110641e429b80750666405c036404d8c7641e4534404b860a3bfc1078015009a01b4283804b20f229a402c8a3080970134036850700963bfc107801500b724e44a480598b4e1522026c6d523961ec433287af0e8e0c140258eff05fe083c00a812f032647b424b833309920d0c096807300e207a40c7804d129620344078939128a24f4372862b0de63c9c39d87430b460a6414b823309a63d7a026c21d0099012e36a801500ea0bbc19987af0f6a01b43ae85a10a8607a40f580d910e60b3c18f907d1dfe289a01fc17705dd00560008059002a17ec1828427007e4a14036816b0a0e200c22984550d7a45ec5d4847f14c1005600a8059060a17ec3688001128e083403a88c71e0628d452d863502d2012c03691a9145a141c475404b8002))) (q (q (ReplayFast.packedGroup 5 0xb42584003879a004c00080030b7e008c4d0902311f628cc523802b0db6405c8ce806c8007004c00c88fb04b2000c194896f139a4d0c54b8aaf142a054417f80988007006412c80130006246c4e2821106520cac4c8831713a1000e00c818d049e408c117825911f6000c4ac896502a20bfc15c82e906520cac3ab892d12e61d7c7f14003803223ec12c8013000600b619583290999000e00c88fb04b2408c117802d06520cac01787b30e261d640018a9d00622822001c15105fe1834944815700060ae42228aac805f13dc7a5402d95322ac48378acf202e0cac01a8a1680330064195804a803300ec1948039063a132401b4013805e3f0c37091570002004c2df8a47127e293452588fb0059004e0178fc30dc2455c194831d006600f447d818d0032093c0098ad1153a049455a40138416004c559917f1525004e24b8012807b012c01b84c9007100ce564896f0a9a0ab447d8a7a805f3f0c3709157005e0ca418e8033009600dc01c84c900772b244b782ad14f500e64968a17055a280201bcab112ca0ab453a403386521b8418e803b0d9e0a3c77f80190a9a082c26587b30f5e1d643c4803312e62b4454e8abd156a457418082eb24f63c7a019c20b22fe00c62648a92805f3f0c3709157000216fc523893f149a292c77f802d842245fc5194015805a0054126402da0f200b422a80150062090c26e91b10d820874016863b005e0624183905d1e6648da017c0150062090c28784df09ba46c436086bd247649e410e802f005a0f240c48379085a00cc03188890262464c006403383b612bc037847707c601a406191d48063005431d80d4805f00e400a88e0805708bc00085bf046a062a00ad079002900866bd837d1ae5005693c80470042020404381070206042c016863b002a0a344ec81e3005e00ac229402f851a172411f402b80e2193a010c2290102021c081810b005a008405480bf005640640b1907908a500861e49279054e08a40408087020e040c085802103f60e3c27481a30a7212bc01787e6804318ec01091fd246d008629980a514fa14c41224015814a0912009c20b05cd004600983cf0022014a009c64510c215a43a08f2300232184322856900220a9c052899d0102021c151853307920634016863b24f241e44ec845324660912008c8610c8a00441e788610bae16f432283b9002600541d38c5518ee32242c68c8e802b37c46c28e5b0b1a39aa009c8610036004c322856901460e542ec85d70b7a0ee41dd801d190e39346f68e55006e146c0008015004a360401e86390066031c032852f08d64af40278708802b37b400088610036004c64380371ca6) (ReplayFast.packedGroup 4 0x88446485450f961f343b7873506a608946b040118e120212006c3c90ad2167c289863b2422028c1ca83bd21e2175c31d8093048a01742ec800b2122003411f8563245500361e4800b0d3a3e54188800c800b15a42ec85d7001618ec2de800f000a167c87884f90a264844049824504c60174021801722da2254848801105620a3c11f85630261005e0008636800b0f2400783bd0ad217642eb85af0762002c31d801d0b7a09bc2c88005003e028c009929d00f61dac0084013a51a020c02a4005800237b46f98def08e61f1c3e686eb0e6a00141128d5e8017002c97a8243233e0912005c5af00a6176400980250fd610ec003863b2666466446984410c9e14a4005903a80271b3421d8050801709141438026800700541e78003000e35ea001c0151aba00040018535070600845f480631aea002c1ce8c528007003c6b84001802a000c0099017002e42440008019127e2684523806d2442293200cc0030026006479c8205202e001c01480172122007418e86250b0601142fb8579068e149c27b80110a7a306c45e40199e7207d400b86e7000e00742d6862b100223642f58019018e011200cd22d11820a72009c0030dce001c00e922d11ca45a40fa8013118a015c2c5859104d208f441e401380064244000801321220c7425840138002)) (q (ReplayFast.packedGroup 2 0x17642eb85af0c76007400d80a300260e5403d86cd0cda004430c85d70bb20f24007863b003600742b483bd001a004c05183950b5e164403d86cd253a3c9c01280090a32234c3c787d3000a002c2de80170002006400188b9003e0b3c663401f874e4b3200cc5dd0001005e1f8804304de005c2ee80ca802f) (ReplayFast.packedGroup 1 0xa83cf079216bc003934b21220f24000863b003a16242c785af00bd00061e485d90b5e002c00082e10785000602983c9001a164400783bd0ad2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26253 : (runProg 6 (evenMask 217) (s26253,get4 s26253 0) p26253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h82 h84 h88 h90 h92 h94 h96 h100 h102 h104 h108 h112
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s26253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R Z5092 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2154,(R Z6797 u88 88),Z2154,Z2154⟩,⟨Z2986,(R Z7528 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u84 Z173 84),Z4308,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1092,(R Z5472 u100 100),Z1092,Z1092⟩,⟨Z2352,(R Z6957 u88 88),Z2352,Z2352⟩,⟨(R Z3201 u30 30),Z7746,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u104 Z383 104),Z4708,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u26 Z1398 26),Z6023,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2546 49),Z7103,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3378⟩,⟨⟨Z602,Z4897,Z602,Z602⟩,⟨Z1828,(R Z6463 u92 92),Z1828,Z1828⟩,⟨Z2768,(R (R Z7228 u82 82) u92 92),Z2768,Z2768⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4052,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5177,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2177 108),Z6846,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3025 63),Z7588,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4368,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5643 u112 112),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2371,Z7007,Z2371,Z2371⟩,⟨(R u94 Z3221 94),Z7796,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u65 Z447 65),Z4748,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z6095,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2621 113),Z7134,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3456⟩,⟨⟨(R u79 Z656 79),(R Z4942 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1933 38),Z6615,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2805 u102 102),(R Z7263 u82 82),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4116,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1006 84),Z5360,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2229,Z6892,Z2229,Z2229⟩,⟨(R Z3094 u44 44),Z7620,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z275,(R Z4500 u112 112),Z275,Z275⟩,⟨Z1273,(R Z5772 u100 100),Z1273,Z1273⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7039 u82 82) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),Z7852,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z500,Z4792,Z500,Z500⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6187 u82 82) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,Z7168,Z2664,Z2664⟩,Z3519⟩,⟨⟨Z704,Z4988,Z704,Z704⟩,⟨(R u104 Z2010 104),Z6713,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2872,Z7358,Z2872,Z2872⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4184,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,Z5409,Z1063,Z1063⟩,⟨Z2326,(R Z6914 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R Z7659 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4640,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u26 Z1311 26) u30 30),Z5850,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u113 Z2528 113),Z7080,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u79 Z550 79),Z4836,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1765,Z6327,Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R (R Z7205 u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3595⟩,⟨⟨(R u15 Z727 15),(R Z5051 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2113,Z6746,Z2113,Z2113⟩,⟨(R u49 Z2920 49),Z7485,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3976,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R Z5117 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z2163 108),Z6810,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3002,(R Z7538 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u84 Z181 84),Z4322,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1112,Z5493,Z1112,Z1112⟩,⟨(R u38 Z2357 38),(R Z6973 u92 92),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3209,Z7763,Z3209,Z3209⟩⟩,⟨⟨(R u104 Z394 104),(R Z4720 u112 112),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1468 u30 30),(R Z6035 u82 82),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2550 49),(R Z7108 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3395⟩,⟨⟨(R Z612 u92 92),Z4902,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1897,Z6539,Z1897,Z1897⟩,⟨Z2781,(R (R Z7236 u82 82) u92 92),Z2781,Z2781⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5317 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2181,Z6870,Z2181,Z2181⟩,⟨(R u127 Z3050 127),Z7594,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4444,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1185,Z5652,Z1185,Z1185⟩,⟨(R (R Z2395 u102 102) u112 112),Z7013,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3232 63),Z7812,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z455,Z4753,Z455,Z455⟩,⟨(R u96 (R u94 Z1540 94) 96),(R Z6115 u88 88),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u113 Z2632 113),Z7141,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3467⟩,⟨⟨(R u79 Z660 79),Z4950,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1943 38),Z6628,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2826 63),(R Z7269 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4127,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z5379 u100 100),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u108 Z2278 108),Z6898,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3099,Z7631,Z3099,Z3099⟩⟩,⟨⟨Z287,(R Z4561 u100 100),Z287,Z287⟩,⟨(R Z1286 u90 90),(R (R Z5783 u100 100) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2478 u40 40),(R Z7044 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z509 u90 90),Z4796,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6211 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2672 u20 20),Z7172,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3546⟩,⟨⟨Z708,Z4999,Z708,Z708⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),Z6729,(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,⟨(R Z2883 u40 40),(R (R Z7399 u88 88) u92 92),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4268,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1072,Z5415,Z1072,Z1072⟩,⟨Z2331,(R Z6934 u92 92),Z2331,Z2331⟩,⟨(R u127 Z3153 127),(R Z7677 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4660 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1362,(R Z5864 u112 112),Z1362,Z1362⟩,⟨(R u113 Z2532 113),(R Z7085 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3317⟩,⟨⟨(R u79 Z557 79),(R Z4845 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1786,(R Z6367 u88 88),Z1786,Z1786⟩,⟨(R u113 Z2732 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3632⟩,⟨⟨(R u15 Z732 15),Z5055,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2130,(R Z6751 u82 82),Z2130,Z2130⟩,⟨(R u113 Z2946 113),(R Z7499 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3990,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z5131,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2167,(R Z6819 u92 92),Z2167,Z2167⟩,⟨Z3012,(R Z7556 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z200 1),Z4352,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1130,Z5508,Z1130,Z1130⟩,⟨Z2361,(R Z6980 u92 92),Z2361,Z2361⟩,⟨(R u94 Z3213 94),Z7768,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u1 Z414 1),Z4733,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1478 94),Z6051,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2570 113),(R Z7114 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3433⟩,⟨⟨(R u15 Z621 15),(R Z4911 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1919 u102 102),Z6563,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2792,(R Z7251 u82 82),Z2792,Z2792⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4092,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z5325,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2212 u44 44),Z6880,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3061 127),Z7601,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u38 Z256 38),Z4460,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5669 u100 100),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R Z2399 u102 102),Z7026,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3237 63),Z7816,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z472,(R Z4764 u112 112),Z472,Z472⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6139,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z7148,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3493⟩,⟨⟨(R Z692 u30 30),(R Z4956 u100 100),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1977,Z6671,Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R Z7287 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3759⟩⟩,⟨⟨⟨Z88,Z4140,Z88,Z88⟩,⟨Z1025,Z5397,Z1025,Z1025⟩,⟨(R (R u108 Z2291 108) u112 112),(R (R Z6903 u82 82) u88 88),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u108 Z3109 108),(R Z7646 u92 92),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4578 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u26 Z1292 26),(R Z5787 u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u49 Z2511 49),(R Z7051 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z518 15),(R Z4803 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u38 Z1730 38),(R Z6231 u82 82),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u84 Z2682 84),(R (R Z7190 u82 82) u92 92),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3564⟩,⟨⟨Z712,(R Z5020 u100 100),Z712,Z712⟩,⟨Z2083,Z6733,Z2083,Z2083⟩,⟨(R u104 Z2888 104),(R Z7411 u92 92),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3823⟩⟩,⟨⟨⟨Z150,Z4296,Z150,Z150⟩,⟨Z1077,Z5440,Z1077,Z1077⟩,⟨Z2343,Z6944,Z2343,Z2343⟩,⟨(R u127 Z3164 127),(R Z7685 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z359,Z4676,Z359,Z359⟩,⟨Z1367,(R Z5963 u82 82),Z1367,Z1367⟩,⟨(R u113 Z2536 113),(R Z7091 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3324⟩,⟨⟨(R Z587 u44 44),(R Z4865 u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1791,(R Z6391 u88 88),Z1791,Z1791⟩,⟨(R u113 Z2743 113),(R Z7217 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3641⟩,⟨⟨(R u15 Z741 15),(R Z5078 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2136,(R Z6758 u82 82),Z2136,Z2136⟩,⟨(R u113 Z2955 113),(R (R Z7508 u88 88) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4036 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z789 79),(R Z5155 u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z2173 108),(R Z6827 u92 92),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3016 u90 90),(R Z7566 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z221 65),Z4360,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,(R Z5614 u100 100),Z1154,Z1154⟩,⟨(R u38 Z2365 38),Z6998,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3217,Z7786,Z3217,Z3217⟩⟩,⟨⟨(R u65 Z437 65),Z4739,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1482 94),Z6071,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2594,Z7128,Z2594,Z2594⟩,Z3451⟩,⟨⟨(R u79 Z645 79),Z4918,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u38 Z1929 38),Z6587,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2801,(R Z7256 u82 82),Z2801,Z2801⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4100,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),Z5350,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z2219 108),(R Z6887 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3071,Z7608,Z3071,Z3071⟩⟩,⟨⟨(R u38 Z262 38),Z4484,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u26 Z1236 26),Z5692,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7034,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),Z7842,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z486,Z4784,Z486,Z486⟩,⟨Z1659,Z6159,Z1659,Z1659⟩,⟨Z2653,Z7159,Z2653,Z2653⟩,Z3500⟩,⟨⟨(R Z696 u30 30),Z4964,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 Z2004 104),Z6703,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2850 127),(R Z7291 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4168,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1051,Z5402,Z1051,Z1051⟩,⟨Z2300,(R Z6908 u82 82),Z2300,Z2300⟩,⟨Z3124,(R Z7651 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z308 15),Z4624,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1302 26),(R Z5828 u112 112),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u49 Z2524 49),Z7069,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z539 79),(R Z4828 u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6283,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2694 u100 100),(R Z7200 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3575⟩,⟨⟨(R u94 Z716 94),Z5041,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2107,Z6739,Z2107,Z2107⟩,⟨(R u104 Z2899 104),Z7445,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3831⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4302,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1083,(R Z5466 u100 100),Z1083,Z1083⟩,⟨Z2348,(R Z6949 u88 88),Z2348,Z2348⟩,⟨Z3194,Z7739,Z3194,Z3194⟩⟩,⟨⟨(R Z377 u40 40),Z4692,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5991,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2541,Z7097,Z2541,Z2541⟩,Z3352⟩,⟨⟨(R Z591 u44 44),Z4887,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1814 u100 100),Z6412,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2753,(R Z7223 u82 82),Z2753,Z2753⟩,Z3647⟩,⟨⟨(R u79 Z746 79),(R Z5084 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2144,Z6769,Z2144,Z2144⟩,⟨Z2977,(R Z7522 u88 88),Z2977,Z2977⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z5095,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2155,(R Z6803 u88 88),Z2155,Z2155⟩,⟨Z2992,(R Z7529 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u84 Z175 84),Z4312,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1095,(R Z5490 u112 112),Z1095,Z1095⟩,⟨(R u38 Z2353 38),(R Z6958 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3202 u30 30),Z7747,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4710 u112 112),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1404,Z6027,Z1404,Z1404⟩,⟨(R u49 Z2547 49),Z7104,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3392⟩,⟨⟨(R u108 Z604 108),(R Z4899 u112 112),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1834,(R Z6479 u92 92),Z1834,Z1834⟩,⟨(R u38 Z2769 38),(R (R Z7229 u82 82) u92 92),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4058,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5184,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2178 108),Z6847,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3037 63),Z7589,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4424,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5645,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2380,Z7008,Z2380,Z2380⟩,⟨(R u94 Z3222 94),Z7804,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z449 65),Z4749,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1534 94),Z6099,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2622 113),Z7135,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3458⟩,⟨⟨(R u79 Z657 79),Z4945,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1934 38),Z6619,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2806,(R Z7264 u82 82),Z2806,Z2806⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4120,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u84 (R Z1017 u82 82) 84) u88 88) u92 92),Z5361,(R (R (R u84 (R Z1017 u82 82) 84) u88 88) u92 92),(R (R (R u84 (R Z1017 u82 82) 84) u88 88) u92 92)⟩,⟨Z2241,Z6893,Z2241,Z2241⟩,⟨(R Z3095 u44 44),Z7622,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z276,Z4504,Z276,Z276⟩,⟨(R Z1282 u90 90),(R Z5773 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7040 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z506 u90 90),Z4793,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6195 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2669 u20 20),Z7169,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3524⟩,⟨⟨(R u94 Z705 94),Z4989,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2029,(R Z6714 u82 82),Z2029,Z2029⟩,⟨(R Z2880 u40 40),Z7360,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4188,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1064,(R Z5412 u112 112),Z1064,Z1064⟩,⟨Z2327,(R Z6915 u82 82),Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R Z7663 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4644,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u26 Z1313 26) u30 30),Z5851,(R (R u26 Z1313 26) u30 30),(R (R u26 Z1313 26) u30 30)⟩,⟨(R u113 Z2529 113),Z7081,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z551 79),Z4837,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1770,Z6347,Z1770,Z1770⟩,⟨(R u49 Z2719 49),(R (R Z7206 u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3596⟩,⟨⟨(R u15 Z728 15),(R Z5052 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2116,Z6747,Z2116,Z2116⟩,⟨(R u49 Z2932 49),Z7488,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3980,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z5120,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 Z2164 108),Z6812,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3003,(R Z7542 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u84 Z184 84),Z4324,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u94 Z1122 94),(R Z5504 u112 112),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2358,(R Z6974 u92 92),Z2358,Z2358⟩,⟨(R u94 Z3210 94),Z7764,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u104 Z397 104),Z4724,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1469 u30 30),Z6039,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2551 49),(R Z7109 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3399⟩,⟨⟨Z618,Z4903,Z618,Z618⟩,⟨Z1911,Z6547,Z1911,Z1911⟩,⟨Z2783,(R (R Z7237 u82 82) u92 92),Z2783,Z2783⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4072,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5320,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2182,Z6872,Z2182,Z2182⟩,⟨(R u127 Z3051 127),Z7596,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z244,Z4448,Z244,Z244⟩,⟨Z1186,(R Z5665 u100 100),Z1186,Z1186⟩,⟨(R (R Z2396 u102 102) u112 112),Z7014,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3233 63),Z7813,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z459,Z4755,Z459,Z459⟩,⟨(R u96 (R u94 Z1541 94) 96),Z6119,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u113 Z2633 113),Z7143,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3488⟩,⟨⟨Z671,Z4951,Z671,Z671⟩,⟨(R u38 Z1944 38),Z6659,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2834 127),(R Z7270 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4128,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),(R Z5380 u100 100),(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨(R u108 Z2284 108),Z6899,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u108 Z3100 108),Z7632,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z294,(R Z4572 u100 100),Z294,Z294⟩,⟨Z1287,(R (R Z5784 u100 100) u112 112),Z1287,Z1287⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7045 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z510 u90 90),Z4797,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1712,(R Z6219 u82 82),Z1712,Z1712⟩,⟨(R Z2673 u20 20),(R Z7178 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3547⟩,⟨⟨(R u94 Z709 94),Z5000,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6730,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R Z2884 u40 40),(R Z7401 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3799⟩⟩,⟨⟨⟨Z141,(R Z4274 u100 100),Z141,Z141⟩,⟨Z1074,Z5416,Z1074,Z1074⟩,⟨Z2338,Z6936,Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R Z7682 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4664,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1363,Z5872,Z1363,Z1363⟩,⟨(R u113 Z2533 113),(R Z7086 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3318⟩,⟨⟨Z565,Z4847,Z565,Z565⟩,⟨Z1787,(R Z6371 u88 88),Z1787,Z1787⟩,⟨(R u113 Z2733 113),(R (R Z7213 u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3633⟩,⟨⟨(R u15 Z735 15),Z5056,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2131,(R (R Z6752 u82 82) u92 92),Z2131,Z2131⟩,⟨(R u113 Z2947 113),(R Z7500 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4000,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z785 79),(R Z5150 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2168,(R Z6820 u92 92),Z2168,Z2168⟩,⟨(R Z3013 u90 90),(R Z7562 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4354 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1133,(R Z5588 u100 100),Z1133,Z1133⟩,⟨(R u38 Z2362 38),(R Z6981 u92 92),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3214,Z7772,Z3214,Z3214⟩⟩,⟨⟨(R u1 Z415 1),Z4735,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1479 94),(R Z6055 u92 92),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2572 113),(R Z7115 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3434⟩,⟨⟨(R u15 Z622 15),Z4914,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1920 u102 102),Z6567,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2794,(R Z7253 u82 82),Z2794,Z2794⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4094,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),(R Z5342 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2214 u44 44),Z6883,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3062 127),Z7603,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u38 Z257 38),Z4464,(R u38 Z257 38),(R u38 Z257 38)⟩,⟨(R Z1205 u20 20),(R Z5670 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2400 u102 102) u112 112),Z7031,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3238 63),Z7817,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4765,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6140,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z7149,Z2645,Z2645⟩,Z3495⟩,⟨⟨Z693,Z4959,Z693,Z693⟩,⟨Z1990,Z6691,Z1990,Z1990⟩,⟨(R u127 Z2846 127),(R Z7288 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4144,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1037,Z5398,Z1037,Z1037⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z6904 u82 82),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u108 Z3111 108),(R Z7648 u92 92),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4580 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u26 Z1296 26),(R Z5788 u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u49 Z2514 49),(R Z7052 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z519 15),Z4806,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1736,Z6255,Z1736,Z1736⟩,⟨(R u84 Z2686 84),(R Z7192 u82 82),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3566⟩,⟨⟨(R u94 Z713 94),(R Z5038 u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z2084,Z6735,Z2084,Z2084⟩,⟨(R u104 Z2891 104),Z7413,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3826⟩⟩,⟨⟨⟨Z156,(R Z4298 u112 112),Z156,Z156⟩,⟨Z1079,Z5441,Z1079,Z1079⟩,⟨Z2344,Z6945,Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R Z7686 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z365,(R Z4680 u112 112),Z365,Z365⟩,⟨Z1381,(R Z5975 u88 88),Z1381,Z1381⟩,⟨(R u113 Z2537 113),(R Z7093 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3325⟩,⟨⟨(R Z588 u44 44),(R Z4867 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1808,(R Z6395 u88 88),Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R Z7218 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3642⟩,⟨⟨(R u79 Z742 79),Z5081,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2141,(R Z6760 u82 82),Z2141,Z2141⟩,⟨(R u113 Z2956 113),(R (R Z7509 u88 88) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z5156 u100 100),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u108 Z2174 108),(R Z6828 u92 92),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3017 u90 90),(R Z7568 u92 92),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z225 65),Z4362,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1155,(R Z5615 u100 100),Z1155,Z1155⟩,⟨(R u38 Z2366 38),Z6999,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u94 Z3218 94),Z7791,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4741 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1499 u95 95),Z6079,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2597 49),Z7129,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3452⟩,⟨⟨(R u79 Z646 79),Z4919,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u38 Z1930 38),Z6595,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2802 u102 102),(R Z7257 u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4104,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z951 84),Z5351,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 Z2223 108),Z6888,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3080,Z7609,Z3080,Z3080⟩⟩,⟨⟨(R u38 Z263 38),Z4488,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u26 Z1241 26),(R Z5761 u100 100),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7035,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),Z7849,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z489,Z4786,Z489,Z489⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6163,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2655,Z7161,Z2655,Z2655⟩,Z3505⟩,⟨⟨(R Z697 u30 30),Z4965,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 Z2006 104),Z6707,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2852 127),(R Z7292 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4172,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1053,(R Z5404 u112 112),Z1053,Z1053⟩,⟨Z2312,(R Z6909 u82 82),Z2312,Z2312⟩,⟨(R u63 Z3125 63),(R Z7656 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4628,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1303 26),(R Z5839 u112 112),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u113 Z2525 113),(R Z7070 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z543 79),Z4831,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6287,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2700,(R Z7201 u82 82),Z2700,Z2700⟩,Z3579⟩,⟨⟨(R u94 Z717 94),(R Z5047 u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2108,Z6740,Z2108,Z2108⟩,⟨(R u104 Z2902 104),Z7449,(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3832⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4303,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1086,(R (R Z5469 u100 100) u112 112),Z1086,Z1086⟩,⟨Z2349,(R Z6951 u88 88),Z2349,Z2349⟩,⟨Z3198,Z7740,Z3198,Z3198⟩⟩,⟨⟨(R Z378 u40 40),(R Z4696 u112 112),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R (R Z1390 u92 92) u95 95),Z6007,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u49 Z2542 49),Z7098,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3357⟩,⟨⟨Z593,Z4888,Z593,Z593⟩,⟨(R Z1815 u100 100),Z6435,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u38 Z2756 38),(R Z7224 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3649⟩,⟨⟨(R u79 Z747 79),Z5085,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2145,Z6791,Z2145,Z2145⟩,⟨(R u26 Z2978 26),(R Z7523 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3922,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,Z5099,Z758,Z758⟩,⟨Z2156,(R Z6805 u88 88),Z2156,Z2156⟩,⟨Z2994,(R Z7530 u88 88),Z2994,Z2994⟩⟩,⟨⟨Z178,Z4318,Z178,Z178⟩,⟨(R u94 Z1110 94),Z5491,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2355,Z6970,Z2355,Z2355⟩,⟨(R Z3203 u30 30),Z7755,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z390,(R Z4712 u112 112),Z390,Z390⟩,⟨(R u26 Z1410 26),Z6031,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2548 49),Z7105,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3393⟩,⟨⟨(R u108 Z606 108),(R Z4900 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1871,(R Z6483 u92 92),Z1871,Z1871⟩,⟨(R u38 Z2773 38),(R (R Z7234 u82 82) u92 92),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4060,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5187 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2179,Z6859,Z2179,Z2179⟩,⟨(R u127 Z3045 127),Z7591,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4432 u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5648 u112 112),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2381,Z7010,Z2381,Z2381⟩,⟨(R u94 Z3223 94),Z7806,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u65 Z450 65),Z4750,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1535 94),(R Z6103 u82 82),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2623 113),Z7136,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3460⟩,⟨⟨(R u79 Z658 79),(R Z4948 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1941 38),Z6623,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2814 63),(R Z7266 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u84 (R Z1018 u82 82) 84) u88 88) u92 92),(R Z5375 u100 100),(R (R (R u84 (R Z1018 u82 82) 84) u88 88) u92 92),(R (R (R u84 (R Z1018 u82 82) 84) u88 88) u92 92)⟩,⟨(R u108 Z2271 108),Z6895,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3096 u44 44),Z7627,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z284,Z4508,Z284,Z284⟩,⟨(R Z1283 u90 90),(R (R Z5775 u100 100) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z7041 u82 82) u92 92),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 Z3253 127)⟩,⟨⟨Z507,Z4794,Z507,Z507⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6199 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u20 20),Z7170,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3525⟩,⟨⟨Z706,(R Z4992 u100 100),Z706,Z706⟩,⟨(R u104 Z2066 104),Z6721,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2881,Z7361,Z2881,Z2881⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4254,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1070,(R Z5413 u112 112),Z1070,Z1070⟩,⟨Z2329,(R Z6916 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3151 127),(R Z7665 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4648,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R Z5853 u112 112),Z1341,Z1341⟩,⟨(R u113 Z2530 113),(R Z7082 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u79 Z555 79),(R Z4839 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1773,(R (R Z6355 u88 88) u92 92),Z1773,Z1773⟩,⟨(R u113 Z2727 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3613⟩,⟨⟨(R u15 Z730 15),(R Z5053 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2121,(R Z6748 u82 82),Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R (R Z7489 u88 88) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3985,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),Z5125,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z2165 108),Z6814,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3005,(R Z7544 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R Z189 u100 100),Z4340,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5506,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u38 Z2359 38),(R Z6978 u92 92),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3211,Z7765,Z3211,Z3211⟩⟩,⟨⟨(R Z400 u88 88),Z4728,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1470 u30 30),Z6043,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2568 113),(R Z7110 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3420⟩,⟨⟨(R u15 Z619 15),Z4905,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1912,Z6555,Z1912,Z1912⟩,⟨Z2788,(R Z7248 u82 82),Z2788,Z2788⟩,Z3683⟩⟩,⟨⟨⟨Z35,Z4076,Z35,Z35⟩,⟨(R Z887 u20 20),(R Z5323 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2187,Z6873,Z2187,Z2187⟩,⟨(R u127 Z3056 127),Z7597,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z247,Z4452,Z247,Z247⟩,⟨Z1192,(R Z5666 u100 100),Z1192,Z1192⟩,⟨(R Z2397 u112 112),Z7015,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3234 63),Z7814,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4758 u100 100),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z6131,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2634 113),Z7144,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3489⟩,⟨⟨Z676,Z4953,Z676,Z676⟩,⟨(R (R u38 Z1948 38) u40 40),Z6663,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z2837 127),(R Z7271 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4130,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u84 (R Z1022 u82 82) 84) u88 88) u92 92),(R Z5381 u100 100),(R (R (R u84 (R Z1022 u82 82) 84) u88 88) u92 92),(R (R (R u84 (R Z1022 u82 82) 84) u88 88) u92 92)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6900,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u108 Z3105 108),(R Z7643 u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4574 u100 100) u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1290 26),(R (R Z5785 u100 100) u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u49 Z2509 49),(R Z7049 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R Z511 u90 90),Z4798,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u38 Z1723 38),(R Z6223 u82 82),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2678,(R (R Z7188 u82 82) u88 88),Z2678,Z2678⟩,Z3551⟩,⟨⟨Z710,(R (R Z5017 u100 100) u112 112),Z710,Z710⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6731 u82 82),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R Z2885 u40 40),(R Z7407 u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3800⟩⟩,⟨⟨⟨Z146,(R Z4276 u100 100),Z146,Z146⟩,⟨Z1075,Z5417,Z1075,Z1075⟩,⟨Z2339,Z6937,Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R Z7683 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z353,Z4668,Z353,Z353⟩,⟨Z1364,Z5955,Z1364,Z1364⟩,⟨(R u113 Z2534 113),(R Z7087 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3320⟩,⟨⟨Z579,(R Z4861 u100 100),Z579,Z579⟩,⟨Z1788,(R Z6379 u88 88),Z1788,Z1788⟩,⟨(R u113 Z2738 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3637⟩,⟨⟨(R u15 Z737 15),Z5073,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2133,(R Z6754 u82 82),Z2133,Z2133⟩,⟨(R u113 Z2952 113),(R (R Z7502 u88 88) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),(R (R Z5153 u100 100) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2169,(R Z6825 u92 92),Z2169,Z2169⟩,⟨(R Z3014 u90 90),(R Z7563 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4356 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1136,Z5591,Z1136,Z1136⟩,⟨(R u38 Z2363 38),Z6993,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3215,Z7775,Z3215,Z3215⟩⟩,⟨⟨(R u1 Z426 1),Z4736,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1480 94),Z6063,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2573 113),(R Z7116 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3436⟩,⟨⟨(R u15 Z630 15),Z4916,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1922 u102 102),Z6571,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2797,(R Z7254 u82 82),Z2797,Z2797⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4096,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z5348 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z2217 108),(R Z6884 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3063 127),Z7604,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z258,Z4468,Z258,Z258⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5671 u100 100),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7032,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),Z7838,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4766,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6147,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z7150,Z2647,Z2647⟩,Z3496⟩,⟨⟨(R Z694 u30 30),(R Z4962 u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z2001 u40 40),Z6695,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2847 127),(R Z7289 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4152 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1046,(R Z5399 u112 112),Z1046,Z1046⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R Z6905 u82 82) u92 92),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u108 Z3114 108),(R Z7649 u92 92),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4584 u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u26 Z1297 26),(R Z5819 u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u49 Z2515 49),Z7058,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z524 15),Z4811,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1758,Z6263,Z1758,Z1758⟩,⟨(R u84 Z2688 84),(R Z7193 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3572⟩,⟨⟨(R u94 Z714 94),Z5039,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2104,(R Z6736 u92 92),Z2104,Z2104⟩,⟨Z2896,Z7422,Z2896,Z2896⟩,Z3829⟩⟩,⟨⟨⟨Z159,(R Z4300 u112 112),Z159,Z159⟩,⟨Z1080,(R Z5444 u100 100),Z1080,Z1080⟩,⟨Z2345,(R Z6946 u88 88),Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z7687 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4684,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1382,Z5979,Z1382,Z1382⟩,⟨(R u113 Z2538 113),(R Z7094 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3327⟩,⟨⟨(R Z589 u44 44),(R Z4885 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1812 u100 100),(R Z6399 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2745 113),(R Z7219 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3644⟩,⟨⟨(R u79 Z743 79),Z5082,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2142,(R Z6762 u82 82),Z2142,Z2142⟩,⟨(R u113 Z2958 113),(R (R Z7510 u88 88) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z5174 u112 112),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u108 Z2175 108),Z6840,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3018,(R Z7576 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z226 65),Z4364,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,(R Z5616 u100 100),Z1167,Z1167⟩,⟨Z2367,Z7000,Z2367,Z2367⟩,⟨(R u94 Z3219 94),Z7792,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u65 Z441 65),Z4744,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z6087,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u49 Z2598 49),Z7131,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3454⟩,⟨⟨(R u79 Z647 79),Z4920,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u38 Z1931 38),Z6599,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2803 u102 102),(R Z7259 u82 82),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4108 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),Z5356,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z2224 108),(R Z6889 u92 92),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3086,Z7611,Z3086,Z3086⟩⟩,⟨⟨(R u38 Z267 38),Z4492,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u26 Z1242 26),(R Z5767 u100 100),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7036,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z7850,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z496,Z4787,Z496,Z496⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6175 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2659,Z7162,Z2659,Z2659⟩,Z3506⟩,⟨⟨Z702,(R Z4981 u100 100),Z702,Z702⟩,⟨(R u104 Z2007 104),Z6711,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2859,Z7322,Z2859,Z2859⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4176 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1057,Z5405,Z1057,Z1057⟩,⟨Z2318,(R Z6911 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3126 63),(R Z7657 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4632,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1304 26),(R Z5843 u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2526 113),Z7072,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z544 79),(R Z4834 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1762 u100 100),Z6291,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2705 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3589⟩,⟨⟨Z719,Z5049,Z719,Z719⟩,⟨Z2109,Z6742,Z2109,Z2109⟩,⟨(R Z2907 u88 88),Z7460,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3847⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4304,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1088,(R Z5470 u100 100),Z1088,Z1088⟩,⟨(R u38 Z2350 38),(R Z6955 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3199 u30 30),Z7744,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z379 u40 40),Z4700,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R (R Z1392 u92 92) u95 95),Z6015,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u49 Z2544 49),Z7099,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3359⟩,⟨⟨(R u108 Z595 108),(R Z4890 u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1821,(R Z6455 u92 92),Z1821,Z1821⟩,⟨(R u38 Z2761 38),(R Z7225 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3651⟩,⟨⟨(R u79 Z748 79),Z5086,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2146,Z6792,Z2146,Z2146⟩,⟨(R u26 Z2981 26),(R Z7525 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3966,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z759 15),Z5100,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2157 u44 44),Z6808,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2997,(R Z7536 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u84 Z179 84),Z4320,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u94 Z1111 94),Z5492,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u38 Z2356 38),(R Z6972 u92 92),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3208,Z7758,Z3208,Z3208⟩⟩,⟨⟨(R u104 Z392 104),(R Z4716 u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1447,Z6032,Z1447,Z1447⟩,⟨(R u49 Z2549 49),Z7106,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3394⟩,⟨⟨(R u108 Z609 108),Z4901,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u38 Z1873 38),Z6535,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2775,(R (R Z7235 u82 82) u92 92),Z2775,Z2775⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5315,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2180,Z6862,Z2180,Z2180⟩,⟨(R u127 Z3049 127),Z7593,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4440,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5650,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2384,Z7012,Z2384,Z2384⟩,⟨Z3224,Z7807,Z3224,Z3224⟩⟩,⟨⟨(R u65 Z452 65),Z4752,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1536 94),Z6107,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2624 113),Z7137,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3463⟩,⟨⟨(R u79 Z659 79),Z4949,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1942 38),Z6627,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2815 63),(R Z7268 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4126,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R Z5378 u100 100) u112 112),(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨(R u108 Z2272 108),Z6897,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3097 u44 44),Z7629,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z285,Z4512,Z285,Z285⟩,⟨(R Z1285 u90 90),(R (R Z5779 u100 100) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2477 u44 44),(R Z7043 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z508 u90 90),(R Z4795 u112 112),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6203 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u20 20),Z7171,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3536⟩,⟨⟨(R u94 Z707 94),Z4995,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),Z6727,(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,⟨(R Z2882 u40 40),Z7394,(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4264,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1071,(R Z5414 u112 112),Z1071,Z1071⟩,⟨Z2330,(R Z6932 u88 88),Z2330,Z2330⟩,⟨(R u127 Z3152 127),(R Z7666 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4656,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,(R Z5863 u112 112),Z1343,Z1343⟩,⟨(R u113 Z2531 113),(R (R Z7083 u88 88) u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u79 Z556 79),Z4842,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1785,(R Z6363 u88 88),Z1785,Z1785⟩,⟨(R u113 Z2731 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3620⟩,⟨⟨(R u15 Z731 15),Z5054,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2122,(R Z6749 u82 82),Z2122,Z2122⟩,⟨(R u113 Z2943 113),(R Z7491 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3987,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),(R Z5128 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z2166 108),Z6817,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3008,(R Z7545 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z194,Z4348,Z194,Z194⟩,⟨Z1129,Z5507,Z1129,Z1129⟩,⟨Z2360,(R Z6979 u92 92),Z2360,Z2360⟩,⟨(R u94 Z3212 94),Z7767,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z406,Z4732,Z406,Z406⟩,⟨(R Z1471 u30 30),(R Z6047 u88 88),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2569 113),(R Z7112 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3432⟩,⟨⟨(R u15 Z620 15),Z4906,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1918 u102 102),Z6559,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2790,(R Z7249 u82 82),Z2790,Z2790⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4084 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z5324,Z917,Z917⟩,⟨Z2189,Z6879,Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z7599,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4456 u112 112),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1198,(R (R Z5668 u100 100) u112 112),Z1198,Z1198⟩,⟨(R (R Z2398 u102 102) u112 112),Z7023,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3235 63),Z7815,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4761,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z6135,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 Z2635 113),Z7146,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3491⟩,⟨⟨Z689,Z4954,Z689,Z689⟩,⟨(R (R u38 Z1950 38) u40 40),Z6667,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u127 Z2840 127),(R Z7281 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3758⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4132,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1023,(R Z5393 u112 112),Z1023,Z1023⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z6902 u82 82),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3108,(R Z7644 u92 92),Z3108,Z3108⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4576 u100 100) u112 112),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u26 Z1291 26),(R Z5786 u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u49 Z2510 49),(R Z7050 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3264⟩,⟨⟨Z512,Z4800,Z512,Z512⟩,⟨(R u38 Z1729 38),(R Z6227 u82 82),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u84 Z2680 84),(R Z7189 u82 82),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3559⟩,⟨⟨(R u94 Z711 94),(R Z5018 u100 100),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),Z6732,(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,⟨Z2886,(R Z7409 u88 88),Z2886,Z2886⟩,Z3813⟩⟩,⟨⟨⟨Z148,Z4288,Z148,Z148⟩,⟨Z1076,(R Z5433 u100 100),Z1076,Z1076⟩,⟨Z2342,Z6943,Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R Z7684 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z356,Z4672,Z356,Z356⟩,⟨Z1366,Z5959,Z1366,Z1366⟩,⟨(R u113 Z2535 113),(R Z7089 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3323⟩,⟨⟨Z586,(R (R Z4864 u100 100) u112 112),Z586,Z586⟩,⟨Z1789,(R Z6387 u88 88),Z1789,Z1789⟩,⟨(R u113 Z2739 113),(R (R Z7215 u82 82) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3639⟩,⟨⟨(R u15 Z739 15),Z5075,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2134,(R Z6756 u82 82),Z2134,Z2134⟩,⟨(R u113 Z2953 113),(R (R Z7503 u88 88) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4032,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z5154 u100 100),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2171,(R Z6826 u92 92),Z2171,Z2171⟩,⟨(R Z3015 u90 90),(R Z7564 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u1 Z213 1),Z4358,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1153,(R (R Z5613 u100 100) u112 112),Z1153,Z1153⟩,⟨Z2364,Z6997,Z2364,Z2364⟩,⟨(R u94 Z3216 94),Z7784,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u65 Z434 65),Z4738,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1481 94),Z6067,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2575 113),(R Z7117 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3437⟩,⟨⟨(R u15 Z634 15),(R Z4917 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1923,Z6579,Z1923,Z1923⟩,⟨(R Z2800 u102 102),(R Z7255 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4098,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z949 84),Z5349,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u108 Z2218 108),Z6886,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3068,Z7606,Z3068,Z3068⟩⟩,⟨⟨Z261,(R Z4476 u100 100),Z261,Z261⟩,⟨Z1235,Z5690,Z1235,Z1235⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7033,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),Z7839,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z481,Z4767,Z481,Z481⟩,⟨(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),Z6155,(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96)⟩,⟨Z2652,Z7151,Z2652,Z2652⟩,Z3498⟩,⟨⟨(R Z695 u30 30),Z4963,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z2002 u40 40),Z6699,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2849 127),(R Z7290 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4164,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1048,Z5400,Z1048,Z1048⟩,⟨Z2295,(R Z6907 u82 82),Z2295,Z2295⟩,⟨(R Z3119 u92 92),(R Z7650 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z300,(R Z4588 u100 100),Z300,Z300⟩,⟨(R u26 Z1298 26),Z5823,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2518 49),Z7067,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z531 15),Z4812,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6279,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u84 Z2691 84),(R Z7199 u82 82),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3574⟩,⟨⟨Z715,Z5040,Z715,Z715⟩,⟨Z2105,Z6738,Z2105,Z2105⟩,⟨(R u104 Z2897 104),(R Z7432 u92 92),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3830⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4301,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1082,Z5447,Z1082,Z1082⟩,⟨Z2347,(R (R Z6947 u88 88) u92 92),Z2347,Z2347⟩,⟨Z3177,Z7737,Z3177,Z3177⟩⟩,⟨⟨(R Z376 u40 40),Z4688,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5983 u92 92),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2540 113),(R Z7095 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3328⟩,⟨⟨(R Z590 u44 44),Z4886,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1813 u100 100),Z6411,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2750,(R Z7221 u82 82),Z2750,Z2750⟩,Z3645⟩,⟨⟨(R u79 Z744 79),Z5083,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2143,(R Z6763 u82 82),Z2143,Z2143⟩,⟨Z2965,(R (R Z7511 u88 88) u92 92),Z2965,Z2965⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4048,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5175,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z2176 108),Z6844,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3024 63),(R Z7577 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4366,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,(R Z5634 u112 112),Z1168,Z1168⟩,⟨(R u38 Z2368 38),Z7005,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3220,Z7793,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z446 65),(R Z4747 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z6091,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2610 49),Z7133,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3455⟩,⟨⟨(R u79 Z648 79),Z4939,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z1932 38),Z6607,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2804 u102 102),(R Z7261 u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4112,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R Z5359 u112 112),Z969,Z969⟩,⟨(R u108 Z2225 108),Z6891,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3092 u44 44),Z7619,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z268,Z4496,Z268,Z268⟩,⟨Z1261,(R (R Z5770 u100 100) u112 112),Z1261,Z1261⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7038 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),Z7851,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z498,(R Z4789 u100 100),Z498,Z498⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6179 u82 82) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2661,Z7167,Z2661,Z2661⟩,Z3517⟩,⟨⟨(R u94 Z703 94),Z4984,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 Z2009 104),Z6712,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2860,Z7331,Z2860,Z2860⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4180,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1059,(R Z5408 u112 112),Z1059,Z1059⟩,⟨Z2319,(R Z6913 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R Z7658 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4636 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1308 26),(R Z5847 u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2527 113),Z7079,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z545 79),Z4835,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1763 u102 102),Z6311,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2706 49),(R (R (R Z7203 u82 82) u88 88) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3591⟩,⟨⟨(R u15 Z726 15),Z5050,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2110,Z6744,Z2110,Z2110⟩,⟨Z2912,Z7467,Z2912,Z2912⟩,Z3854⟩⟩,⟨⟨⟨Z172,Z4306,Z172,Z172⟩,⟨Z1089,(R Z5471 u100 100),Z1089,Z1089⟩,⟨Z2351,(R Z6956 u88 88),Z2351,Z2351⟩,⟨(R Z3200 u30 30),Z7745,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z380,Z4704,Z380,Z380⟩,⟨(R u26 Z1397 26),Z6019,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2545 49),Z7101,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3372⟩,⟨⟨(R u108 Z600 108),(R Z4894 u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1822,(R Z6459 u92 92),Z1822,Z1822⟩,⟨(R u38 Z2767 38),(R Z7226 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3661⟩,⟨⟨(R u79 Z750 79),Z5087,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2153,(R Z6796 u88 88),Z2153,Z2153⟩,⟨(R u26 Z2984 26),(R Z7527 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26253 ok26253)
