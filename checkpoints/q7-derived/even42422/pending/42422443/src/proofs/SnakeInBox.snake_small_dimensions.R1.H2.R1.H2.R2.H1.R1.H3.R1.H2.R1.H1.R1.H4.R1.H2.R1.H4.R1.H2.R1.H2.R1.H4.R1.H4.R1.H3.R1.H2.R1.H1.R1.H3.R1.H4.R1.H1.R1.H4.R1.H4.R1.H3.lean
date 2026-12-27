import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s29681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212047581200) (lf 7748524324844804292664) (lf 57349)) (node (lf 30239724216359) (lf 783718697226534936) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 9150593986731289870426) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 891787497707962376) (lf 16980549845) (lf 16980549845))) (node (node (lf 756683911430455428) (lf 1008895937198424092) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288719377) (lf 819740898920677404) (lf 3288719377) (lf 3288719377)) (node (lf 138003407855819) (lf 945832893937762316) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975676) (lf 1044912086343516172) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1204243) (lf 981891933633462330) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 7896134297435675148328) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 108858027065382) (lf 1876069) (lf 1876069)) (node (lf 3522841) (lf 9002893894868871446548) (lf 3522841) (lf 3522841))) (node (node (lf 1286173) (lf 6862891436130552741904) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 1080963973643829302) (lf 47834058006599) (lf 47834058006599)) (node (lf 138554573144292) (lf 945860937725395004) (lf 138554573144292) (lf 138554573144292)) (node (lf 3195211) (lf 1044942872669356070) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335435) (lf 963877532305375248) (lf 7748524331441874059332) (lf 1335435)) (node (lf 31339370061861) (lf 1116988373152940056) (lf 31339370061861) (lf 31339370061861)) (node (lf 133605361344659) (lf 74773166325768) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 846751500763267080) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476885643) (lf 963877533915988008) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 1116978477548503068) (lf 12550824083) (lf 12550824083)) (node (lf 8389353501) (lf 882810540257738772) (lf 8389353501) (lf 8389353501)) (node (lf 2023615) (lf 7453286323483111211020) (lf 2023615) (lf 2023615))) (node (node (lf 1220629) (lf 954876383787122766) (lf 1220629) (lf 1220629)) (node (lf 4094124061) (lf 8265123222106065813544) (lf 4094124061) (lf 4094124061)) (node (lf 6912794663) (lf 882798991828877354) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 891806189405683748) (lf 3309863) (lf 3309863))) (node (node (lf 846763051944411276) (lf 9297915697060171284496) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575395639430) (lf 8855419042361449857082) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040714415) (lf 909835989198389318) (lf 16040714415) (lf 16040714415)) (node (lf 3539287) (lf 7748515309948968140842) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9463472261) (lf 102265520603160) (lf 9003056058540317540434) (lf 9463472261)) (node (lf 127555698237576) (lf 1080980466318344216) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327135043605) (lf 1004413776705437704) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249018101) (lf 7305757404690416893960) (lf 17249018101) (lf 17249018101))) (node (node (lf 702640716170477700) (lf 963865988708352046) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134153036562610) (lf 9298275991627431346204) (lf 134153036562610) (lf 134153036562610)) (node (lf 1843423) (lf 12818186276) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 8560181039900245147660) (lf 17249050849) (lf 17249050849))) (node (node (lf 5838675991) (lf 1008923977362178134) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 7822257252446690033710) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487591464) (lf 108858027065392) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424567) (lf 909830483788398628) (lf 3424567) (lf 3424567))) (node (node (lf 1564827) (lf 963849490866438160) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 1008923970718318664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 1044950569250971730) (lf 1990771) (lf 1990771)) (node (lf 3309929) (lf 1098979471933243440) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355835527) (lf 878294296783290396) (lf 13355835527) (lf 13355835527)) (node (lf 1548429) (lf 7600815248872875294748) (lf 1548429) (lf 1548429)) (node (lf 14430134423) (lf 765688908842614796) (lf 14430134423) (lf 14430134423)) (node (lf 16980598971) (lf 9003056017858387312648) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187857) (lf 963877534855512118) (lf 1187857) (lf 1187857)) (node (lf 1107989974287310998) (lf 9297978760649094119464) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 106994141370981130044981282) (lf 127556167467044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 882786895388868628) (lf 3326217) (lf 3326217))) (node (node (lf 10330428900450345582600) (lf 1117024662070427760) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 680003) (lf 9298113871936450363438) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 1044940128856637490) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 101158828245030) (lf 3195205) (lf 3195205))) (node (node (lf 794657) (lf 9150566924451595370512) (lf 794657) (lf 794657)) (node (lf 12322920488879339913230) (lf 8265123242996786741326) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867093) (lf 666607514862911496) (lf 68727597867093) (lf 68727597867093)) (node (lf 3449251) (lf 7748515314347014651954) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 878294295977984016) (lf 7305793462074738245692) (lf 155659)) (node (lf 88859811120682653817520134) (lf 954855485616750616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 63227757748243) (lf 9298240000213807661152) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147447) (lf 1098953083654012936) (lf 8121147447) (lf 8121147447))) (node (node (lf 92368641532038) (lf 1116999920441557020) (lf 92368641532038) (lf 92368641532038)) (node (lf 7583703081) (lf 9297978754052024352796) (lf 7583703081) (lf 7583703081)) (node (lf 1126021967331868874) (lf 1098955282677751820) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1007735) (lf 882782497342275596) (lf 1007735) (lf 1007735))) (node (node (lf 5570256915) (lf 1135014320964337722) (lf 5570256915) (lf 5570256915)) (node (lf 11585104750433446215706) (lf 9298086847040151207976) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7852564549) (lf 115461539381286) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 8560199058696801173524) (lf 3440927) (lf 3440927))) (node (node (lf 33537050976269) (lf 8855139796094808195088) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821735768226848834) (lf 9298113876334496874550) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960527) (lf 891820484734795844) (lf 7449960527) (lf 7449960527)) (node (lf 3440975) (lf 1044946171204288550) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7158066364012550996100) (lf 1080971122617221136) (lf 8560199085085080240196) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 1008906378532012056) (lf 57728185999397) (lf 57728185999397)) (node (lf 8929206032956583854226) (lf 105012487651336) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 113643749955258445950943288) (lf 945830694041813000) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1155085) (lf 1080971124227833896) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 8265096193911231774748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1024097) (lf 891794096455729172) (lf 1024097) (lf 1024097)) (node (lf 8658067577) (lf 7305739392490930634764) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182981046450943836164) (lf 1080977173353726030) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1423205656064114716) (lf 8855446054063609479208) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16040911047) (lf 945849386612178986) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 107756703318052) (lf 3244331) (lf 3244331))) (node (node (lf 778273) (lf 7822203192758487072784) (lf 778273) (lf 778273)) (node (lf 57729259986953) (lf 9298239979323086733370) (lf 57729259986953) (lf 57729259986953)) (node (lf 70926084153393) (lf 945864779774967878) (lf 70926084153393) (lf 70926084153393)) (node (lf 3375457) (lf 8560181056392919564330) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 117658683621400) (lf 13221601413) (lf 13221601413)) (node (lf 10994736881380318601250) (lf 1008926169741606936) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 134704470319253) (lf 1044909887320743944) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114361) (lf 7453367386077380771848) (lf 16712114361) (lf 16712114361))) (node (node (lf 3154239499) (lf 1008901984982138926) (lf 3154239499) (lf 3154239499)) (node (lf 134153036562580) (lf 7600842277067709333544) (lf 134153036562580) (lf 134153036562580)) (node (lf 1843297) (lf 105015708942372) (lf 1843297) (lf 1843297)) (node (lf 1157563659344281824) (lf 9002956940865608237068) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 14429642899) (lf 1135024766928781398) (lf 14429642899) (lf 14429642899)) (node (lf 8657543217) (lf 963865983540854830) (lf 8657543217) (lf 8657543217)) (node (lf 132506789388457) (lf 115461539381296) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391803) (lf 945863679390810148) (lf 3391803) (lf 3391803))) (node (node (lf 1564815) (lf 1116971880478736400) (lf 1564815) (lf 1564815)) (node (lf 981897982089117834) (lf 1135030259721961544) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7718199347) (lf 1099005860212703327) (lf 7718199347) (lf 7718199347)) (node (lf 3457393) (lf 891820483057057840) (lf 3457393) (lf 3457393)))) (node (node (node (lf 22541666164743) (lf 837759151358033948) (lf 22541666164743) (lf 22541666164743)) (node (lf 26941189349391) (lf 8264898035527627112476) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798001593970114710) (lf 860288693293219852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 7231790286609372577804) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035244958226898321416) (lf 1008913531129298998) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3825655833) (lf 8855274917277769089064) (lf 3825655833) (lf 3825655833)) (node (lf 1876163) (lf 105014769303590) (lf 1876163) (lf 1876163)) (node (lf 3440913) (lf 1098959680723877908) (lf 3440913) (lf 3440913))) (node (node (lf 6107127819) (lf 1135043458626453624) (lf 6107127819) (lf 6107127819)) (node (lf 1728707) (lf 8265123225404600696878) (lf 1728707) (lf 1728707)) (node (lf 1925291) (lf 882806688410271800) (lf 1925291) (lf 1925291)) (node (lf 3162439) (lf 111055640854566) (lf 3162439) (lf 3162439))) (node (node (lf 123156108116112) (lf 9298239956233342550032) (lf 123156108116112) (lf 123156108116112)) (node (lf 16040714439) (lf 9150666037728258162766) (lf 16040714439) (lf 16040714439)) (node (lf 13724936101522781798484) (lf 7231790284410349322248) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3219847) (lf 7748542335944778924082) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 878301992559493136) (lf 9002893916859104002108) (lf 1204357)) (node (lf 22542605918217) (lf 1116985074618007576) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020455122562727954) (lf 105013293342740) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 1044909887320277000) (lf 16712130803) (lf 16712130803))) (node (node (lf 5033271307) (lf 878297596123529256) (lf 5033271307) (lf 5033271307)) (node (lf 32439284424723) (lf 8855274910680699322396) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956382669815962) (lf 81370236108820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 7748398199865981878284) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 117660831105096) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109995) (lf 8855392010868080934952) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443580645) (lf 134153237332006) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 3221536804) (lf 3178789) (lf 3178789))) (node (node (lf 85835946946058649289785356) (lf 756683907067609104) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821735768159698950) (lf 8855446061760190873654) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194347) (lf 1004413780731969604) (lf 16175194347) (lf 16175194347)) (node (lf 3162451) (lf 1099005860212703270) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483101701) (lf 1135014318145765392) (lf 9003056050843736145988) (lf 2483101701)) (node (lf 57727649128457) (lf 1080966172666970136) (lf 57727649128457) (lf 57727649128457)) (node (lf 7852433491) (lf 828737104602660872) (lf 7852433491) (lf 7852433491)) (node (lf 13872528070710125199416) (lf 6936804508817045258248) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9887580933094851559428) (lf 1135014319756378152) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12685041813) (lf 8265123215508996046876) (lf 12685041813) (lf 12685041813)) (node (lf 696349) (lf 945860935041040404) (lf 696349) (lf 696349)) (node (lf 8658034801) (lf 7231970430594467725324) (lf 8658034801) (lf 8658034801))) (node (node (lf 14295408787) (lf 963886881576763476) (lf 14295408787) (lf 14295408787)) (node (lf 12685107357) (lf 9298239969427482083368) (lf 12685107357) (lf 12685107357)) (node (lf 66528037642313) (lf 105015306240048) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244337) (lf 134148203610148) (lf 3244337) (lf 3244337))) (node (node (lf 10551960966120767406094) (lf 9150368766067990708240) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1477237857281671176) (lf 981897974504865864) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1657395039200722992) (lf 945866985240674378) (lf 1657395039200722992) (lf 1657395039200722992)) (node (lf 3514795) (lf 882803388063301680) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 123158389325848) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 1135030259721961496) (lf 11745452171) (lf 11745452171)) (node (lf 134704470204565) (lf 666609717040283660) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712016057) (lf 7453376393276635529224) (lf 16712016057) (lf 16712016057))) (node (node (lf 9731956871) (lf 1116988376039227438) (lf 9731956871) (lf 9731956871)) (node (lf 65424633258007) (lf 8855220874082240544808) (lf 65424633258007) (lf 65424633258007)) (node (lf 17248821409) (lf 107758515421220) (lf 17248821409) (lf 17248821409)) (node (lf 3219847) (lf 909808493555646484) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 1135026963804553306) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441222253529727024) (lf 1116988373153153070) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 1080992019110461608) (lf 134153237332016) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375425) (lf 1044943972181000228) (lf 3375425) (lf 3375425))) (node (node (lf 2214830097) (lf 8265096187314162008080) (lf 2214830097) (lf 2214830097)) (node (lf 614469) (lf 7896161339924160348238) (lf 614469) (lf 614469)) (node (lf 16443662515) (lf 6789032397843495747592) (lf 16443662515) (lf 16443662515)) (node (lf 3178869) (lf 1098986069003108400) (lf 3178869) (lf 3178869)))) (node (node (node (lf 40133852274697) (lf 927831143905607708) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328842871013457934) (lf 6862972507520915324956) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16711950549) (lf 882782499154460684) (lf 16711950549) (lf 16711950549)) (node (lf 8389615733) (lf 9002677717688710758412) (lf 8389615733) (lf 8389615733))) (node (node (lf 79724190736521) (lf 1116999922186387510) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 954855485617012776) (lf 8120639529) (lf 8120639529)) (node (lf 1892547) (lf 105015708942374) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 9002839851673342902292) (lf 3178773) (lf 3178773))) (node (node (lf 12550643867) (lf 837748699420622864) (lf 12550643867) (lf 12550643867)) (node (lf 4899512325) (lf 9298239972726016966702) (lf 4899512325) (lf 4899512325)) (node (lf 16846250155) (lf 945860937456959544) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 846777889042399270) (lf 3293511) (lf 3293511))) (node (node (lf 417827) (lf 837755296490422296) (lf 417827) (lf 417827)) (node (lf 15101190289) (lf 9298140914424935563348) (lf 15101190289) (lf 15101190289)) (node (lf 139104664576213) (lf 8559955857719852957704) (lf 139104664576213) (lf 139104664576213)) (node (lf 3383707) (lf 7453331383668640809016) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 927848735286345744) (lf 9002920938456868274236) (lf 1204359)) (node (lf 57727649128487) (lf 927837185984806936) (lf 57727649128487) (lf 57727649128487)) (node (lf 118211795902611) (lf 630578720997998600) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880279) (lf 7453250292487068925960) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476770955) (lf 878304193193394216) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357025861650) (lf 963856087936204828) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 745557) (lf 860285395295158292) (lf 745557) (lf 745557)) (node (lf 2056439) (lf 909804095509233676) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 131952334995528) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 8265105207707556298792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547845) (lf 93464864096298) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 111055640772644) (lf 3309861) (lf 3309861))) (node (node (lf 6936696433977169445004) (lf 8043537100045640073232) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023044231) (lf 9298276005921082507318) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943823) (lf 1044942872669577284) (lf 16040943823) (lf 16040943823)) (node (lf 3342675) (lf 7231952432688632627242) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630618117) (lf 107213658325016) (lf 9002956972751445442630) (lf 4630618117)) (node (lf 15570763945) (lf 131948912115736) (lf 15570763945) (lf 15570763945)) (node (lf 64327135158293) (lf 1004410478170505224) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130793) (lf 7748461248061741924360) (lf 16712130793) (lf 16712130793))) (node (node (lf 86321394720901) (lf 107214061240366) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443220153) (lf 9150593952646429409308) (lf 16443220153) (lf 16443220153)) (node (lf 794719) (lf 1098983322371915796) (lf 794719) (lf 794719)) (node (lf 1056881) (lf 7305793435686459179020) (lf 1056881) (lf 1056881))) (node (node (lf 14295408773) (lf 1080980471888609364) (lf 14295408773) (lf 14295408773)) (node (lf 2072765) (lf 7822239238048180518958) (lf 2072765) (lf 2072765)) (node (lf 108807751488355205487820872) (lf 107764957872176) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277107) (lf 882806686598234148) (lf 3277107) (lf 3277107))) (node (node (lf 1564833) (lf 8855256889685120040976) (lf 1564833) (lf 1564833)) (node (lf 7181393995) (lf 1008922871206674504) (lf 7181393995) (lf 7181393995)) (node (lf 1974511) (lf 1044957722653294666) (lf 1974511) (lf 1974511)) (node (lf 3260771) (lf 882806686598234160) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4765048839) (lf 136352529055768) (lf 4765048839) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 6420223628153316507676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248672278) (lf 105012756004876) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255266907) (lf 8560199052099731406856) (lf 8255266907) (lf 8255266907))) (node (node (lf 13892706443) (lf 837769597188259894) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 7896026211044618059816) (lf 135802102669491) (lf 135802102669491)) (node (lf 827459) (lf 111063492804644) (lf 827459) (lf 827459)) (node (lf 3350935) (lf 1098959680723795988) (lf 3350935) (lf 3350935))) (node (node (lf 10330320810210796666888) (lf 1117015863829921888) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1597507) (lf 7896161322331974303790) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 882810542271004722) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 1098993765584617508) (lf 3506497) (lf 3506497))) (node (node (lf 270361) (lf 8265105194513416765456) (lf 270361) (lf 270361)) (node (lf 1695823) (lf 9150539936938691559502) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 7748263089678137262088) (lf 16846315699) (lf 16846315699)) (node (lf 3342709) (lf 945866977925742640) (lf 3342709) (lf 3342709)))) (node (node (node (lf 79791760605864921497911300) (lf 963859940924637212) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071961176664260750) (lf 8264925057125391384604) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16644833494) (lf 909832137485139980) (lf 16644833494) (lf 16644833494)) (node (lf 16980598973) (lf 846753699786424332) (lf 16980598973) (lf 16980598973))) (node (node (lf 9731940489) (lf 927848738104918074) (lf 9731940489) (lf 9731940489)) (node (lf 16711622839) (lf 1080956277062434856) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 107764957872166) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 8560136008302017871892) (lf 3375385) (lf 3375385))) (node (node (lf 12550627467) (lf 1080943082922508304) (lf 12550627467) (lf 12550627467)) (node (lf 125357547602052) (lf 9297996782744185028662) (lf 125357547602052) (lf 125357547602052)) (node (lf 2072811) (lf 882810542942093372) (lf 2072811) (lf 2072811)) (node (lf 3457353) (lf 882808885621522470) (lf 3457353) (lf 3457353))) (node (node (lf 1315106069458231330) (lf 981870486713761816) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 15034073232) (lf 9298276022413756923988) (lf 15034073232) (lf 15034073232)) (node (lf 16980582645) (lf 74770012209160) (lf 16980582645) (lf 16980582645)) (node (lf 13086818339) (lf 7748515317645549535288) (lf 13086818339) (lf 13086818339)))))) (node (node (node (node (node (lf 155653) (lf 734172510832263184) (lf 8560181064089500958776) (lf 155653)) (node (lf 88858040197222780681601030) (lf 819747494782369816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50033618231379) (lf 9298167939321234718810) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513108) (lf 909801896485879816) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 79174032212100) (lf 1008913529384468508) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583703087) (lf 7822239228152575868956) (lf 7583703087) (lf 7583703087)) (node (lf 120410684874907) (lf 1044940126306500620) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 1098955282677268492) (lf 1056887) (lf 1056887))) (node (node (lf 1812111379) (lf 1116994973108994106) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 8043708250025619996712) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852597349) (lf 122608834625574) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 8560181044298291658772) (lf 3391773) (lf 3391773))) (node (node (lf 15944730714125) (lf 702640711539064848) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687899719) (lf 1116992771199664182) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 1044940129527726140) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 1098986069003108390) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597579) (lf 981891930814890000) (lf 8560181070686570725444) (lf 1597579)) (node (lf 26940786647049) (lf 1135002771930857496) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929206034056162730178) (lf 105012487569416) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9150697582724241866934) (lf 882780298319101960) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624369291) (lf 1008898686447255592) (lf 13624369291) (lf 13624369291)) (node (lf 16308986035) (lf 1134992876326420508) (lf 16308986035) (lf 16308986035)) (node (lf 794709) (lf 882786897200971796) (lf 794709) (lf 794709)) (node (lf 1958111) (lf 9002812825677532119052) (lf 1958111) (lf 1958111))) (node (node (lf 46731190542357) (lf 963883583041880142) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107771) (lf 8855419032465845207080) (lf 8389107771) (lf 8389107771)) (node (lf 16040927463) (lf 1004410480452206634) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 97859890708516) (lf 3326247) (lf 3326247))) (node (node (lf 846764701413179532) (lf 6715398548333900709904) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8486466157489704943750) (lf 8855446063959214129210) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 909835982755938374) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293533) (lf 8560172049193664806954) (lf 3293533) (lf 3293533)))) (node (node (node (lf 10000343173) (lf 13086818328) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1117009263874179096) (lf 1400875) (lf 1400875)) (node (lf 14295916741) (lf 945860934235734024) (lf 14295916741) (lf 14295916741)) (node (lf 141303956283577) (lf 8560136001704948105224) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1171471) (lf 963877534318641198) (lf 1171471) (lf 1171471)) (node (lf 1098981675520901268) (lf 6715398561528040243240) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1827035) (lf 6375735332) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 8560199054298754662412) (lf 17249018097) (lf 17249018097))) (node (node (lf 5838659591) (lf 1080981571400237142) (lf 5838659591) (lf 5838659591)) (node (lf 1564847) (lf 8855274920576303972398) (lf 1564847) (lf 1564847)) (node (lf 108807751488355205353373736) (lf 111063492804656) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506487) (lf 1044938474622779428) (lf 3506487) (lf 3506487))) (node (node (lf 1826971) (lf 981863889644355600) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 1080981565829988424) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 1098993770618060882) (lf 7852679251) (lf 7852679251)) (node (lf 3285391) (lf 882808885621522480) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 783715955829489692) (lf 13355901063) (lf 13355901063)) (node (lf 12617859212) (lf 7822176177757792567324) (lf 12617859212) (lf 12617859212)) (node (lf 16577650887) (lf 105012756086796) (lf 16577650887) (lf 16577650887)) (node (lf 16846315739) (lf 666609713080860684) (lf 16846315739) (lf 16846315739))) (node (node (lf 26939175854089) (lf 981884785264377910) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989974220161174) (lf 7822257249148155150376) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892581) (lf 127550328922148) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 891794094777827348) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 1135039058432458864) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 8265105211006091182126) (lf 1614019) (lf 1614019)) (node (lf 1958123) (lf 1044932977064927282) (lf 1958123) (lf 1958123)) (node (lf 3260741) (lf 103358119936038) (lf 3260741) (lf 3260741))) (node (node (lf 10805813393) (lf 9298140877041540218896) (lf 10805813393) (lf 10805813393)) (node (lf 13893198023) (lf 8855419053356566134862) (lf 13893198023) (lf 13893198023)) (node (lf 13724936103172250681444) (lf 6567707497755597504520) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3506553) (lf 8560172053591711318066) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 783715955024183312) (lf 7453367414664683094076) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 981877083783626776) (lf 1384489) (lf 1384489)) (node (lf 102158438020456222141603906) (lf 9298276029010826690656) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896983) (lf 74770012225544) (lf 7986896983) (lf 7986896983))) (node (node (lf 92368641532036) (lf 1134996726765027356) (lf 92368641532036) (lf 92368641532036)) (node (lf 7583703057) (lf 837755297430192156) (lf 7583703057) (lf 7583703057)) (node (lf 999919527894007962) (lf 105013292859412) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 974959) (lf 909804095509151756) (lf 974959) (lf 974959))) (node (node (lf 5570453523) (lf 113262784528456) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 7896161319033439420456) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564517) (lf 122609640030246) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 9002920916466635718676) (lf 3473695) (lf 3473695))) (node (node (lf 1946329101) (lf 6420223621556246741008) (lf 1946329101) (lf 1946329101)) (node (lf 98530627489893313900199942) (lf 8043744286519220420662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960495) (lf 1004411581708681284) (lf 7449960495) (lf 7449960495)) (node (lf 3457359) (lf 1098989367538040870) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1089541) (lf 1116982327450206224) (lf 9002920942854914785348) (lf 1089541)) (node (lf 57727112224777) (lf 1080963973643681816) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056095482002) (lf 74773166424072) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 1044909887320358920) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1140957195) (lf 1116985077504344104) (lf 1140957195) (lf 1140957195)) (node (lf 12685090995) (lf 8855392004271011168284) (lf 12685090995) (lf 12685090995)) (node (lf 794653) (lf 909832138022010900) (lf 794653) (lf 794653)) (node (lf 8658067569) (lf 7453313345080875483148) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182981046451145187332) (lf 1117005970372755534) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1548475) (lf 9150593959243499175976) (lf 1548475) (lf 1548475)) (node (lf 16577781959) (lf 1044940128319766570) (lf 16577781959) (lf 16577781959)) (node (lf 3260715) (lf 108856349163556) (lf 3260715) (lf 3260715))) (node (node (lf 221199) (lf 7895990169053459496976) (lf 221199) (lf 221199)) (node (lf 57729259970569) (lf 9298276008120105762874) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657395039200723048) (lf 1044943972181205062) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3440993) (lf 8560199070791429079082) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 117660831105048) (lf 13221666949) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 1135026961187029016) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443416773) (lf 1098983321566609416) (lf 16443416773) (lf 16443416773)) (node (lf 17249018089) (lf 7748515291257270468616) (lf 17249018089) (lf 17249018089))) (node (node (lf 3154239495) (lf 1008913530592428078) (lf 3154239495) (lf 3154239495)) (node (lf 1499191) (lf 7822203205952626606120) (lf 1499191) (lf 1499191)) (node (lf 1585337444088922144) (lf 101161445556260) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3162371) (lf 9003056020057410568204) (lf 3162371) (lf 3162371))) (node (node (lf 12282159239) (lf 1008926176385433690) (lf 12282159239) (lf 12282159239)) (node (lf 3825606689) (lf 981880382318772270) (lf 3825606689) (lf 3825606689)) (node (lf 136904835899561) (lf 115455096930352) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506491) (lf 1044942872669356068) (lf 3506491) (lf 3506491))) (node (node (lf 1826959) (lf 1134986279256653840) (lf 1826959) (lf 1826959)) (node (lf 1053955576127045770) (lf 1117024657037197384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 5460866824533992112136) (lf 16577896691) (lf 16577896691)) (node (lf 3482023) (lf 909834881834975280) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541666164741) (lf 878304192388087836) (lf 22541666164741) (lf 22541666164741)) (node (lf 26941189316623) (lf 8855193845887406506012) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101255893) (lf 828739303625916428) (lf 15101255893) (lf 15101255893)) (node (lf 16846119099) (lf 7453151215494289850380) (lf 16846119099) (lf 16846119099))) (node (node (lf 10035244966473436872716) (lf 1080963977066709046) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 8120639543) (lf 9150422822457658785832) (lf 8120639543) (lf 8120639543)) (node (lf 1876131) (lf 12818186278) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 7231952420594004721684) (lf 3457297) (lf 3457297))) (node (node (lf 6107389979) (lf 702640708586242064) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 8855446057362144362542) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 891817741928415288) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 127550328537126) (lf 3211591) (lf 3211591))) (node (node (lf 303139) (lf 9298275985030361579536) (lf 303139) (lf 303139)) (node (lf 13893165199) (lf 8855401042256591503444) (lf 13893165199) (lf 13893165199)) (node (lf 13724936103172250566740) (lf 7305577260705321746440) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3391869) (lf 9002920932959310135346) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335429) (lf 837759150552727568) (lf 8560181066288524214332) (lf 1335429)) (node (lf 57727112241189) (lf 1134999473395925016) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222074355730) (lf 12818571312) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 1098953083654029320) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033517067) (lf 819747502097350696) (lf 5033517067) (lf 5033517067)) (node (lf 11289668611578869858322) (lf 9150422815860589019164) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 794715) (lf 860280997248581652) (lf 794715) (lf 794715)) (node (lf 2105591) (lf 828739301008605196) (lf 2105591) (lf 2105591))) (node (node (lf 14161191059) (lf 119859854393416) (lf 14161191059) (lf 14161191059)) (node (lf 138001260044443) (lf 9150539916047970631720) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241477) (lf 134148203995174) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 101158828163108) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 7600815242275805528080) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023109831) (lf 9150593966940080570422) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 945863686705791044) (lf 16175194343) (lf 16175194343)) (node (lf 3195219) (lf 846770192460939306) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4630585349) (lf 89620666875928) (lf 7748542346939895201862) (lf 4630585349)) (node (lf 57728185999369) (lf 1135009369000722456) (lf 57728185999369) (lf 57728185999369)) (node (lf 5704933397) (lf 860290892048072712) (lf 5704933397) (lf 5704933397)) (node (lf 136905775554793) (lf 7231952413996934955016) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86321394720907) (lf 878301994572759086) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443220147) (lf 8855419025868775440412) (lf 16443220147) (lf 16443220147)) (node (lf 8389304349) (lf 945837291984273428) (lf 8389304349) (lf 8389304349)) (node (lf 8658034785) (lf 7748479264659274694668) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537312389) (lf 981901280086278228) (lf 10537312389) (lf 10537312389)) (node (lf 16980091067) (lf 9298275998224501112872) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642281) (lf 105015708942384) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 882803388063301668) (lf 3162419) (lf 3162419))) (node (node (lf 1319067) (lf 9297942718657935556624) (lf 1319067) (lf 1319067)) (node (lf 6107553867) (lf 1008919572671742024) (lf 6107553867) (lf 6107553867)) (node (lf 13577380161132323209264) (lf 945866978798223434) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3539297) (lf 1044932977064558640) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4764803079) (lf 131952334995480) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 1117024657037197336) (lf 15772016811) (lf 15772016811)) (node (lf 1098995421161226388) (lf 1004384090159480844) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445854497302812360888) (lf 7748524298456525225992) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11745239183) (lf 1116999921649516590) (lf 11745239183) (lf 11745239183)) (node (lf 11437512781245968695318) (lf 9150368779262130241576) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 843877) (lf 122608700391460) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 1098959680723779604) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 1135026965952036954) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441222253529727008) (lf 1135002771931070510) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1117020816129425576) (lf 134148203995184) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408193) (lf 945866977925742628) (lf 3408193) (lf 3408193))) (node (node (lf 270365) (lf 8855391997673941401616) (lf 270365) (lf 270365)) (node (lf 5033730061) (lf 8043735292514105196622) (lf 5033730061) (lf 5033730061)) (node (lf 16577880275) (lf 7231754255613330292744) (lf 16577880275) (lf 16577880275)) (node (lf 3195253) (lf 945864778902454320) (lf 3195253) (lf 3195253)))) (node (node (node (lf 40134926016521) (lf 927848736091652124) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328842871013425166) (lf 783712101901647900) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 136354475983060) (lf 1004410478438940684) (lf 136354475983060) (lf 136354475983060)) (node (lf 8389566525) (lf 76968364376076) (lf 8389566525) (lf 8389566525))) (node (node (lf 9731956877) (lf 1135007172595253302) (lf 9731956877) (lf 9731956877)) (node (lf 8120639513) (lf 963862685005971496) (lf 8120639513) (lf 8120639513)) (node (lf 1892515) (lf 122607894986790) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 7231970434992514236436) (lf 3277077) (lf 3277077))) (node (node (lf 14698127515) (lf 79169669234704) (lf 14698127515) (lf 14698127515)) (node (lf 97926681115941660810297348) (lf 9298276001523035996206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772246187) (lf 1044940129259290680) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 882806686598234150) (lf 3342663) (lf 3342663))) (node (node (lf 1400995) (lf 85766739034136) (lf 1400995) (lf 1400995)) (node (lf 16174932113) (lf 8855446078252865290324) (lf 16174932113) (lf 16174932113)) (node (lf 16980549875) (lf 9002677715489687502856) (lf 16980549875) (lf 16980549875)) (node (lf 3441023) (lf 8560136028093227171896) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335431) (lf 954852740864573456) (lf 8560235109484052758588) (lf 1335431)) (node (lf 31338833174537) (lf 954858784151683096) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361361107) (lf 860268901815189512) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880247) (lf 8560054936911655288840) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624254603) (lf 107213658587176) (lf 13624254603) (lf 13624254603)) (node (lf 12550856883) (lf 981870486714122268) (lf 12550856883) (lf 12550856883)) (node (lf 8389353557) (lf 801722103908155412) (lf 8389353557) (lf 8389353557)) (node (lf 2056431) (lf 945832893065068556) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 131954482479176) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 8855401018067335692328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 860285396771553322) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 115454224154660) (lf 3326245) (lf 3326245))) (node (node (lf 720662262378037388) (lf 8264898028930557345808) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035945575865442498) (lf 1135009369000837178) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943791) (lf 1044957722250641476) (lf 16040943791) (lf 16040943791)) (node (lf 3359063) (lf 7453313361573549899818) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483200005) (lf 95668450738200) (lf 9003056051943247773766) (lf 2483200005)) (node (lf 15570641032) (lf 136347495497752) (lf 15570641032) (lf 15570641032)) (node (lf 7852433477) (lf 891787499385962504) (lf 7852433477) (lf 7852433477)) (node (lf 136905775456441) (lf 8560117987306438590472) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731940485) (lf 927848737299611694) (lf 9731940485) (lf 9731940485)) (node (lf 16443187349) (lf 9298167905236374257692) (lf 16443187349) (lf 16443187349)) (node (lf 778331) (lf 12818104356) (lf 778331) (lf 778331)) (node (lf 1056865) (lf 7453367388276404027404) (lf 1056865) (lf 1056865))) (node (node (lf 954848892909928580) (lf 1117009268907638868) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091037) (lf 8264961095818015064110) (lf 16980091037) (lf 16980091037)) (node (lf 108807751488355205487820840) (lf 107758515421232) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309875) (lf 891813885987192868) (lf 3309875) (lf 3309875))) (node (node (lf 1826977) (lf 837748700360425488) (lf 1826977) (lf 1826977)) (node (lf 6107521035) (lf 1080980466318344264) (lf 6107521035) (lf 6107521035)) (node (lf 17248952553) (lf 1098989372571549770) (lf 17248952553) (lf 17248952553)) (node (lf 3342691) (lf 891813885987192880) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9597689991) (lf 138549404860440) (lf 9597689991) (lf 9597689991)) (node (lf 12684976269) (lf 6715371533333206204444) (lf 12684976269) (lf 12684976269)) (node (lf 12618104422856248573974) (lf 76972189597708) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599027) (lf 9002920909869565952008) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222791) (lf 107214598111286) (lf 11745222791) (lf 11745222791)) (node (lf 855785096552530070) (lf 8264961092519480180776) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 876647) (lf 111057050353700) (lf 876647) (lf 876647)) (node (lf 3482023) (lf 6936741465019331723284) (lf 3482023) (lf 3482023))) (node (node (lf 10330428900450345598996) (lf 1117015865977405536) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 565315) (lf 8265096203806836424750) (lf 565315) (lf 565315)) (node (lf 7449960523) (lf 882803389875388466) (lf 7449960523) (lf 7449960523)) (node (lf 3522881) (lf 1099005860212703268) (lf 3522881) (lf 3522881))) (node (node (lf 6509830169) (lf 8855401004873196158992) (lf 6509830169) (lf 6509830169)) (node (lf 61028197523471) (lf 9298113889528636407886) (lf 61028197523471) (lf 61028197523471)) (node (lf 16309182643) (lf 8559919828922833928200) (lf 16309182643) (lf 16309182643)) (node (lf 3252619) (lf 1098993765584617520) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605869319544422404) (lf 963877533110681628) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130854635823246) (lf 8855220867485170778140) (lf 130854635823246) (lf 130854635823246)) (node (lf 16644833492) (lf 909804096918732812) (lf 16644833492) (lf 16644833492)) (node (lf 17249050869) (lf 882782497342259212) (lf 17249050869) (lf 17249050869))) (node (node (lf 10805715085) (lf 954865386523361338) (lf 10805715085) (lf 10805715085)) (node (lf 16711622825) (lf 1116985074618269736) (lf 16711622825) (lf 16711622825)) (node (lf 1990851) (lf 107758515421222) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 7305793440084505690132) (lf 3424537) (lf 3424537))) (node (node (lf 14698111115) (lf 6198808649475800924176) (lf 14698111115) (lf 14698111115)) (node (lf 1026937276495052932) (lf 954863182198407222) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1974501) (lf 882808887433527356) (lf 1974501) (lf 1974501)) (node (lf 3490121) (lf 1044938474622779430) (lf 3490121) (lf 3490121))) (node (node (lf 10773348921001831055364) (lf 1008892084880637976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16107815056) (lf 8265123247394833252438) (lf 16107815056) (lf 16107815056)) (node (lf 16712114405) (lf 828737101985251336) (lf 16712114405) (lf 16712114405)) (node (lf 123158389325859) (lf 8560172056890246201400) (lf 123158389325859) (lf 123158389325859)))))) (node (node (node (node (node (lf 286725) (lf 878287698908119056) (lf 9002902921859335503928) (lf 286725)) (node (lf 88859811120685952419553314) (lf 837761893560287256) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 63228026216531) (lf 9298276025712291807322) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 945830694041714696) (lf 2023543) (lf 2023543))) (node (node (lf 756683911430455428) (lf 1080971123422527516) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695688721) (lf 8264961085922410414108) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003407855771) (lf 1044912086343999500) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056879) (lf 76969035481100) (lf 1056879) (lf 1056879))) (node (node (lf 3422724115) (lf 1116999922454822970) (lf 3422724115) (lf 3422724115)) (node (lf 11584825526706189451290) (lf 8265069178910537269288) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 7047258181) (lf 111063492804646) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 9002902902068126203924) (lf 3490077) (lf 3490077))) (node (node (lf 4093878299) (lf 7600761199080276983824) (lf 4093878299) (lf 4093878299)) (node (lf 47833655336967) (lf 8855392018564662329398) (lf 47833655336967) (lf 47833655336967)) (node (lf 7584211023) (lf 1098983325056270396) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 1044943972181000230) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 1008913528579162128) (lf 9002902928456405270596) (lf 1335443)) (node (lf 57727649128485) (lf 100060390408216) (lf 57727649128485) (lf 57727649128485)) (node (lf 8043744303020015894674) (lf 122604673613832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 891787497708060680) (lf 2039929) (lf 2039929))) (node (node (lf 13624500363) (lf 1008913530189774888) (lf 13624500363) (lf 13624500363)) (node (lf 16308920467) (lf 8855364982673246896156) (lf 16308920467) (lf 16308920467)) (node (lf 8389402709) (lf 1004410478975811604) (lf 8389402709) (lf 8389402709)) (node (lf 1958079) (lf 6936804511016068513804) (lf 1958079) (lf 1958079))) (node (node (lf 10182981046451145187346) (lf 981897981551394894) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 68723570860061) (lf 9150566937645734903848) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 891817740988891178) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 101158828245028) (lf 3162411) (lf 3162411))) (node (node (lf 270359) (lf 6862972500923845558288) (lf 270359) (lf 270359)) (node (lf 57729259987013) (lf 9298167921729048674362) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974385) (lf 1004413780866187334) (lf 1974385) (lf 1974385)) (node (lf 3342685) (lf 9002893906963499352106) (lf 3342685) (lf 3342685)))) (node (node (node (lf 13221568645) (lf 113262784528408) (lf 13221568645) (lf 13221568645)) (node (lf 32438747488267) (lf 1135023662652096536) (lf 32438747488267) (lf 32438747488267)) (node (lf 16443416787) (lf 945830694914506760) (lf 16443416787) (lf 16443416787)) (node (lf 16712114409) (lf 9002857859474782650376) (lf 16712114409) (lf 16712114409))) (node (node (lf 3154255887) (lf 981880387217866798) (lf 3154255887) (lf 3154255887)) (node (lf 134152768077972) (lf 6862972514117985091624) (lf 134152768077972) (lf 134152768077972)) (node (lf 1827031) (lf 105015306240036) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 9002920912068589207564) (lf 17249018081) (lf 17249018081))) (node (node (lf 5838921751) (lf 1117010368419266646) (lf 5838921751) (lf 5838921751)) (node (lf 4094107697) (lf 9150422825756193669166) (lf 4094107697) (lf 4094107697)) (node (lf 132506789404841) (lf 111057050353712) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277113) (lf 891820483057057828) (lf 3277113) (lf 3277113))) (node (node (lf 1237135) (lf 1008885487811231760) (lf 1237135) (lf 1237135)) (node (lf 120410416439435) (lf 1008926169741606984) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679219) (lf 1098993765584724050) (lf 7852679219) (lf 7852679219)) (node (lf 3375473) (lf 909830483788398640) (lf 3375473) (lf 3375473)))) (node (node (node (lf 891795199122014343) (lf 819744752848519196) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 1433647) (lf 7895963154052764991516) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 76972189679628) (lf 14430036119) (lf 14430036119)) (node (lf 16846315707) (lf 666609713886167052) (lf 16846315707) (lf 16846315707))) (node (node (lf 26939175837705) (lf 981891933365026870) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 7896044225443127574568) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 134153237332004) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 945837291111579668) (lf 3293453) (lf 3293453))) (node (node (lf 3959660571) (lf 1135039060579942512) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 8855401021365870575662) (lf 1630403) (lf 1630403)) (node (lf 2056427) (lf 860290895269298232) (lf 2056427) (lf 2056427)) (node (lf 3293509) (lf 107756703318054) (lf 3293509) (lf 3293509))) (node (node (lf 15100813469) (lf 8855446040869469945872) (lf 15100813469) (lf 15100813469)) (node (lf 16040714443) (lf 9150566958536455831630) (lf 16040714443) (lf 16040714443)) (node (lf 13724936103172250681428) (lf 6789068426640514777096) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3539321) (lf 9002893911361545863218) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 878297594512916496) (lf 7748515319844572790844) (lf 1106053)) (node (lf 26940786663461) (lf 1008898681950502936) (lf 26940786663461) (lf 26940786663461)) (node (lf 102157552558725185994768402) (lf 9298276037806919712880) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986798679) (lf 828737101985267720) (lf 7986798679) (lf 7986798679))) (node (node (lf 1138699) (lf 1135014318951071772) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795094032) (lf 7822257242551085383708) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1126021967331868826) (lf 81370236092436) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 909407) (lf 945832893064986636) (lf 909407) (lf 909407))) (node (node (lf 10134659219) (lf 116559171977288) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393259) (lf 8043735271623384268840) (lf 138001394393259) (lf 138001394393259)) (node (lf 6778560549) (lf 127556167467046) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 9002956945263654748180) (lf 3490079) (lf 3490079))) (node (node (lf 4093878293) (lf 6715371526736136437776) (lf 4093878293) (lf 4093878293)) (node (lf 98531217785703672605851654) (lf 8855401025763917086774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927727) (lf 909834889686761540) (lf 7449927727) (lf 7449927727)) (node (lf 3490127) (lf 1044950569250865190) (lf 3490127) (lf 3490127)))) (node (node (node (lf 872488965) (lf 1116999919636250640) (lf 8560235113882099269700) (lf 872488965)) (node (lf 31339370061833) (lf 1116992771199516696) (lf 31339370061833) (lf 31339370061833)) (node (lf 1744981) (lf 801715506838388744) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164280) (lf 1098953083654111240) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1946263563) (lf 1116985074618228776) (lf 1946263563) (lf 1946263563)) (node (lf 12416606357) (lf 9150539909450900865052) (lf 12416606357) (lf 12416606357)) (node (lf 8389402653) (lf 909808494965243924) (lf 8389402653) (lf 8389402653)) (node (lf 8658067553) (lf 7748461250260765179916) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537312403) (lf 1135020366734786638) (lf 10537312403) (lf 10537312403)) (node (lf 12685107357) (lf 9298167911833444024360) (lf 12685107357) (lf 12685107357)) (node (lf 1108016365787996358) (lf 1098983323848310826) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3359023) (lf 111055640854564) (lf 3359023) (lf 3359023))) (node (node (lf 188431) (lf 8264925050528321617936) (lf 188431) (lf 188431)) (node (lf 1477220814650114056) (lf 954876376337989704) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 13577380161132323209264) (lf 1098987173548294214) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3473761) (lf 9002920928561263624234) (lf 3473761) (lf 3473761)))) (node (node (node (lf 882786900221427845) (lf 119859854393368) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10994736881380117200906) (lf 1080987063388209176) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14295802005) (lf 1098953083654496264) (lf 14295802005) (lf 14295802005)) (node (lf 141303956185273) (lf 8560172030501967134728) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5301985295) (lf 1080959579020197934) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 7895990182247599030312) (lf 31339772796967) (lf 31339772796967)) (node (lf 2105569) (lf 105015977410596) (lf 2105569) (lf 2105569)) (node (lf 3187075) (lf 81367081975828) (lf 3187075) (lf 3187075))) (node (node (lf 14429642887) (lf 1080983770423492698) (lf 14429642887) (lf 14429642887)) (node (lf 8657510449) (lf 1008901980485648430) (lf 8657510449) (lf 8657510449)) (node (lf 136905372803241) (lf 127556167467056) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277117) (lf 1098986069003108388) (lf 3277117) (lf 3277117))) (node (node (lf 8191210140627507527822) (lf 9298086833846011674640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173196812426) (lf 1135039055815114824) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846332147) (lf 630578717038575624) (lf 16846332147) (lf 16846332147)) (node (lf 3506545) (lf 945863679390810160) (lf 3506545) (lf 3506545)))) (node (node (node (lf 40133852209157) (lf 89620667236380) (lf 40133852209157) (lf 40133852209157)) (node (lf 25841409253391) (lf 9150341751067296202780) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711868629) (lf 860290892316508172) (lf 16711868629) (lf 16711868629)) (node (lf 9298289549712696230074) (lf 7748299120674179547148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10035244966473436872712) (lf 1080971125167358006) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 66524279136281) (lf 9297996775047603634216) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 105015306240038) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 7305739396888977145876) (lf 3490065) (lf 3490065))) (node (node (lf 10537361555) (lf 756683904919994384) (lf 10537361555) (lf 10537361555)) (node (lf 5704851525) (lf 9150593962542034059310) (lf 5704851525) (lf 5704851525)) (node (lf 16040943787) (lf 891813887665029176) (lf 16040943787) (lf 16040943787)) (node (lf 3227975) (lf 134148203610150) (lf 3227975) (lf 3227975))) (node (node (lf 319523) (lf 756690501989793816) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 8265123246295321624660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 7453151213295266594824) (lf 139104933028083) (lf 139104933028083)) (node (lf 3416479) (lf 9003056040948131495986) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 878304191582781456) (lf 9002902924058358759484) (lf 1597573)) (node (lf 31339370061863) (lf 819750793317302296) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410953392339) (lf 127556167467103) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130775) (lf 7231889363602151653384) (lf 16712130775) (lf 16712130775))) (node (node (lf 9597722763) (lf 878301994170105896) (lf 9597722763) (lf 9597722763)) (node (lf 11289920815357227327522) (lf 927827290380369948) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8389402715) (lf 105013292957716) (lf 8389402715) (lf 8389402715)) (node (lf 2105583) (lf 846753699786522636) (lf 2105583) (lf 2105583))) (node (node (lf 12013723795) (lf 123156241842248) (lf 12013723795) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 9298113868637915480104) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2007269) (lf 134155384815654) (lf 2007269) (lf 2007269)) (node (lf 3227941) (lf 103358119854116) (lf 3227941) (lf 3227941))) (node (node (lf 88521223348365) (lf 7822176171160722800656) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393151111) (lf 9150666024534118629430) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194319) (lf 945863680263340100) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 9002812842170206535722) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409392645) (lf 107212852920344) (lf 8560199086184591867974) (lf 1409392645)) (node (lf 128105521160329) (lf 116553870278680) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327135158341) (lf 882810539452432392) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130805) (lf 7305739390291907379208) (lf 16712130805) (lf 16712130805))) (node (node (lf 9731940491) (lf 837765199141748782) (lf 9731940491) (lf 9731940491)) (node (lf 16443138197) (lf 9298140883638609985564) (lf 16443138197) (lf 16443138197)) (node (lf 1024029) (lf 1044940126843371540) (lf 1024029) (lf 1024029)) (node (lf 1056889) (lf 8560136003903971360780) (lf 1056889) (lf 1056889))) (node (node (lf 117108525670533) (lf 1008922877850550356) (lf 117108525670533) (lf 117108525670533)) (node (lf 139100906021021) (lf 6863008546213539004462) (lf 139100906021021) (lf 139100906021021)) (node (lf 62129453998121) (lf 105015977410608) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195187) (lf 1098976173398310948) (lf 3195187) (lf 3195187))) (node (node (lf 1319063) (lf 819734301850910736) (lf 1319063) (lf 1319063)) (node (lf 7181295691) (lf 963886874261880904) (lf 7181295691) (lf 7181295691)) (node (lf 1657395039200673840) (lf 1044946177043005514) (lf 1657395039200673840) (lf 1657395039200673840)) (node (lf 3162467) (lf 1098976173398310960) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617368583) (lf 131954482479128) (lf 2617368583) (lf 2617368583)) (node (lf 12550758539) (lf 1135039055815114776) (lf 12550758539) (lf 12550758539)) (node (lf 1761367) (lf 105012755988492) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 9002902895471056437256) (lf 2056315) (lf 2056315))) (node (node (lf 13892722831) (lf 1135002774548742190) (lf 13892722831) (lf 13892722831)) (node (lf 11437512781245968597014) (lf 9297942731852075089960) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 876645) (lf 108864469516324) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 81367081992212) (lf 3285391) (lf 3285391))) (node (node (lf 31337759285257) (lf 1080987066810892384) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441222253529661472) (lf 7822347324439237607470) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 1117024664621465768) (lf 860288695843356722) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3440961) (lf 1044946171204288548) (lf 3440961) (lf 3440961))) (node (node (lf 6509830173) (lf 9298113855443775946768) (lf 6509830173) (lf 6509830173)) (node (lf 614413) (lf 8265096221399022469198) (lf 614413) (lf 614413)) (node (lf 16577880243) (lf 7305541231908302716936) (lf 16577880243) (lf 16577880243)) (node (lf 3277173) (lf 1044943972181000240) (lf 3277173) (lf 3277173)))) (node (node (node (lf 40134926082057) (lf 954852741669879836) (lf 40134926082057) (lf 40134926082057)) (node (lf 104465350082702) (lf 7822203199355556839452) (lf 104465350082702) (lf 104465350082702)) (node (lf 15034138836) (lf 891817738975625228) (lf 15034138836) (lf 15034138836)) (node (lf 14020102025499227619388) (lf 76969035464716) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 9731956873) (lf 1135014320695902262) (lf 9731956873) (lf 9731956873)) (node (lf 11511308765289750265880) (lf 981877083783888936) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990891) (lf 105015977410598) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 7305757411287486660628) (lf 3293461) (lf 3293461))) (node (node (lf 12550627475) (lf 927820693310210064) (lf 12550627475) (lf 12550627475)) (node (lf 125358554259650) (lf 7822257256844736544822) (lf 125358554259650) (lf 125358554259650)) (node (lf 16980517099) (lf 1044936275599810616) (lf 16980517099) (lf 16980517099)) (node (lf 3375433) (lf 891813885987192870) (lf 3375433) (lf 3375433))) (node (node (lf 1466531) (lf 927827290380009496) (lf 1466531) (lf 1466531)) (node (lf 16175079569) (lf 9150666041026793046100) (lf 16175079569) (lf 16175079569)) (node (lf 16443662549) (lf 74769341120520) (lf 16443662549) (lf 16443662549)) (node (lf 3506559) (lf 7305793459875714990136) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597575) (lf 954870333050617872) (lf 9003056046445689634876) (lf 1597575)) (node (lf 57728185999399) (lf 1008901980485435416) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410953375891) (lf 666607518017028104) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 9002776794681489833992) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476787339) (lf 927848736896958504) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 1008892084880998428) (lf 12282388627) (lf 12282388627)) (node (lf 1024091) (lf 860288693830090772) (lf 1024091) (lf 1024091)) (node (lf 2056383) (lf 1044912086343614476) (lf 2056383) (lf 2056383))) (node (node (lf 14161436819) (lf 136352529055816) (lf 14161436819) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 9150548923247225389096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 860290894329774122) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 127550328455204) (lf 3162407) (lf 3162407))) (node (node (lf 846764701413228692) (lf 8855193839290336739344) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 963883583311200390) (lf 8855364999165921312826) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911055) (lf 1098986074036666436) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 7305793452179133595690) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630683653) (lf 107214061027352) (lf 8560235117180634153034) (lf 4630683653)) (node (lf 127555698237576) (lf 1080977167783411736) (lf 127555698237576) (lf 127555698237576)) (node (lf 5704818709) (lf 1004411577682149384) (lf 5704818709) (lf 5704818709)) (node (lf 16712130745) (lf 9002839845076273135624) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537279629) (lf 954858789453594670) (lf 10537279629) (lf 10537279629)) (node (lf 16443220117) (lf 9150666010240467468316) (lf 16443220117) (lf 16443220117)) (node (lf 778327) (lf 14965588004) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 8560172032700990390284) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237015) (lf 1135023667417153620) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 8855256906177794457646) (lf 16980091037) (lf 16980091037)) (node (lf 108807456308923179341512744) (lf 122608700391472) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326259) (lf 1044936275599491108) (lf 3326259) (lf 3326259))) (node (node (lf 1269911) (lf 8855274904083629555728) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 1135023662652096584) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974505) (lf 1098989367538212938) (lf 1974505) (lf 1974505)) (node (lf 3178857) (lf 945857082320945200) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10134560903) (lf 138551552344088) (lf 10134560903) (lf 10134560903)) (node (lf 1548459) (lf 6862945485923151052828) (lf 1548459) (lf 1548459)) (node (lf 14430134471) (lf 122604942049292) (lf 14430134471) (lf 14430134471)) (node (lf 16980599019) (lf 8560235080896750436360) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706439) (lf 927848737836482614) (lf 13892706439) (lf 13892706439)) (node (lf 1107989974287311026) (lf 8855256902879259574312) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 942183) (lf 115461539381284) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 9002776801278559600660) (lf 3211529) (lf 3211529))) (node (node (lf 10330428896601853558792) (lf 1135030264486920288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 581699) (lf 8855392014166615818286) (lf 581699) (lf 581699)) (node (lf 7449960491) (lf 891817741525762098) (lf 7449960491) (lf 7449960491)) (node (lf 3547567) (lf 93461709930534) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 9298122862643030704144) (lf 270353) (lf 270353)) (node (lf 12322920488879339946054) (lf 8043744299713359953998) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9224480056519836713138) (lf 9002641686692668473352) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3375481) (lf 1099005860212703280) (lf 3375481) (lf 3375481)))) (node (node (node (lf 92918464454791) (lf 981874339434151964) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288719401) (lf 9150368772665060474908) (lf 3288719401) (lf 3288719401)) (node (lf 1794139) (lf 1004413776973873164) (lf 1794139) (lf 1794139)) (node (lf 17249050813) (lf 909804095509135372) (lf 17249050813) (lf 17249050813))) (node (node (lf 10805715081) (lf 954870335869190202) (lf 10805715081) (lf 10805715081)) (node (lf 136351858475176) (lf 1134999473396187176) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990819) (lf 122608700391462) (lf 1990819) (lf 1990819)) (node (lf 3473689) (lf 7748515297854340235284) (lf 3473689) (lf 3473689))) (node (node (lf 14698373275) (lf 6420169578360718196752) (lf 14698373275) (lf 14698373275)) (node (lf 1026937276495052932) (lf 963870381587365942) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2072817) (lf 891817742196850748) (lf 2072817) (lf 2072817)) (node (lf 3539273) (lf 891820483057057830) (lf 3539273) (lf 3539273))) (node (node (lf 10773348921001831055364) (lf 1080949679992307736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131956429406352) (lf 8855446079352376918102) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712114389) (lf 846751500763168776) (lf 16712114389) (lf 16712114389)) (node (lf 131954482479139) (lf 9002893914660080746552) (lf 131954482479139) (lf 131954482479139)))))) (node (node (node (node (node (lf 155655) (lf 756694357259911184) (lf 9002956965054864048184) (lf 155655)) (node (lf 88859811084653856798556166) (lf 92363808899096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033618214931) (lf 9150666047623862812768) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 1044909887320260616) (lf 8121147479) (lf 8121147479))) (node (node (lf 92368171745412) (lf 1116982328255512604) (lf 92368171745412) (lf 92368171745412)) (node (lf 3288670225) (lf 8855256896282189807644) (lf 3288670225) (lf 3288670225)) (node (lf 138003407790235) (lf 1098983321835044876) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056863) (lf 846753699786440716) (lf 1056863) (lf 1056863))) (node (node (lf 5570207763) (lf 1135009371618508858) (lf 5570207763) (lf 5570207763)) (node (lf 11585104750433446281242) (lf 9150512894450206359592) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7047258149) (lf 122609103093798) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 7748542319452104507412) (lf 3359007) (lf 3359007))) (node (node (lf 18143888187405) (lf 7895909104260166680592) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687883271) (lf 9150539923744552026166) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584210991) (lf 891820491177246788) (lf 7584210991) (lf 7584210991)) (node (lf 3359055) (lf 945866977925742630) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597587) (lf 1080953530431176720) (lf 7748542345840383574084) (lf 1597587)) (node (lf 31338833158153) (lf 954863182198259736) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929188018558074372242) (lf 860280996443275272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306077753) (lf 909801896485978120) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7453250302387237781643) (lf 1080956280485314600) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 8043735265026314502172) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510256157) (lf 891817739512496148) (lf 6510256157) (lf 6510256157)) (node (lf 9445859000902036996286) (lf 7231952416195958210572) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10182981044251920580612) (lf 1008919579315667022) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8389107741) (lf 9298140890235679752232) (lf 8389107741) (lf 8389107741)) (node (lf 15638257863) (lf 945860936517435434) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 103358119936036) (lf 3195179) (lf 3195179))) (node (node (lf 270351) (lf 783705504831881232) (lf 270351) (lf 270351)) (node (lf 40136939708425) (lf 9150666026733141884986) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856913457) (lf 945864786217418822) (lf 62129856913457) (lf 62129856913457)) (node (lf 3318163) (lf 7748524317148222898218) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 116561319460888) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 1135024762163740696) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295916693) (lf 1044940126038065160) (lf 14295916693) (lf 14295916693)) (node (lf 136905641238713) (lf 7305793433487435923464) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5301739535) (lf 981891932828155950) (lf 5301739535) (lf 5301739535)) (node (lf 134153036513428) (lf 783718698971414568) (lf 134153036513428) (lf 134153036513428)) (node (lf 1827023) (lf 97862910623780) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 8560235083095773691916) (lf 17248952545) (lf 17248952545))) (node (node (lf 12282159251) (lf 1135024764781297750) (lf 12282159251) (lf 12282159251)) (node (lf 4094042145) (lf 954858784151896110) (lf 4094042145) (lf 4094042145)) (node (lf 136904835915945) (lf 122609103093808) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359035) (lf 909834881834975268) (lf 3359035) (lf 3359035))) (node (node (lf 1564823) (lf 1080943082922901520) (lf 1564823) (lf 1564823)) (node (lf 1053962173398212802) (lf 1080987063388209224) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255332435) (lf 1099005865245966440) (lf 8255332435) (lf 8255332435)) (node (lf 3441009) (lf 1044938474622779440) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1122313) (lf 878301993364799516) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 8043537106642709839900) (lf 26941189349415) (lf 26941189349415)) (node (lf 16577650839) (lf 860285394758287372) (lf 16577650839) (lf 16577650839)) (node (lf 16846250203) (lf 6936642381429482881036) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035172900632860393480) (lf 1008906383028650038) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3825655849) (lf 8264979106917989695528) (lf 3825655849) (lf 3825655849)) (node (lf 1990885) (lf 134148203995172) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 1044916484390125588) (lf 3375377) (lf 3375377))) (node (node (lf 6107144219) (lf 1135043456478969976) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 9298122879135705120814) (lf 1663171) (lf 1663171)) (node (lf 1925323) (lf 882810542673657912) (lf 1925323) (lf 1925323)) (node (lf 3342661) (lf 108856349163558) (lf 3342661) (lf 3342661))) (node (node (lf 15100813457) (lf 9150666003643397701648) (lf 15100813457) (lf 15100813457)) (node (lf 13893197967) (lf 9298140911126400680014) (lf 13893197967) (lf 13893197967)) (node (lf 13724918087124272316500) (lf 6936642379230459625480) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3187075) (lf 9002902918560800620594) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 819744752043212816) (lf 8560172059089269456956) (lf 1138821)) (node (lf 31338833174565) (lf 1080956277062172696) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438002440724053245970) (lf 105012756471820) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 846751500763185160) (lf 7986667575) (lf 7986667575))) (node (node (lf 2885787659) (lf 783718705078321192) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 8264979100320919928860) (lf 1466419) (lf 1466419)) (node (lf 1126021967331803290) (lf 105013292875796) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14093889000144529899614) (lf 1044912086343532556) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10403094675) (lf 116561319460936) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 8265096200508301541416) (lf 102816351084699) (lf 102816351084699)) (node (lf 1908965) (lf 127550328922150) (lf 1908965) (lf 1908965)) (node (lf 3522847) (lf 9003056024455457079316) (lf 3522847) (lf 3522847))) (node (node (lf 4093878285) (lf 6862945479326081286160) (lf 4093878285) (lf 4093878285)) (node (lf 98531217821732469624815622) (lf 8265123229802647207990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449731119) (lf 909834883244310596) (lf 7449731119) (lf 7449731119)) (node (lf 3539279) (lf 1098993765584617510) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1409359877) (lf 1134996725959720976) (lf 9002956971651933814852) (lf 1409359877)) (node (lf 57728186064937) (lf 1135007169977434136) (lf 57728186064937) (lf 57728186064937)) (node (lf 5704933445) (lf 860288693024784392) (lf 5704933445) (lf 5704933445)) (node (lf 13872528070710259417144) (lf 9002812823478508863496) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946296333) (lf 1134999476013858856) (lf 1946296333) (lf 1946296333)) (node (lf 16443187379) (lf 9298113862040845713436) (lf 16443187379) (lf 16443187379)) (node (lf 1024085) (lf 1004413777510744084) (lf 1024085) (lf 1024085)) (node (lf 1056893) (lf 8560117989505461846028) (lf 1056893) (lf 1056893))) (node (node (lf 117108525670547) (lf 1135020368882270286) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980091067) (lf 9150666016837537234984) (lf 16980091067) (lf 16980091067)) (node (lf 1908841) (lf 1098971775352168490) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 127550328537124) (lf 3440943) (lf 3440943))) (node (node (lf 778255) (lf 8855220860888101011472) (lf 778255) (lf 778255)) (node (lf 1477237857281687560) (lf 963883575726948424) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1657386792662138928) (lf 1098987168514957382) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3490145) (lf 846774590507466800) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 123156241842200) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 1117015860944044056) (lf 12550791339) (lf 12550791339)) (node (lf 16443416725) (lf 860268902083624972) (lf 16443416725) (lf 16443416725)) (node (lf 17249018041) (lf 9002893888271801679880) (lf 17249018041) (lf 17249018041))) (node (node (lf 9731956875) (lf 1080971124630487086) (lf 9731956875) (lf 9731956875)) (node (lf 30239992635415) (lf 8264925063722461151272) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843361) (lf 107764957872164) (lf 1843361) (lf 1843361)) (node (lf 3195139) (lf 846758097832935444) (lf 3195139) (lf 3195139))) (node (node (lf 14429905047) (lf 1117012567442522202) (lf 14429905047) (lf 14429905047)) (node (lf 1441184869865881632) (lf 1080959575597318190) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1117024664621465828) (lf 127550328922160) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3350935) (lf 909835981346619428) (lf 3350935) (lf 3350935))) (node (node (lf 2214830105) (lf 7896161305839299887120) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 1135043453861691464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 630578717172793352) (lf 16443662547) (lf 16443662547)) (node (lf 3539313) (lf 1044942872669356080) (lf 3539313) (lf 3539313)))) (node (node (node (lf 22541666230281) (lf 107212853280796) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049810471) (lf 9297915703657241051164) (lf 61026049810471) (lf 61026049810471)) (node (lf 16711950551) (lf 882810539720867852) (lf 16711950551) (lf 16711950551)) (node (lf 2072701) (lf 8559955859918876213260) (lf 2072701) (lf 2072701))) (node (node (lf 10035244966473436856328) (lf 1116992774085738550) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 3825541145) (lf 927833887450136616) (lf 3825541145) (lf 3825541145)) (node (lf 1990887) (lf 122607492284454) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 7748461254658811691028) (lf 3522833) (lf 3522833))) (node (node (lf 10537361547) (lf 783705503086870544) (lf 10537361547) (lf 10537361547)) (node (lf 6778593349) (lf 9150666020136072118318) (lf 6778593349) (lf 6778593349)) (node (lf 16846250187) (lf 909832140437930040) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 1098976173398310950) (lf 3260743) (lf 3260743))) (node (node (lf 352291) (lf 783712100156669976) (lf 352291) (lf 352291)) (node (lf 16175079631) (lf 8855419056655101018196) (lf 16175079631) (lf 16175079631)) (node (lf 16712114419) (lf 7748299118475156291592) (lf 16712114419) (lf 16712114419)) (node (lf 3359103) (lf 7231970454783723536440) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 107212047974416) (lf 8560199080687033729084) (lf 1138823)) (node (lf 26940786663433) (lf 95662343831576) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605092925651) (lf 860264503768612872) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130743) (lf 7305676339897124077576) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403029131) (lf 837761900606865448) (lf 10403029131) (lf 10403029131)) (node (lf 11289920813158002606098) (lf 954848888547246108) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510305309) (lf 81370236190740) (lf 6510305309) (lf 6510305309)) (node (lf 2105535) (lf 882782497342357516) (lf 2105535) (lf 2105535))) (node (node (lf 14161207443) (lf 123158389325896) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 8043744278822639026216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876165) (lf 105014769352746) (lf 1876165) (lf 1876165)) (node (lf 3260709) (lf 107756703236132) (lf 3260709) (lf 3260709))) (node (node (lf 103914386137229) (lf 7895963147455695224848) (lf 103914386137229) (lf 103914386137229)) (node (lf 127007486173319) (lf 9298239977124063477814) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194287) (lf 1044942878508122180) (lf 16175194287) (lf 16175194287)) (node (lf 3293523) (lf 6936804527508742930474) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2483134469) (lf 92369915805720) (lf 8560235114981610897478) (lf 2483134469)) (node (lf 12349415560) (lf 123151745351704) (lf 12349415560) (lf 12349415560)) (node (lf 46734814781461) (lf 882780300131205128) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554745) (lf 7453313342881852227592) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537246859) (lf 95668450951214) (lf 10537246859) (lf 10537246859)) (node (lf 12685090965) (lf 8855446047466539712540) (lf 12685090965) (lf 12685090965)) (node (lf 12839492374438240485404) (lf 1044916484390510612) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 8657969249) (lf 9002857861673805905932) (lf 8657969249) (lf 8657969249))) (node (node (lf 14295474325) (lf 1080980469741125716) (lf 14295474325) (lf 14295474325)) (node (lf 1548445) (lf 819750794525327406) (lf 1548445) (lf 1548445)) (node (lf 66527500509225) (lf 103360468844592) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227955) (lf 846777889042399268) (lf 3227955) (lf 3227955))) (node (node (lf 1319055) (lf 7822239221555506102288) (lf 1319055) (lf 1319055)) (node (lf 5302214667) (lf 981901273039798344) (lf 5302214667) (lf 5302214667)) (node (lf 16175194345) (lf 1044946171204460618) (lf 16175194345) (lf 16175194345)) (node (lf 3228003) (lf 846777889042399280) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2617434119) (lf 136350381572120) (lf 2617434119) (lf 2617434119)) (node (lf 15772115115) (lf 1135043453861691416) (lf 15772115115) (lf 15772115115)) (node (lf 12617996332616565440534) (lf 76972189581324) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615675) (lf 7748542312855034740744) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222795) (lf 1135014320159031342) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 7822239234749645635624) (lf 101717107957911) (lf 101717107957911)) (node (lf 942181) (lf 108858027065380) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 846758097832951828) (lf 3293443) (lf 3293443))) (node (node (lf 84626873552489231146975240) (lf 1080987068958376032) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1441222253261226016) (lf 9150512897748741242926) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1117024664621449384) (lf 860290894866645042) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3473729) (lf 1098989367538040868) (lf 3473729) (lf 3473729))) (node (node (lf 2214797329) (lf 8043744265628499492880) (lf 2214797329) (lf 2214797329)) (node (lf 565261) (lf 8855392031758801862734) (lf 565261) (lf 565261)) (node (lf 16846315731) (lf 7453115184498247565320) (lf 16846315731) (lf 16846315731)) (node (lf 3309941) (lf 1098987168514752560) (lf 3309941) (lf 3309941)))) (node (node (node (lf 79790579942186610048679940) (lf 954870333855924252) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130854635823274) (lf 7895990175650529263644) (lf 130854635823274) (lf 130854635823274)) (node (lf 16644751572) (lf 891789698409218060) (lf 16644751572) (lf 16644751572)) (node (lf 16980599029) (lf 828739301008506892) (lf 16980599029) (lf 16980599029))) (node (node (lf 88520417976457) (lf 107214866546746) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416639145) (lf 1008898681950765096) (lf 12416639145) (lf 12416639145)) (node (lf 1925315) (lf 122608163455014) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 7453331363877431509012) (lf 3326229) (lf 3326229))) (node (node (lf 14698111123) (lf 1008885487810838544) (lf 14698111123) (lf 14698111123)) (node (lf 116561454579844) (lf 9150422830154240180278) (lf 116561454579844) (lf 116561454579844)) (node (lf 1974507) (lf 1098983324787834936) (lf 1974507) (lf 1974507)) (node (lf 3424585) (lf 1044936275599491110) (lf 3424585) (lf 3424585))) (node (node (lf 1315073083908046852) (lf 954848888546885656) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 16107962574) (lf 9298239993616737894484) (lf 16107962574) (lf 16107962574)) (node (lf 139104933028053) (lf 765686706262540296) (lf 139104933028053) (lf 139104933028053)) (node (lf 102265520676922) (lf 7453367412465659838520) (lf 102265520676922) (lf 102265520676922))))) (node (node (node (node (lf 1204363) (lf 963859940119330832) (lf 7453376426261984362564) (lf 1204363)) (node (lf 57727112241161) (lf 1080959575597105176) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605092909203) (lf 105012487553032) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 828737101985349640) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624270987) (lf 954870334661230632) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 1080949679992668188) (lf 16308953267) (lf 16308953267)) (node (lf 745501) (lf 860290892853379092) (lf 745501) (lf 745501)) (node (lf 2023663) (lf 7231925394598193938444) (lf 2023663) (lf 2023663))) (node (node (lf 7748434236364146507923) (lf 138551552344136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 9298122875837170237480) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 882810541734133802) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 882798990016725028) (lf 3211559) (lf 3211559))) (node (node (lf 846764701413228684) (lf 9150341744470226436112) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1035941177349128326) (lf 9298113878533520130106) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911023) (lf 1098986069003329604) (lf 16040911023) (lf 16040911023)) (node (lf 3490135) (lf 7453367404769078444074) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630814725) (lf 107214597963800) (lf 9003056054142271029322) (lf 4630814725)) (node (lf 127555698237576) (lf 1135020364117164056) (lf 127555698237576) (lf 127555698237576)) (node (lf 7852433429) (lf 909801897895477256) (lf 7852433429) (lf 7852433429)) (node (lf 141303956283625) (lf 7231970428395444469768) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537246853) (lf 954870335063883822) (lf 10537246853) (lf 10537246853)) (node (lf 103366442500244) (lf 9298239962830412316700) (lf 103366442500244) (lf 103366442500244)) (node (lf 778319) (lf 105014769303588) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 7453376395475658784780) (lf 17249050865) (lf 17249050865))) (node (node (lf 3691192343) (lf 981902379597906006) (lf 3691192343) (lf 3691192343)) (node (lf 1564859) (lf 837765193034842158) (lf 1564859) (lf 1564859)) (node (lf 108807751456828358694338600) (lf 108864469516336) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359031) (lf 882808885621522468) (lf 3359031) (lf 3359031))) (node (node (lf 1269903) (lf 954842291477479440) (lf 1269903) (lf 1269903)) (node (lf 58829979607051) (lf 981902372551442504) (lf 58829979607051) (lf 58829979607051)) (node (lf 2105585) (lf 1044950575089516626) (lf 2105585) (lf 2105585)) (node (lf 3211625) (lf 1044936275599491120) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355786375) (lf 756694358065217564) (lf 13355786375) (lf 13355786375)) (node (lf 1400973) (lf 756690504137375772) (lf 1400973) (lf 1400973)) (node (lf 16577650899) (lf 860280996711710732) (lf 16577650899) (lf 16577650899)) (node (lf 16980599003) (lf 9002956938666584981512) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892968591) (lf 954870335600754742) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 9150404808059149271080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 115455096930340) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 846758097833033748) (lf 3293449) (lf 3293449))) (node (node (lf 10330428900450345598984) (lf 1117024659922944112) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 614467) (lf 9150539919346505515054) (lf 614467) (lf 614467)) (node (lf 8255266859) (lf 945860937054306354) (lf 8255266859) (lf 8255266859)) (node (lf 3178821) (lf 97859890708518) (lf 3178821) (lf 3178821))) (node (node (lf 6509830161) (lf 8265123208911926280208) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339945998) (lf 8265105228598277226574) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2007157) (lf 666607514057605128) (lf 2007157) (lf 2007157)) (node (lf 3424633) (lf 7453367409167124955186) (lf 3424633) (lf 3424633)))) (node (node (node (lf 92918464454789) (lf 981891931620196380) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941189333009) (lf 9297942725255005323292) (lf 26941189333009) (lf 26941189333009)) (node (lf 6107586635) (lf 945860934504169484) (lf 6107586635) (lf 6107586635)) (node (lf 16980549821) (lf 945832893064970252) (lf 16980549821) (lf 16980549821))) (node (node (lf 720655664502898824) (lf 963872585778118714) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1531963) (lf 7822347321140702724136) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 108864469516326) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 8560172037099036901396) (lf 3490073) (lf 3490073))) (node (node (lf 8043618171440365453450) (lf 6715317483540607893520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 1008906378532159542) (lf 1630279) (lf 1630279)) (node (lf 2072805) (lf 909832140706365500) (lf 2072805) (lf 2072805)) (node (lf 3162443) (lf 909834881834975270) (lf 3162443) (lf 3162443))) (node (node (lf 1315106069256880132) (lf 1134992876326060056) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16107962512) (lf 9298276023513268551766) (lf 16107962512) (lf 16107962512)) (node (lf 139104664461525) (lf 882780298319003656) (lf 139104664461525) (lf 139104664461525)) (node (lf 89619861536784) (lf 7453376419664914595896) (lf 89619861536784) (lf 89619861536784)))))))
set_option maxRecDepth 524288 in
private def p29681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e60f581f8848f07bc123429983e20a6214ac1f10529103e1b0840e87170d741c5438d86ba0e321c8c35d0721102e1b0840a88270d84209440d86c210321efc4bf07bd1c263ae87088eb71d743ad47018eba1c02377c75d0ddd06c63d881b08e0b1ec4382477b8f621e32376c7b10dd91d3e3d8877a8dff1ec437f471b8e9e1c6a370c74f0dc11cf63a7873c80171e9c00547a38f4e1e8a372c7a70dc91e5e3d387968f931f2c3e4478b8f961e2a3bcc7cb0ef11e763f0879c8eef1f843bb47c38fda1faa3a4c7ed0e911ede3f887b68daf1fc436b479b8fe21e6a3c3c7f10f0d1d1e3f887468e7f1fc439f47bb8f861f523a6c7c30e991d163e187448f071f6c3c147318fb61cc2371c7db0dc51c3e3f3870e8d971f9c36547918fce1e42347c7f50d1d1ee63f9868e8f6f1fbc34744e18f7213823dac7b709c11c3e3da84e08e1b1eec27041b18e1a06c2385c70b03611c2638781b08e0f1c240d846d78e0e06c2005c6d700151b4e369800a8d9f1b3c00546cb8d96002a22cc4bd08b1115e25e845688b712f422d43dd897e0f721f0c4bf07c110461b08410a207130c88150f5867e43d21bdc36306f5022e261808a86fb0d8c1be50ed83e643b2870c33f21c143a61b490e8a1571aec85550c98ac2432285ac5db216942c61b390b0a223017c84850b386ce42ca851c35d21450de61b18378a0f30d0c83c510f8092418a833c51320cd1cd6025873484ef0d0c13b43ed898e0fb2244c4c309110dde1b1837686eb0d8c1ba43cf86ce0f3a1e4c36707910f1e1b383c685bb0d0416e42e186820b82171c34105c50c7619f831c862f0cfc18b4315867e0c52215c369085510961b4842487430d941d04469898a11a216dc34105b50b7e1a082de855307d4154425983e609621cfc365073d0e6e1b2839a873b0d941ce43cb86ce0f2a1e6c367079910a61b484288923130c248448d89861232245c4c30915123e261848ea09b0d9c826442386d2108a845c34121154436024906888a3012c228510b8f561bee3f086faa21300f41b9479f8e861ec43cf47418fc21d02883c5e706e61d943eb51058dea1f5a881c17b011544060fa86610cb60aa287fc0db01ae00a21b9c35b06e543f632f8680884f0da421350fb8686034c83c50f9819e073287bc50f0aa543d63308316899712e4265437b808a0dea879c5930b2213fa3efc7e10fbd43c617882f305d6280a875c0bd0341109e2ed8426945b43ac5164905920a2222877c16f016e06627edcfd11dd210dc7ed4427823a109a482c321120943b61b3857309fd0c6619f8318a1d70bbc1748ade945b28b41738a10a1d3044c21450e7802a007404044238986131421150e5849e0c5a14bc1f1052d438e1b48113084d43863308318a1bf0da421346df8f4e1b7a86ec89d05de211286dc043010d43661b28527073d435e062827286370cfc18d50d5867e198418d50d382e2067a13dc34304f54346282853ea19f09dc2cdc59f0b3613fa866c1ef011e0932865c3ab0a0a0dca4e4cb5105022722864c1ef012609323b2c7a70ec91bd63d386f4a18f1d9c37bc74f0ded431627684ef0cd91b6e35b85870db5430e2c38285018a09c2860c6af06a542fe39986f0a17b197435e86a687470d9426384c5074542ee31d864d0d4d42e6049824a8e671f9c39950b789fe17b42c050b5823a10aa36ec6dd0ec11cb63f8872c8e071fb4381465d8cba196c27f50b381360f2a858c09b079942be3ac87af8f621eba856c2e7215707841ab50a9867e19a42c886a6a14f130c19f866b0d4d0de60258378834717dc34041a1834206cc0d150a58882041409441fd8a0e07f2851c52100b20e3a850c0a109e613c4276825902ea00a284fc211213b07ec84dc0790fd31c4c36ec7e90db9426607c80c0a12f1e6c3f886f8a12b1b343af5093844a07ea848c4e909c60e7a0ffc1eb006e07fa847c181025142360f581fe8dab1b543ea85e8a11718840a782dea11303e404150878b7616dc35350858872041c09450838a1607fa840c1290de71c5c31fc7c30de518ce319863f0d4d41fe0a0860702be41f6317907b8dfe1ec43f150798b2e09ea83bc73f0fe21f72045c65f09190226045800d011141d62a790738c72192c353507186ce15cc05283ca8eff13fc2d185cd0d4d0436087810d039909e61a182788e47131c2d083ec8db31b6439147218e421dc63d387708ed31f9c3bf46cd8d9a1da2836c005000641b2837c7690fce1ef2228c36308a11c963f387248f031dac3c047958daa1e523dfc51d07191b4636887bea0db0c042e282988e731b5439c476b8da21daa39ac363089a0dda38fc71f0fd21cd2835c7e90e3d114628c8450a0d30d8c289837888a311441bd4275868609d2393c71f0fd21c9a833c44d20cb0d8c1bd471d8fce1c72831c36306f1418639b87298fb61ca282fc51f0a7d41763d686eb8f961baa82dc149029a00a282cc14b028e00a282bc65f02e6123282ac0c5050203b236dc7ad0db61f242d8505380fa01fc0145051836a06f40cf504f87aa0f5c7fb504d82de05cc1e6504b836e06fc0cf5049887610bc80341fb83d607ea822d045119e0a04414504785060a2c4d2504585060a2c40649b185060a2c4d8437d80920df2017c02f208a00b40188e62a08b00bc6ef80371b9500be017803500763732821c1e106a5) (ReplayFast.packedGroup 6 0xfc92087190dbe42cc1f18cff01c203e461183a700a6088c03c522d8bf211ea911c3e320e1343628e83889a13494421692591a22110421c8cf91a12488c38886cd249e343491684e706ee46840088c23247e437a916d25124b248b4688525d88ba496e02f83a0a4b34944216843d19f2494e28c8374a44732ec01d908d0a02143467c92252445494665d81eb24b234443ea8cbb24a200ec9298718a4b3494465d803b24b2308c91187190dea04a4093818d02aa496a911cc231976488c90d525b99ea0ae46785259997600ec9178cf90a1a496438c908ca4b332ec928803b24a71bd49298128a4af017c84445e38e2e1eec2f152538316063492952558b9e180a929ccf504c23162928c107020a34249268ceca49f10b4220910719f1493619f8341249704742ed82a8a493159c2c052478a264892922c2610591490e289837ca0cf012c8335241997642340fb850b0442344415d8cf08dc71b8c38a46f3824e1bcc0fe523f88aa117467f923d87521474029838e86f714641bd523b8076049c37981faa4730e9428e90d0a46f1174871523588ba48ce29383a0a4631724085840ea45f1464225837aa45b10b4220837519f148ae84692298bce489e3dd8716a44b01148315223844633aa3cfc79f08b543a62e790e8a4431d7482e9204a36f161c8db521f8cae1eda8a5c6b903ba0a2c8a5521d83e609da20fc41f08d117562ec85d4a43700ec0fb52198a32443a90bc5690b014636066918ca42b181c0a0845a8fd301ec3f481faa42705f4335848ca423033c0688028a41f44d41ab520d82ca482e32b8306a4130ccc86a52078c3e0b8a902c1df09950b56307814505a9480e0a0860708b148067ea83a71f9d47fe14785df058d47f61138f2ea3f714341b951f9888e04ea8f9d1f323eb47d479e91f784463efa8fac23104563c928f9ce1f1c7608946fd51f18f561eb43ef87c923df18bc34585aaa3db476401451eb85420c62314c60905da18a28eec2ed23b947a6176813f0c120b528f3c531166547960a78468a3c712544ff51e183b6057a8efc6070c55477609f91c8a3b705b40cc51d98236045c0e651d7882a11e255ac4a90956124c55a51d5808a021a8e9c4a9095627fa8e8c3ed07ed473e09b8198a39b12ac2518aaea397003c00b8086a3931acc8b5c1db22d5471e0b8832d0331471619f81710399470e0b8831aa38301c48ca47498e921d4a861c1e521a5155e0ee90c30d721cb43a883568aab15542718556a33705c48cd4743828a183c0d8874305a546fe06d827a8e171c2c07550b98972050485c84caa37b014410451a98b4246a28ddc25d222a0fea8dcc07102bd46de14285b0957312a425a8ab8a36b010c04151b3828e0b6a3c5c78b0f5946c60a081b096af031c0628b56a35f10ac22951ada1fe09ea8d5c36906ce122a8d4c0df04f5469e0b8819ca34b46940af5173a2e61e223c7c7090f1d446e88d80eca34b1bec383511581be44528aed15d06ad462e19f918aa347010c85b8028a34301141bb519f8df61d541ab519d82e6067a8b2d16506e5451e34d914682df05b40b79052a337093c86a51998242056a184c1650611465e0b6816f00510c261928308a32b04fc0af470b8dd61c2a885c4cb221605828c9c6af0646452a74cce9707a23a628c8c6190d4d463e1d9918d8b1e0f7a8c5c665063217562ea86a684e3163c13851898a7e461e3688712a2f305c48bc4fcb87ae0f547e551858cd20c6a8c1c6cb23031c4484650a5818a161c852517f849e451c0df90d4a2fb0c9c35783548eef1ddc1d7517b818a0a0407546db850a1b6a8bcc24f228e1a6c18d517782ca0c2632b8308a2eb1de43d651738f3a116a8b8c07101d945be06181ab0b6945b60ef807122d7132c885815ea2d301241bb51458d7245128b3c0670475459638d8766a2c701c40779161a0ba132a8afc35322bb44840af515ba0b20b828acc0cd07c112463358490a2af15ec27f5155817602d40145153828a116a8a8c0c707c20ea42d9514f850203148a5514d808e03028a5c355226a03aa8a4c587050645128a3c24f04f1451689d9143a24a16c28a0c51706e944fe0a0815ea27b05cc2475123a24616c2342c17d0cd6123a2dac309048609e22d7c5b50d0a16ba89dc1d3226d44c689891398eb21ebc26551378d720d5289ac6ed0eb144ce0698278a2631aec1aa512f83163b9a88bc0d3222d44b62888552a2571f242d951298cbe123a893c58507020f82892c75b0f9d448e88e84caa2431bfc3ac511f87020eba88ec7af0f99446e3c386e6a233034c12791178b2e09e288ac5a104f1444e2c78272a20f144c1ba47638f2a1d8a872d05d01d9433e10f8f2ea197004486f50b98dae1ea285bc05b00ba0732856c1b10d1d429607585b10ddf1bbc3e7509f802e0202849c509220d420e06380eca0ab3ca42848f30945b10d477047f581ae09d23f9c59704ed1fc628a90b68fdf0d0c86747ed8062427a3f5c03321951f9e1a190e48fc343c451647db8ac242e23dfc35d0f7d1f5601d90828f97142c84641fd83d607f23d8c6bb21591e9e01e90a483471af40d1478d8a0e424a149c1f1052507de0f581f6849307bc124424d83de0932125c1ef04950f061af83c08ebb077482a438986ba0e221c7c35d071d08260f68208840b07b4102420783da081a101c1ed0405)) (q (ReplayFast.packedGroup 6 0xd1464a4d65a562324a03bcca724ce355403d8d651b5a308c01f80e1041e07ec38c86df00ee4262922c1012539426607c82e50682311c6258645213136b62ef8d7185ca49126b2cc23007e083c0fd87190e2e1eec37a87110f22493463f8107086e04a46b28c870b864a6a6b2c33f06821744154801f05664a8a653d2671aaa01ec95e80e1007e49346538d651ae236b422081fb0e321d941b992b71b7e310c1d392c31b4d36b615780e1249a308c6e38dc3189610dc02886dd074e4b0c6d64d71807e308c6b98d71185e10dc95b80510dba35dc1d385111ad6191429383b89acb329c01f924d259235c40838437256e35dc15981fb1aca4b2e38c86f525154b2601f924d055e4b1c6df8dc7256f4adc0fd4ca7996a32746538c1b258f08d41a092c58ca20bf2653d24d19620abc65c843501c2308c02886dd074e329c961c6512583149c95fc50f0edd4af6611820d192a308c10692bd1aa20abc69952bd9846083401f924d211a4aee95b8d48a4cf35549338ca0a573083469c52b78b8610e408387110e321c5c3c886f50f764ada03bc05102aa01da933cc231a72083401d924d1b2607ec38b87bb0e321bd43888791020e499c21c85c3256f421494dc5e9250b128420852679a72367415982af250235e26aac07b055a0ac46aa8d67250a34e26aac2ad184600fc6aa87d90e3607ec92bc20d041e34ca6aad27b09ce13d42e082b5249a35546418c7f190e10d42f4866f247f16f42c04d5585620ab493d84f50b820ad4926828f247e495c9288d550bd2499c3398d1ca4cf308c1a0834324ce359469a826705d60bcc50a52678b8249c26aacd551b0a0d146a85251867e0d0c9285257a49a0ad491f927b09ea170434e81c10bce123485883d11b7548fe21d842f1b8543c62de8550a13308dc3f043b9846e154a03dd24d1846084c28f92b7007e0ee415a927b0b820ab40fe87110e321c5c389871d0dbe1eec368909921e248fc02883ab00f2081c03d90d10a7a0a140eb86b1214948fe6218c4b24ce10d42f3509998fe321c84c8c68a1e314bc11c8c26a13310d4693c6270bcd309e07c808887734adc01f8c23042614bc926833f06820ee46588c4f184e10d465c85d10552004400c82af03fa327438986d11a4e4aec60d4d279846147c297834100ce0eac11e90f121a1309e01f835b1846084c6138c1b247e1faa613c041007e308c10981fd0e321d941b983a524ae329a1dcd2b7007e0d6c611851f042649340fe87110e321bd43b28c2708821fac1b983a50772349c6218da71a5b010492b4d278f22041c2e19085093e10421dcc791184607b463f8c1718ea041c2e1805f0e1e103c208845507720e741f18c78984f00fc611821303fa1c643b2835b0a5e493419f8341184e31fc64384370ba21fac1548c17002200641578239010d309e01f8c23042607f438c87650dea4a6c958835b249a0cfc1a08d271a5a041c21b85d102521fac1548181184e004400f9098a53700fc611821303fa493495c929b1b86004400c82af1ae24af462180510756499295ec52f257703e411c8084a5731c643b286f506b6308c28f852f067e0d04083843702521fac0c092b90552004400f80c1257a0acc15792baa57b03e462552bb8032004411c8087185e30cc1a28c28a57317042e8835b184607b438887910e1e10442b0847d191e36ea95bcc23042607e463787110e2a1c9438e8731256e30d402092b11a3e4ae469c8c230a3e084c1338207051a013c0708082a5734ac468f8c230a3e084c0f685a51a72099c10387db01f201646c68d8707c60fea95bc7110e3a31bc611851f0426014410392b1256b347c959c2671a714ac619f83430ad24942957c3a51a7d4ab69568033005a31ba956cc350072305a955cc5f249e31e2954c51d0a794a9e2e790dea54b144422590649aab35dc15a8d54a5470cfc1a1929097070ba41798b82a54313d412c529f8c8a153a94ec10725370cfc1a0924d055217446e15299820a041c662924d19b94a5e31285e6a52b0bcc2f35293811e024468f924f1b191b7601983730dba01e2948c2630ad209623b7c5bd0a9d1b5636a876ea51f4a3c2838505199d4a3e6cb850d19c14a363a08706a5170634094508980824222944c4ed0b014a1e19c8580a5074a0c3ec5285868a35e2941c71b03f14a061a28d66a4ff042c365527d8a2a180c27a8580a4f70cfc1a0927982220aa293bc14123be49d683d815aa4e7115423b52718ce617a2937ccc924db33341a28cc0a4d70af467252698ace42ca92fc03f24be07ea933cc4b0c4e30ba932c03b02aa089c3f452638b9e044c22490dea4c3461c29d525f8e261b4491c5259a2ca07ea928c09904b1493e19f8343248315cc0528258a47f1d9c38d81fca31300c40fe4d6fa30e14f2688c01120c9342627683ca9a0b141c8c481fc99ff0f546b74cf9897e03340d846f3820a1bca67ac18b025102b638887190d961bd4056812899e31e5c38c4ced80161c62675c69d0382110c2464ce9807605543794c8f8ace42c2611cc2319f2342439a8c8e9977020c62cc0170181308e6848c8f19761a7419f81c1068600fc1eb83d118b234142b38047013642c412c848d19d249346768ceb24821c5c3a68c23018206040cb8cf5068a0c046788329057619cc6884c239a12323c65d83d11a0a0f5c62c856719d6) (ReplayFast.packedGroup 6 0xc0c133826d048a0cdc19c871900162a0c5c4805703a645f4662c6d70ea132fe2868c2303da1f542e287190e2e1bd43dd87a7096a17a2501c10b140532ee286803f2119280e2e48410811b01ec03b8a031af202346364cb199f21a3a046cc9f007e14346ab8105182e1c4438c8765011a30cc9588d1d0e3a1c9461181ed057e4b1c6c182130a3e34d413387db040e35fc02c809b0ace35f4653c3e3079502369588d1d06b6308c0f680510d9602340498d7f0ace0f2c21e8373074e0f8c6be4c17984607ec1068d34940701ec03b8a0318de319c627803f0a1a041484687110e321c5c39986f50e9a0afc1638c170532170432485150c0619bc0c68328982f0414190843d0251280e03d80771406305a17ac2cd05e9305e6ac8ca118460cfc0dc81c106864ac468f819d060206349598a709407280c64c8c17087a326461181b903820d0c0ce818d14ea099c6984c17a562346a501c03f0a1a423438887330e4a305c21e8d650602280c124824709be327600482989407280c6114c8b850a081a60bc50d007e305c625d08d020a4b2a60bcc23067e0d0c9588c9306022d04501c267192926de35a862b06ae1e5e3ad87e480f701dc6678c5500f61e5c084ccc5136e322c0848cc90576339421d8509008e333434e833f0d2e0c0450181010216337433991f9026e1a045cf4a038602171414c87330fa249c24dbccc503720704090819d136d1cf614c873d0e1926de6668c23067e0d0c9588cbf06023304133818d14e11e5e1308c5480f7315403d926d0f2e337421b843524d6322a3cbd26d0f2e10f46454797885a011c0cb873b822604ea03dccc518460b3462a869d038201ec26b850919ca26dc1798a031916305c66e810b091a0a5c647873b19b21e5c5bbc47f0821280e082803d024e42fc14b49b7a56232fc4db830104c233324dbc33f06822ddc2fe8b7480f7331461182cd18aa0cfc1a0807b191626dc5018b7505e62e1c62582bd0bf233341918b889897331461182cd008e0b9467282c10b8a179c0cb87d102761ccc08082969407331403d8c8b136e113c6728a03088e3372501c5c518460b3408582970e661f4494a49b79916308c16689b7021633742238c9c936f322c61182cd18aa26dc1728c23068203e46608237042a280a4dbcc23059a26dc66e85c9052e1cec39987970fa210446258ce5089e32761a08a26989712742f449b798460b3419f83410686305c67285c5052e1ccc3e885e9088e2ce44db8b751887031414081dd2325305e1a08449144d01ee03d8c5489b31b643b343bb82aa280a1dcc20509ba0a5a03dc12105ca098415f407780ee01ec67282af056649ba03dc07718aa01ec084d2b1197d01ee03b924d19ba170c03d8c55199e10d41dc927b19160cfc1a082a90202006408485e9007a0eec647847d08221e6437b812904c20c9c66643bb99ba10d42e181090bce18942f4835b184607b466c85610776138428d851f257e33821ddc03d0c7e1e549428128821310d42e1835b184607b43e887bb0e4a1e44207841108aa11f41dd90b119b204243ed43bb984607b42ac84ed09c20e842908cd48773493466e84350b8613d49288cbf077613642f487d10f22104423e90b119b2024c2b083b889b309843398ccc87774a6464582ad056249ba1dcc72524a232fc611824b0213099c66040e38e3a081a03dc07700f61424667407b80ee493419f8341199e33942e882a9056a040466e8c8b086e00f428284d709b2308c0f6833f068217441548019056633346708c55256232fc94586f10f22103c208845508fa323c66c80930d9601649198cd480ef493461180770a1a142c6c98d9d055e0acc15a8d671af23284107803b248a486c38c86f508664a2a03bd24d18460cfc1a0807b1aaa499c01f807701c631fc6278107086e042464385d1055e0aa463480110032083c0fd87190dea049c0aa8083182d04269338d5500f601dc0718c4f249a31fc01f92b71846083463140e3a49a308c07181091b7e0ee41dd820d1a990eee01f92b6877349346df8437020e00fc611833f0682371c2e882af055235cc0088019041e07ec38c86f5024e05540418c468213308c084862518860ee410683bb055e35421dcd24d0772491401f833f068207ec38c86f5024e04a40c08c1118360aa42e88c4b02aa19446bb4c43807e493419f83410882310c0fd87190e2e1bd43dd85e70b820aa4080908f1821310e01f8c2303da083495d87d4877310dc3228dc2821310f40848c430bbe0ee419b82c887730cfc1a083b898870eec01f833f068249140fd87190dea04a40c083b998220aa427784e70772306e0208cba9823004400f80c08777495c61141098682042417e820b248a0abc01f82ab03f64b2c6c2410986820bf401f924d041608d40fd92b70e32310c3b28373074e4b046d340e3807e0d6c9268c2303da0cfc1a08cb51962329c64e82af197210d42e180e3055204043288109041608d40fd8c1b0e2201443c886cb082211f41dd8c8f195504261a082fc81c749346588ca7193a0abc65c85c3086a0a3c3288c9509ea494464984e709de3274608803f184607b4106826703f61c4438a87250e3a1e4439887db195642c42a7855308fa169411a841108160a3460d80070212077407187430405329e1308dac80ef35546538077189e35c41598dad993e))) (q (q (ReplayFast.packedGroup 6 0x378c2168441084a108c6888cfc9bc70e8c612822b23121c5c3dd85c50a0e378a6aacd5518a50df628c837c8f3f172414b840f05aa183c3cf4da5820e041488e8d0b0bb633ba6c5c22b0a0e33a400392648747377c1d184ed09c6130c263912b01f231741e392251b4a0f4c6c5512b8982131c1fc511d898a130c08081070856342a681c4390bcd0e8e1d18d029bdb37b422d50bf8a3a147c28d90bf1a0544160c6867314a1433691381faa18708a40fd50bf898a131c1cd4caf807e4962652c1ef04ce1f6a239c64908e51fa602887e888e71304262844f08e5314e2268c531c2632942618c8f07a232ba858c4c3098e026c1e750998f7a1b348514c05892630126afc4451abd1fb602887ec889b33d4226508f806e1e327e5c10b0531396e28f8051043e081a226ce5b1f9611346fb4fcb87ae3f2a835c78f07bd14fe28283ab045614fa7e5c3d51b21012e02583769d330cf40cf4e5b87aa32ba70ec50703fd36e611481fc9b37384c6cd8cf507a236e2528c5c314a24212709c4c1098e06ee0dd83f88da71e543694e09885a37de26084c508e937b63ce87069bcb17142f44de3898213146d34d55888e35521d1c05f074534462738d109bbf131426389f89b87145c8874dbf89ea10aa6d6cbf705062d826d3d29708f1364e3ef862e9b030a2c6c04a51a20a17a2525c1370339032e0658a51149212b45254a51892e12845284271819a09c20e5ccf908a506ee0e581bb0a2e48946c2d10f01fd360635c858503ba35de6bb83569afb44742d94d77a2561d5a6b8c39d0736003427190629adf099c1034d55898a130c6aa4d5f8b9e108a6aac113084933e61b490b4991714f4645807899eb130c2638c758ace0f1a4fcc05f07391bde22d83a90c5d1bc6335817d0635171e7e58e9882870cbc87040cb93f2478c4fd40ada282032c0568143008a012c6ef81070b8610b4015800f07aa380c1e6847d08221e6437b85c6828700ac065814303d61f5438c86f50b8f062c842438780b2081a0a1c1430196142c05685c3228210b4022804b0056003c84687110f22104423e83cd08fe37b20a1c0ad0196450428585c3085a00ac84687170f7617a4339842d0b86142c015804b008a041c84687170f7617a433785e70a2e050c6f28627247e37c20a1c04b008a041c0858de30556379a056c0450096159c056810707aa37b2056d1410196159c2e1842d008a012c015800d015a377c6f681eb0a1602448c084ed0ab20d843c8870f0d96103c22a83871aa902b60659141008a171c0a18c750286142c02285c70ab2170c216802b06c21e64386840f0de20e1c05687d48de3003427684550742159c02283d51ca1050e02285670285171e0f581ef0ad237da0a1c3d51c05032e02283d51cb638240f5804b1be6041c6269141085a145c0158013001e0d8c1b08567079a11f437887250f22104420684df09ae170467284ff1c8a097470e808f219a092c36580cb1abe050c7308cf90e321bd40948187030606c43a585c68de34504022804b1be6041c01586f1085a33d22e3c5c70b920c1a6b2c5bd0b0213b42b2856321764afa6afc5271c26016472a4d57825210443c886f09aab0e846f54d1d844a35ba68dc65f091133e6283908c99cb0624840908c99bb159c1e54cd98ae60f3266ac2fb08f532fe23d861508e9327e1159188871b14741d480530719326628f91bc992714741d4853e8d9f41ac3674c7fa2ee1abc3a4835298eb1c6c3ea4c4f8c4a11da625c62123c9305e27284e307c60e7c5bac01707951cde19a90c28e5300dc0188dd28e3f09540bc8314852b042c14c871f2119093601d8301020a093439587250e721c4414c84d7211902360468c66852708340fd408d811a0af4636408d857600fc286908d0e221c94399808d0526317c38e8c2318d20b341078295052e13742e085c9041231fc02c923718e90a560f98c23000e042c1048c7f0a36147c1b485cf190614442b484fe8527308c1808293059a0aec6344293852a0a4c26f8009049909161668c68811b112463f85c902160f4414c83012555002e03d8077001610b4046803f0a1a0914163872918ce313c6258c6c8e531ca4286803f085a2dd464f8c17020a1c4438c87910dea04a421684450e6e36025bac03f0a1a423438c86f50e221c943948b752562324c18090c919561a740e08445091a323a5bac42d020a4a2a394c50d007e32646ab908d0e321bd40c68b74848b0234005807b00ee0914162850d007e09843944b75885a04a408384451abd1cde24f8a028e53308c6338c4f18d20414166820f03f61c4439982970b92111463f424580f60234005842d00ee09846338245189d096e35a83530f2e18aa124c7dd0c5d0236005807b00ee31bc1308d59184632840468105007635e412d908d09aa135c9588d1f0602486c14c82010e6e1ca4124425b9af2356465081050076096a046cc23257200ec0468d7903ee041412dc42d2595023601d81051846096c1dc400b811a002c5ba4c0f8a1617140fd82970e3f1ccc38843b987721c440fd84d709a60a5c38f820487731c7439983b884b7096c95a4b7584c231ba005c08d00f609840058c4e84db007c12c400b80ee319c005825d18bd002e0828c0f0a1a00fc1ad843d001631a4122c2b9197e321a005cc2303da0cfc1a08343059a083c5ba8b3903f6) (ReplayFast.packedGroup 6 0x9ac0d8536b803e04ea9b4c52f22cd1bde17986f6a6cf0da490989528f6b1cc43da52758c0e050493a862ea6cb17849915363a39e11ea9b0c4c907ed4cf699e8468a3fb0cb48fe52278a5e489a8fec2a323f91e2e1c0878b09954d7e29185508f171e2c8ac535d80360e7a83bd077244d4d6e27784f50b451bde0a0860703b21ad419390c122be1d543ce87df0ded4c8e09f86092645425e84b9202a6b318043405357a43e1d429aac4f70b454d4e0b8832d26a30a6c18c534f83ea0b729a6c5230a9d32f62ce8cbca64b075c992534b8d4a1a8c086813aa0f741ec67953498a620db477f424984924ba29a3c5df23bd4d1634d869f082e17d42ee53438a624bea9a0c04702754cfe02080869ea33d441d38f4a8493181c3cd8248a67b105c23d463183e6478a316c6310d0618b299dc6070c5d42d685a822d23e540d672890350756407a99cc17308514cde0669173828a45ca99ac14122bd4cce1799266a2e70e043079172a65311e4994847aa66333f47c0532f844a083470846ad8d5a45aa996c327256d4cae2218468a65310546254f1d8462085c1118f1ca64f0c7c92c532580e24c12991d2750c554c862ca83f8a63f1acc265531d8536422a98dc14f05c54c660a28458a62f459c8ee5315827e050456c53138d662cba988c2a90589479629891e4a61f16ac3e38630a61b0a6c1635173a2e60f82985c68324bd4c260f18cf4a60f0a3c870530582824ba4981d09702bd4c0617b82c8a5ff1ac429892fd8b561d3c88f52fb85d6489a97cc2f704714ba60a092e8a5ef0a6c0a152f58536050c979c1bd05c54bc609f82d2a5df123c244817721bd470629881e123814bb61e88e58a5d7448467952e98702181c22d52e78d6e132a972c121051e0b1a971c3ab07523d12970c53123814b7e0868150a5bb1824176862ea3831adc8e084caa5b71aec8b552d98232073296bd07b02bd4b5635b916aa3af475c23d52d38a420e4284dc031193e0ea4029909aa5a31acc967c15f20f618aa966c14f05c11dd63c38774a59700fc0fd40e381c61c42964c01901051d3e3a787cca58700c401f8e14a0bb077c265905d01cd0e1e2908386a5374a6c07f4161a3b210a20aec161034a0572960c39f01b609d295ec45508f14aee0ba905286170c2c16252b9845e085478e52b78d6a457a95aca0f05d22b72959c22d042a37d28afc1d922bd4aae02e8468a0fb37d410c8e069cc3182483e917c971b050409f8b8c9cab395473083a51c9d4a76031846507414a6e0f383f6a533182409f90aca52f017417152958d66076c265528b827e45aa942c727040d49ee2d083faa4e31d0416a519d801e46723bbc7770f1149be1c0911f08b61e6c3ba526d8886312a935d11f22eb45d42654d9386a6364c3aa526783b2410a932c75b06a5497e1c0845a8feb0f9483887f4a4b307848215257838a03fa821c6bb2272410a928c13f19e549168ec842aa46f0f9483852278c1218ba906c2ad0331436602f90d8a3fb05c418c51f98632045482951e58d6218242d5862f0f8f1f7c3e351e381a609d28e0c7ad0f9216aa8dec6510aa9467600b8082836706cc0df80fe8feb168c3fa83caa337078c0cc519387ca42ca8c7c03d088217148494c8b80be0e7a3b3c1e301fd1d8608282968dc301443af87670ec21c7437086d119154626142853c94a310e452842958b920a523a1c4bd0e85442e0ed910aa173076c85c50a5850a42928b1c1d722c5349e2818d26811b01dc046510588664412672c03719c94606282925ea2fb075c8e051498d7245228a7c1dd229d348e2918d22a2f700dc0fd5179807607ea3cfc4330f3d2dde2828b768aaf0a2c2ab5177819a463a8a8c33122f144ae0ee917a909718844254c99843e3262394c03f0e51107e30c841e864b0c94906511d8666466a874c1d322f91fae0f2919c86b70d6c3f547db83de1f6a3eac1eb0fa9410e35d90428893112487450578986415a884d109120e0c84445510986460c9c43450c3818e0774860913501cd42d68f98221045e381a858c05f21b54206282803f2185382629185250d4d0bd610782f485a718241694df78662378e12786f08133026404a82789b4f05cc2464da589e213a42a74d5f80c60e726aac1bd036a066a691c5630a1e13fa68ac529073d344603081cc9a1708b411991fc9a0f147c1034cfd87560e9c7c2408d811a31ba67bcc23042208346144cf5898e03540e64cf383b2056a425c44523c92126424884b09fd33be0e981dd03b225aa674c585018e1d643ab86ed0ef61f248a880ec997b166427f4c5d818e16141f045b582c606fc2da4c5385d60ba45274c258d66477a14bc5c5052d2dde1d291088f3f041c5bb46f3807642040fd447384be348a226d1df084b1e6c3ee44238b4a0fda1dece1319fa0f4467a8d0687471dc438c4153997a37dc2118d0b02a634542e183a3184a00c411585070982131421681fb0e2e1eec6d341538846342c1d18c250456141c85f852f02a611346298e0918ba0d84612803103d6131426184c7089e11cc6798241161a2bfc58581fb057a10143888cf70e1e0d142ac83bd2162351a0a9ce091b4a108c68583a3184a00c4115850719d2109467786f303f6054c38887330f221e7a212c3a3184a08ac6d28ce9055e33ca211c4231abe3452211c4c509860da485a8cef1aaa)) (q (ReplayFast.packedGroup 6 0x41747e550e188d211da82ec57f0d361a5419e86810be608ec4dc83fb003632f27e5cfcb17d209ac4b78aa50d360cdc11c82e505ee097c54391c3136218240548583051631643548a1d03ae01c48be86f90dfa1bac07381af018a487c5a14fcb97d209ac4b789b1154a287c34d833704720b9417b825f2386268c09f858313b647944de83231d87459c95b4c098516302271ec69b0d2a4d622fac29f0be937b609f815f0c121a6c34a86ff0fc618ac2ef868098b30a045b84c0985022d725f4c26b154a2fa2602c9d3050626a25f4cc1b04752e9e2b185808beb0afc16085f502752e8e0f084ca9743158c5cec57f09fd2e562548a1e950f0a2c5434b8da76600a24bec28312f92dbe08e842896cb38f41d38ffc967f183c1c081451bd92cf6195931096771a6c34f832b05364dc418c4ab380b24b4a4dcc0410105268e4d189b8954b16dc9c24a8785022cf24d1c283134529f61ca806494a71acc038916d035a417250fc9b3050627a250ec28b1439276e50f89c69357294c4ed89aa93cb29f44f24a538502294a53ec28b14f9294e1458b6493cb294c4f249db8506276a53ec28116d5287e14189a69363287c4d8828116dd287e4d889e692df287c145828312dd287e4bc8281143d294e14189ac947b004c01080c094632d3414089c49457003462c4a1d85022d3a50ac5c51f9527f619b812d033125561d292a891e30bac41f426b8b7209aa3dbc2e911e11c1e1e8867187ae3b0a135c26b017a078c2b193a912aa09ac05e83f10ce109ae9c292f9142a079c13593a90ac603e41f893552756168c50e870714a6287c5158a3d0c1212fc06689fd0b064de435a87b7063e0ce41958c0b14aa4d5c51847b780fe01f434d82630f6e428409e91f914620c840b28cc518151c1e50a83f1143a1c1a510c2e50471285650a83f6943b0b94602470784d6160c3834a15a75209ac9c28a1513fa293411c82e510aa214c2568a550afe0ce465e9259064228c495d82a321c128561358583143a4e448e08a208e0f4e4451091e5142909ae2b193a904d6079c38380bd07e225569aa9381275605bc74c85808e0f09ac1f8870705ee3012383c26b27520fc49c2823905ca1c1c4aa83f12702158c943856300fa01fc07c83f10b464eac9aa81e700ce1a6c2c182630f6e42848fc813d2482123c5438a7d256d2a1e5598a7b15222a9425d816b07664de4066906a94fb073c0af86f90f0e0c845a18ba122ee2e724aad35500ce1a6c55e8b6f172a2fa40e7813f097e03348d2816302ca2e9c195831927720c6a383c26b27524e14383823905ca0fc49c08563250e158c03e807f01f20fc42d193ab26aa079c033869b0b06098c3db90a1027a47e495b86b126f20a0c0af86fd0f9216ac298938d06422cfa383ca7d0ac609ac9d480f907e2168c9c0935503ce4a1c3db86b90e0d1ede03f807d0d36098c87c90a127720c62383c26b27524eb407c83f127024d549c2823905ca158c033869b027a06f42c0833904c647e48af828306422d12135c26b017a19c619b826303c64e1434d8239241a45d49b1426ba70a08e496a93a91676019c2c182e505ee09ac19c867112aa255c55b8b9126f204fc0af92b70df20c8439f8ba325e24aec98346718b064ea40338b3b25aa0b9417b826b0d6a0ce42bf806701f2098c8e481f307ee0fa48b5933d171909ae35a8a87027e09ac55b932d181109ae09f86090972076c8f092d10df21bec39f87b723d219c455f8b71256e09ac0c28706a5ab2cec9d4806725aa4e1411c539386560a6c38f52d5980e1aec17282f725162e528e4c13d22d52cee9c28b3b04712db68ba819e96774e4c19b80bd04c6078c9d480670d36160c17282f7241a43e409e8b6d23922cea5b6d2d516d948360b8920d06314e4e9d4938500ce160c9c9823905ca0bdc9db8b3b978e479459d53b983ea09541509052a76f078497091dd166d2cee1418b3aa73f14542c0539396da29f49c9939ea76b17cc14f82c0a7270ce434d8695094e4d649c9539fa73e2db29d9c6a50d46045496c53b184aa029a87cc6a50d464e748ba90f8a57705e495d51f984aa47e29c1c6b906a545d6050939c980b4e0c11c43afa2ea0eba55ccc0515714ebe0fa811920a54eb64af828311a14eae27984f90b45302e35a835295732ae46054c0595723012987c5310d624c3a9d4c5b9274f4e1411d539fa73e29f2545c32315154e9638e8c98950f2e5c54384ad1721364e35a8d92a747034403244218842177284ec03121394e86255849315654e7e14184ad16e54e762b68258a737078c05e80fea73314a41cd5257836a495a9cbc0d1272b052c0324a219442294a9c0c4e327012cde1418b36942b0a0c50a539385062d7a510c28314414e461418a16a6f3074c0ec89fd050627ba99ec69f2679287650e8a4ca67b11a499e8369197928761418a1c96fb050409f8b7c978f4de45e3538f8d6a1ae45e5538d953e4e2e1418a72a7132eec1418b46a70f2f0c1418b4896a32d441418bcaa70b143c9a64a7d94fa0a0c55e53838d4a1a6c35186951c124d349c0c4e50b4547b635286a30d3e0194234836923d94d562789354a6ff1a6c34a8680a6fb15ac1e5537b81aa0fda5b6cc0705062db29bcc28316994dde04b809503994dd6030839ea4cb49943d053738536050c9b8c1bd05bd4dbe2009212a6db) (ReplayFast.packedGroup 6 0x383a7bdcf7b1e86087c78a4f7b842208ac7bd4b6f8afa0ce45b750e18a4642e6287855096df2dbc6294ee595d20c845354ded96520a0c5674d7d9afa0a2413e88ce9afb22a4141889098a71a6c34a8681180f18049164b93804a07d409d82c696df158c0f38e3d26fe17e412f80f307e22e4c12f91e3016a02ec9aa93ab16de11da5d5cbab1c5638941d28e22975748041d483ab1f912e96563828315f12e4e29491e30b452e46534832115cd2e3617e82ab26352dfe58884b114d52dbe82d91ec96db07d45c645db8bb62dba560c6e303ed28de7dc8fbb074e387a4c0c6b71af923c623d932b08f11ede17693228c5b1ad431683568613314c56082f31451058635286a302c10a9647887b682af055c4c083090676034c31885a10b3e1a6c34a869f017a4e6c131807d00fe322c12882a50d0241441b485f921c1260651b81570c62165c34f833904c609444c082f725f20b840a38237172617e49bf4a858d720d5a4c0c157146e0ce41318251049e034c31885a10b3e165c94d807d00fe0a9401384fb0552260411a93850bf20b024c0c157146e0ce4131824f0c62167c12885970b42034c94d807f00fa0a9427d8027055242e411c82e507ee4a6c033858303ce38f49a58bab058e177c4c0891b10de210c46d86b103a637b2478c2f311e128de0ab8a2d84be478a4c0d30f110a12c449c41578afa055a184c33b1c7909ae5168ee482af1a5434d8157067609ac184493783b20562184c157017a0cec13181e30d364e1411c920d16d9055e34d86950672055c135c5f90d01055e2bf826b274e019c91280f9126e0fdc0ab833904c62624184898100464e720abc9fb270a160c11c82e502ae28dc35d8a4da27242aa51bca4d12b6245c8f288e8926f0ce42bf93a701f2098c912826b07e241c42e345ad822204ea0abc2e50afe0ce42c183d902ae1aec85587570f9216c42c182e521562e942bf8a85094624da0abc9fb0b06293435c83570eaa1d5c5d286fb0e821f242d68531122a2dfc51b8cbd027e4bc42f992e502ad29366038b91149a1ad409f915c950b0b9434d86950b061a0418f82b713f61ad41ab87570f921d543ef8a8508a611e420a93a0a1731a5434f82fb1d853b061d38ec0a15b1adc891505d83c22f5e35d9130926f17cc3008bd7126e32f22d6c6b90b59411e34a869f1d8717e43294c5985ee4b325d2c7570f922e9435d85b109562af25d2cc07156f1ae42d84a858d6a2a142558ab70b5a14c42588bb8956f12c45f94a85a4b21ad45428a9d26862ada4fdc1e103b2074c4fd4a8f974a0c8c1938a8e974b2e941908aba97df11ec20c8478863705c4198831a97d30ce412782a321e92eae44484b112752e869d982a8972b167c2f98ba0854b0ce434d869f00522e842f982a5058e044c2ee4b939b4a414a560cc5317251ede3db885895272b04191832715252b06560832117552e1e52182e9170d2cf659e82c893cb0a2c62c479789ce0aa2316c7970c5926f6041823a931307cc131473782ce42e22fac05904110c2617b8b3a803f16e45f4826b003e26c44b785f506120cf44c489e503ca1cdc0cf917504c526260eb931f0f561f7c359833d208a098c0f9898113460bb4913931692fb050496b91de8613007c4be81e504d641145f4833704c6158c0f9830904b22e9c287919d047525f600f8be9066e098c13589e5136225bc2fa897d131249048ba8c590d36129424a81a1091e04dc5f74989803e0cdc5f4826303e609ac4b789b1208a1a6c8fe93531a4641724bec1d70b064b8450e45f584d6007c4b7904513622fa419b826303e617d44c089a312fa27940f2873716d9260617b93b51a464be24bed0450d361a544be85f30d0125f669193168beb007c19b8be904c607cc135896f208a26c450f8b9513ca07944be89a3061217d44de81d9064645aa4becba70a1e4be22fac26b003e26c44b78be9172a279419b81e5143e098c0f9904513460c248238ba70a1e0c8c76143098d3648348fe8d23047109a609b81a0821f139c5d3401f821e2fa41359045003e09ac4b78269021e09ac4d8828b18b20bdc59d81d705e60a0453d8b43064e43043a88747233109a61359045021e2fa4134801f8d3e0bdc19c8263269e2cec2b18259001e007c97c85f51a4509a6135896f021e287c13581d913621ad417b8b3b13020c244c489af137a0bcc860874904d10c2613589b112fa0bcc13582f7167626c434f90f884d3059432b85830d3e0c94184828f04d2422c16f89ab027a12f430390aca3331a7c17b8325051e0b7287cd0470cae26040ec86b521821d543a887530df61d1c3e18325051e19d416f85df027a4664162410f84d6043c18f896f03b226c48b589a2821f09ac4d8896f1346043c87c91a51c7a0a0453d84b116b9469613589b112de268c08790f903ae31641408a7b064e45aa87cc58305da479450e410fa1f209ac4c4896f03b226c435a89a3027e0bb434d916b064e0c8450f89bd1c7a274c0918cf326461be437f85df0e7e1f8c97892fb051e14bc087516b8c120bb46c9852f1d8543e613589b1134625bc176858323ca276a087c2c7063208ec021810f02753b0e09f82ed1d85417698b89a2950f17cc16349a3950e268a511c28114452fa62dc8be897e312d424f84b117e12606191832713013f2e00c89b897d32a941358be9208a)))) (q (q (q (ReplayFast.packedGroup 6 0x63474a41ef83de023c36553f184ce4faa866c50b219a3dea9f7c1070872170c20853ed8a2e49229f5c08f250b4fac26a84d3250a092a9f5c1fb01c61c4426d87250495038e07181faa7534ea485793aaa7d305cc0f2819ca7bb078c05e819e82f705ec9ee53cb80824f2a9f3c66309fe0f0c2474da78b9a173c6d353e582fa19ac18c53e38a4e496a5c7c56b171d4f8627584fd0c054f7e5958a0d15b60bb496753d786ce14549eb53dd82ee00a2730c2ed1cc12f962938468892305f42484667897e12ec5f246638cc6199c27f53db8a1610c43398f7a989f10b46274be181460f325e9c4bf097612e45f0846b17a54f66009802502754dae007936a97cf149430c84fe97cb2f942f08be6a7af159c27f53d5897e12ec049856107814f4e00c813a852f04141668296a7a312ec25e85c308154f3e38d93cda11e33429e5c09b0051343625f84bd1a194f2611491788ec71d8c9e3c4bb097a041c20652e380a60e2a149c50d052548ae0168078a2af1c6c64f4f9d8682185c3534f518aee455a66cc0a519b1381e30a86529c033e747d183a91c2937fe6ff92e31ea137fe7038dff074a38022ebc50b2455174e2eb85d30d4d4f1630c86a70bae11a29e1c4311e9143fe28b906281af337483880d704f104d62e685cb0d4d04be097813521fd4f06096813321fd444e0669112a77f143c2a753bd8c26184427f53bb86ae06b43aa86fb23714ee618f82c8a76f0774174919f22f92e762bc8b9ca41f077490753b383ba01bc143920fa41e03b29d5c28b150946e60eb91b8a243448454253a98d6e48129d3c54d04814e8634585b2a73b0bcc855539983c6066a9a5c19b0152002a4c5c98b15a20a044ce4c059812301294fd29f269608a410e8f10a72316148a1538587364e649bcc52b0d4d4dc6704854ea6c708dc2aa49db943a276a5b2cb6520094d7e1d38fd093170a2c141898aa43b09ec2d09398a08310bc21d9040a35b48748d6535d933e0a2c5974f77841a08847bb535b8026006c042535583ba0d5281fd03f08fe41029a9d20f01d54cb634f82e08c5b0774316530789de153a97fc4f326b94bc62c292fea59b0774073913506a54abe2779374a53f3efc9968f24a3d734e48c9d2af1a9945660db81bf017a466c4fe8133242129360f08a4ca2871ae48a183508257143421b8107247504960958003024944f6293855099db07ac108805119da07da897ca59050629aa835c523253d29761918a5ca08f062c0c78ede9d3b44bc74e4f1d8a2e16026f6c0a5248247ac0144a2985de0b9c5144abf86462afa5b5cb6b1bd935961418ad298a70bb49784b958b1e45625b7c65f227915ae31092cc883f15ac8c941498292107a39ec4bf20d51a8e0f8873c82c3143c6b2415782ae438478e90470672055c5b78c531c7a11dc1f880f901ea4d4c8e5857d0afe489466e937f0be62dbc98381572622472c19c8f1d0d4a1a8c34f8263259a4d54043801d216e4aac5ca816102fa4e729aac1571e3a411c3f08b6f262200545ca9355209e3abc75483a51d4d4d5e7df8fb9074a3eea9aacb4f0b8d4aae02f92aaa6a70ce40f38c5293032604973534b9ed6083c797533d87d23452997c2bf0cfe0b12870c5b721c14cb61098f6094870bbc1788a42a657004400c8086a63f148c2898550a62f250c4a6840312712fa65f4859aa623004c00d8086a60f017c68a4ba584a2098a5a7cba5051209f45a752fb8d361a5419c8680a5cb010c9a552e18a2e489296bc15f22420d3a96ac49f09562fb2898c0a3090605fa7edcb41064229d2135d13104d63f6a916cb7f1f8d47a68f48ee908763b828f4c43f087a3f42793c27d05122d725bfcf2704263d8a5b7c5b916dd293e1788a4e96df3c740ab8b6f245a079c96883f127024d7c823935b067238f434f847716fe1fac828904b0ac605848fa846896ff3c740ab8b6f245a079c96883f127024d7c6fa8f1d02ae2dbc91681e725a20fc49c0935f208e1a7c19c8e3d08ee4b343f0858323d24dfc2ef92d516fe4b5c5974b7fa61e2dfa96bcad305064b4a96acba525a947a68f48a5ea5ab2be4969c1d323f93c7619c8e3d02ae1a7c9bf85f908ee0bf40a78f1ca5a3034c07f522d8672314a78ed1f705f92dae13e828916d538ae78e8e2aa44f2bec1798a06a403283c1418a0095bb2b0c1418adca3fb470c54251f9853643d28fbc2af05c547d629483e90b4547b68e19136a3d3296c53691e514d547866e883ab1d4d477e7df8fb90756387a6eacdd5074a376a81dc3ab074e40ea8e4c6b10491470e8928ab69727004c5c95103a206337272fc43b085e397a8e0ce8104223a3a6e7cdcf0426376a83ece81043e39ca528c18914a13c7678e932f20f9469656582831621459665d850d007e45927adc5091eb546667aa821f1e313bbe7758ef1086a3bba8aec2271c1516b616485ad0581424e21a90929beb342c7088e071bea08746fd4e11a2ba08a41078e10a2bb457471d4d0b9a1647d28bac22b23ed45761098e0ca273084c68250f9888e1cea82ad0550a1614347e85007a1f2110421b9006a1f33ff421c8ff8a19f433c6f48def086a37ca867d0cf088210dc72f50cf9c9e10e47254e2ba19e38ac87c8df8a19f44e48678f10a27308ac1088f6aa2633f6c21c84411f9943e611582131c153dee2e185e89c1f3dec7218dfd0426) (ReplayFast.packedGroup 6 0x457c2ef93b880af017c8e5933f00ae00ac78b877513f20fc423c477585fa18849568b8d0d5b0a6c948417982f24ec22d4c77717290c366b28b2e830f124c25584a3154d015e015852721ed00ae356913d00ae0b94015877507ba1ab407c805f267a377c033864f010e4754021830d04c6061c353940f0cf2160488883f128222daa186c05f010e010c8ea830d030f002c1e9820280af1dd402b402b8eea00ac02bc6ad00ce480402b89f90ad62b74a09846f16d5015e3ba86ad2402019c1f88b6b00ae15aca0a405787e20f7402f83a109c613b42c086bd0ca617dc23a402b80be00ac747877500ae3a3c07c8e7d0c4a31e4172805f010e47540218ebb1cd619243278ec5061a11042eb85c51d420aac13140578eea015c0c382e501f2472c2d4864f061916a619f825d25210c368e581f307ba1ab407a80fd00be4cf46ef80670d4e15c418682590626502490081cd027a4b6c5b583f1222216021eec52b0c2a496a186c571061a09620c3c6ad01f2017c1bf91d505ca4804131831f030e0f741eb8f7e87bb099c1eb8f9e830f2b442d385a903b24e0c3ac87af0ef6132c1ee8acf07e22b2202bc7750d5a038402f8f891eaa36dc172808723aa010c8148f090526143438c86e500ae3eac0c3800904ba405c672836d169d061e058818904ba405a02bc08f04ce4a140588ad100ae01540c38189030633149c147758eea3a3c78c4f179eee4ae479e4e8f80be0f8c1cf84ed23960f2a015c02b010d1dd674787751e2d3a3e02f91d48eeb03e43ba4e739e2e3c643bac3d30eea08349fb47759d1e089473946ad87e6444491283f513f211b486c806706fe15f43568775159e12a456a4775969a2bdc5828b0f172a1dd4a0c4b4d8952128c58a46ad9e2e09f4356836d16a6285c5a686af05de10f488546ad84fa286c5b08b5b05de1ab479e813f05f22ce2a0cc36d0759505e2408452a82b2b74a09c13f05d24b6aa08d20105ca4b6c09f82f915b9503e2b185650d4d5036256897aa817201c140888ea81319841b2918b0d4e14ac5ce528989c64a229aec28926b9501e57583231665501614389e8a8070cdc0d0497992f2283a5d4caab17e612b45fb4abf8ac615a48994a91957e2a441938ba8957f0c8455f537da3524df406b5401866e0b1a981c60f02824c0c8a94979850e25e29aec96d0516283a6f6d241065637b24f3d35d05120a1c4f349d393a60a1c58853ffa35241c29fecb1b05062b329fdc27d050e26a278bd3fb1e2e08647a553fb844a08347c04f199e3208941068f889e333d5410c8f1884a713d412953f784323a024d7c28904fa0a1c4d753f381aa033c1e54f3d9eee3c4c10c8f3c9eef08947bb53a18b9e4f5a9b7c0b726d54c6e2cb801e995f143465752df82824c0c90a52d981a609ea956c6212635094e12987ee8813014c1b086cd0d96102491e529389de139c2a7528d982e0f8c831800d001e34241cf420784ce081a22cd36f08b14a0689a80e8a49f04fc9468c52a47f074405790a4a33f0c8489d519185d20a0c8fe515d85d2465284dc22b2135446e144828b134143be2288202a11b143c91f507b84ce396a7adc4f50851131626291909ddf17541544d9783ba365a6cec4e70b01365e14591ec97d315fc5f44d8d954a09ea6abc32b1bc503be0838ce509ae355a074c0e9034e03ba6c3c6b10eaa1d5c3ef87c9274218ba384c13f0e1135e619c8ba6983f308c60f82171981359e0de831898bb077414580c7223631726acc61b053e0b8a69cc20f0422387a68fd15d1ec1333e8038eee994f05740ec919e99430cdc9ee4c9d8ace0f3262ac27d27e502360468c5498df4b7c0e64c3589e613ac2a74b358a0a3d6a371c037211a1b8c0584a7189f213ac2c049a589ee13a42c046cf89da13942a745598682051c96c83b98c2e0b7a148c6b5028241ec99d42078d9e081a101c5591a720cfc1a1820327ee15a412f825918de333c01b8c23041a07dc38c86e5031e333c01b8343067e4fdc9208d8d012202c407080e5233a30d2123c51f0a79080e69c8ccf0ab20cfc1a182471a3e49042b4825f1b1a0964637835f01220a441019280852300dc611820d063e0cfc0dc8343194243bc0c481f714e20c8c59a8a7f051615f453d420398de00dc69c8c23041a0ab46ac829103ee0ee438880070e3a080a148cc6f006e34e4611820d03ee1c4438e87330522269415d85c51b390a46611820d006e07dc1488ced186a2cd4070919c966b1c643728321016126966378d3918460cfc0e481b906862b1414c80071a0e365c11a8c3501fe03944d242479a72308c667820d063e0cfc1a083430486098c0548077001635641808b35059a359c15d8d9d0a1617140fc87110e4a1ccc64e82468ab334e46118d7904ba347c9fb8559186a014410b826118de4ab49f58cce8ab334e46bc855904ba4fdc68f8c2304c231bc667924f006e08346c687db0e4a1c440fb45599af2365c1308c6f252634e412e93f71a3e333c84787110e4a092c2ac87db1b1a308c01b93fb00b2361c38a873104320ce46538c1727f9329e8ce8ca6a7fb038414685a52491493e9278ccf006e4a4c6118d3927f601649fc8d86a7f7347c61193f7041a4a129fcc3e321b144f6287913ca7ef308c1338d1ea25b191489653f583b207744bb53378b1e4cda9f9c2e704023d82823d0471cca)) (q (ReplayFast.packedGroup 6 0x59c3df44e1910620940b389530dad10160028c250d660bcc0a08607097a19bc21683590d6a07640af92cf25be41fc37c86fb0dfe140c28e879b0eaa480c1ab84051ef61f443e987bb0e3a1b442d385890a6e0e942ad84e10ff60fd43fe455b86c60d9c32c87b90ab6162c1c38f7e8b1314741ac92a90416252c3fc870f0cb21ee42c4890a8b4f1ad430384bd06b214c42d3868f0cb21fe42704005a67e181c25e86b30cde10b41ac886b0df21bec37f879b0eaa1f8c9019215080a014c67980e105e61ad40ec83570c5618bc11885030a3a0ea436a85e90fa21f5c3e986df0da201e495480050b0a1c3c32c868e99e71e6c9018405242a181c337842d100a1ad417983570c5618bc1188503075217a43e986d125520a2c40b486b8d6618040a0836306d20bcc679812108a51efe0b1816b10d6050c97b828f18a6219a36ac5030daa1efa99fc6b3257b0d8c1b48601222140660f180bd25a125762c38585107a3eac4224805839e075c402478b8b1e1e2a4a5cfab07e635f2359c6b312ba406444192bd126a252a95ec6b3203211f499f501992ba406495e89a4a53f20b449580c5253d469e19691a6a6cf2e9c1f64e53908a0504491447f86ca0da423f8e52a04313ec27484f709e20da442489451042250c49f80710a62408281ac36306ca0d9c81a52bda57a0fd44028935093a208a95ed2bd106a24d424e884ca57b03841f7801d002a020c95e8873126a127449252bda57a21bc49a849d12254af61b1836506ce01c495e83811c8e0f4472852bd88d621ec49a849d127d49de1d98e5092bb1acc25a895d203321744b482f30d6a406441883f512ca11ac48f89490a6209241f8892ea03326941f7892f10ba247c992846b1291254e06380c520310b0e14d82c292130d941b488dd1896248a359c909095a1acc1b1836912a6444441a49538d660d8c1b4895322222222612c4c92579254e4a986fb0f564a524a9c6b306ca0da46128c4b12a5309615281db06c60da42298121026e056c09f886692a7132423c49098d660d8c1b48453026e12ac44646b389521acc49a849312a51ace254896910ba177c44686b303b60d941b482f3121218ac612860924ed24263f2875b092e0d4c9b383211211230e1b283691166312c46153df86ca0da44508c4b112932c62c78cb0a7731aec357895ca763232c14189568533172414c52cb86ca0d9c1fb83ff245303541f651838d5e483a830c5850b0e40664938fab11951d261e99018864b1d2419241c383861a9a386c50d25951b2e965843524510a66085830105324184864441382e20c521dfc4bd0976104a17ac62505e90e160f580370122460a1c1c5c30a1607ac01d87d5020e1c4438d8791081e10441c183850e1a0efc365533f92ba4c8e24e894aa57300dc9f54d6791420e0444e42db85360b7416d86991acd4a7e7d588d29aef1ae440c88010b0a07646bb45f58a4217d293bc8f5189625228e0cf17253d41f683e822b238140de1b28369027e05044748c4b1281408e1b1836506d2408c2179036a3bb255c24b894ca3ab0d9c1b48d1aa22304dc22950f785360b0280dc36306d2406c217900ea087093c131502188fe39727d5c5a106ca0d9c06f83ec9f3f06f40da819c9eef3ddc143827d10193dde404828111213cf61b283670b2a0fb278cc0bd010537be25184991295377e39e8027003a0d8c00a83f51bbe20144378083106a04ec0388def086610bc6f44def86c60da46f7843d1c953aee1b68e6b1d1e12644924e8f8702126449f4e6b86c60d941b4902108663bea6efc9350afa207255bc499122524d60b991aa903b12bc24c89528e7b21dc385c70b02e624cc39e857d1bbd1cf639e81d9108d1cf638581bf12723aec735893502e624cc0b189a5156e20741f8892107661cf406688bf1a2b055c96c473d9d1e1cf255bc70b02c605cc49984bb037e24e475d8d151d1e06c43e6828b156d3aee1b283670b0616141f689209cd71c2c0b98e6a9d1f35944234d1586ca0d9c06280c71a291c2e8d589330e16377e24e893c8e17211c0ec8e8f126a07940ce81211aca3aec8d5893309761b0478488fd02d63c646ef86810d361c2a6efc1d906ca0da46ef470b8152097c2be8939017a207414590a50e1622fc06182789e331ae42be89389e13050c33082b50d0135961b28369027e05046b2472381be1c8a762c29b07713aee0cf81e5126a3a3e8d58e6b892624ca6efc5df0bf224ec179932324ee359646f8c4b126134564908723117d339630b82dc998b05b4096819c809745a4025819a95bb050437d879d19e610cc22b45b58646195c2da430b86160b22015c02b00be022406991a91a2a09ea553c6a709021dd2015c02b01111dde1f18cdc8eeb174c214430d85022b1a02bc281159d00ae3bb805f23964cfc015805713f21dd42b587e103c2410c18f92a32522098c02f839f0a5634544fc84c91bbe03f407a83f70b7e1a9c18984650399015e1f987770056015c02f91cb267e019c1bf9201061a076c8ee933315ba0d1455392db25be04f49fe877505c12b4614d82e2954f14ac310925a8eef017c043804323964cfc015806700ae2b444fc87750ad61f843bb83f524020c3456e813f0c12076435a8aa68eef1f845958a0d15b61ad40ec8609027e1ddc9ef4ad187e20fcc5b5474f8e9e16aa553d2cf0eef) (ReplayFast.packedGroup 6 0x250c09e802312ae0fc4238892912720e041b685a924de3f247a2901f204a182c306828d076a142c3da402380ce008c27b86bb0d9609647d5926b12511b2e27484f723c6233c3c589290286055c2c046b38d7a3b0a32cc2e905de22522dac0c721ca4812270cd391a3d09c613884e105de2024038889a89c316d4138801d002a020c274836309e20d9432c85511afa0bbc270465984e216d400e801501060b94002836506d20ba41778f77112a226c7128c4b05a6359c0e28f3c8b6b09c400e80150106059c00284fb09ee0d947d582e903b20bbc86e889511324f7c404889b097e031c1c0814100e230f462e88a90d86165c7ce8e25068a390419b833910c219b4458816503621d2c2da91aa87bf170c36543b387563ea219ac16b02ca244c49a886e84e30b9400e8015010608da0b3c36706d21244174865911ca09c4408833511660ecc47486bb02ce48821d9c2e90cb2001423788e104e2059c408836906ce1244472833511660a0400e8015010611c446f84031c510cd6002801d002a0d941b38fab11ba0cd4237816711c2236c041838124ed0cd67d583f884e30da41b3849105d2196447284bb05de0cd40ec833f05fe0b940028027003a1acc46e827101a6446447683b311d2130423781e702a2238446d81cd0282449c0b1878e87670ba432c836906ce124447286b311ba0b9417782ff066a09c488c88ed0b0a076497387a90f0e0ecc1ef4271912a0014459827111da115e2a6823884e31acc46e81d9000a09c4474846f11c2236c0a08381224e1e243ce86d508ad09c614192e70f521cb43c3911304e22e548c685f50e4e4322359c3f1092623a22d3c08304810cd60ec82e905ca001419a8fab0d66031c2d388dc8d671964174881106d20d9c24888e501860014013801d0d6623a4260846f03ce05448e2849f10cd1b56238840311bd1ace32c82e903b20cd440891191f564d8232cc2e5000a169e14d8ce4866b0b9400283350c2e19649b985a68cb3030c1b28367018a031c36a88ba8b4f0cd417285a7066a030c172836506ce12a432c880d0d661b5659d83ec8cb300141b483670922196435988cb118e11c424d88be8d6700141b4836709220334493892508e2126c490465986d20d9c24883f12645169e46b8831019a24bc59d8142866b22cc06280cd102223741f9814307e223b42c18157277223a4141912285a7185c17042a588760d941b4842f2071001616986b30b4e0a940028499096216246ef91d512020cd443f45898b1212bc32c888c8d67169c15286b3134a475424c89008d670da41b384910b4e20742d3832f06d20d9c2488499096237bc43f86c103ca05c4784819c8d1f1a64340455b8ab63af22d3c2a5000a23f42d3893d06d20d9c24889330d1e127c43b468f866a1c2a2d3c005054a23f41b4836709221aca152c2a50d1e00142d38877126a1ace24e89328d1f12bc152467183ae1eda152c5a7054a2234002893d0cb324d440e45a7800a0a942c4c4b5096224f2270cbab11350a968ea82a486030ce416442a5854a127c152800509321cf419e8876854b15f44a6800512660a941b183691b4a244c2c4836d0a621384816825f04c210c42198fa3203640c49a48301056a3f8a2c4c94d000a24cc152836306ce3694489836d0a62156e1ea902889c325340028933054a0d8c6d2891306da14c475e447f88064c62202c5850b0e24247d588c287b741bc64942d3800a11ea152c00512760b4c4b482a5129e24d4259888885a747544a782a5800a126449d4005800a0b4c41686b323aa253c15283db080a256c35d920508fe234c88e8497111111fe00282d3105a10144ad86b30db615f44b044058d660a941ed8661063e1b049ac42a5800a2164169882d03ae10144958fab11a60a04152895b07de258448e913700e21d64376875c854b0b4c0028405253e0a92202c00505a620b40638405054a256a202c00505a620b442c86b323aa253c00e801506ca0d9c2358945123a020c038838108fe3942152c00510b21acc8ea894f06ca0da435d9259054a312c95e89450e6e22221edc0050d664af448242d3800a0f6c4ad82d311a6345435943db800a1acc8ea894f06c60d941b383f507e211ac6d2891d125625141d98381203e40d407c83d71d7d0b4e00286b323aa253c35d8ba30f521e1c169828312c20fcc8bb892a85a71acc35d8ba30f661d6c002885903b60d54855831f05ca0a9430092bd05820a6c482416791b601c440840058d6615f400286b307fe055c96540058d6615f427b84f1000a1acc27484fb08d6212448891d5127e250c6d2853102ce00741b1801506ce020c1f880f912460ecc338902882cf1acc23589111b4a475449f836306ce059c1f88923076640d472c83a72051059e1b38821204201c472c414386ca0d9c9144005800a4cfc41a86b323aa127c4264005a67e1acc8ea836306d20504300800510fe073c0a186f908a60484179815a82871acc8ea933f000a21fc0e78141097a1cfc3cd81670dae058c0b2890125ee050c472828f05da0b4a0b3c6b3000a1154061847923aa13a41b2836712264ba449283ef07da35e471e40058d6618040a0933f0c0e12f41b28367184a001420288050d6a0bcc95b815f25be0c7c37c86fb0e7e13843608e3d0d02195433087b902ce1b5c06183db07da23e4190887282cf))) (q (q (ReplayFast.packedGroup 6 0xa9400283650c921944344891b1136210c46d90fb00d601a445c8201071e3e141188f66871f246c87d88b907e6242c15288db04021fe41b183b5076e3e04281838e876f0a9446d8201000a18941b48509071e1a0c7c6438f8402008c00286250a3a14e411887bd22261b343979271071d0ed6002862506b20d8c1b383691f163e3c7c88f83076a0edc28e85050a721ef4204870e8d13001432882a506c60d9434483f321f60fd436a870b113a229444a8891266e1b6c450470b80ea20f4100883e8dff00146b388a50db711b4251889e8dab4cc467e83a91ef91a2642a807511510a9600282f9054916a634488390b52210a365cfab07e63dda344c689102e01bc44d468980ea01c440444918d762932152c2a509221836454885500460074274836309e200541b2891b010e154403a85891c65124615280050c1a124416945a980e62002248c1c51e7a0d941b48c4b21ce008c1b286890b5220e4404889b1ace12422d4c02306ca0a1c4108801103216a440b4689a1ce008c1b18365146e387c40b889b00de210a306c36506d2312c1fa8475000a1b0c30b85fd0c1916a603a85a88d07170c84945b5a356208a248c0711c690a96152885506ca0da462585b5046e250c0a081d9004600141b2836706d2019c0af891b0df21e6c305895708e20fc4494838124be4004341931722be124449a91d51521182e01192da8b6b0a9400e80151052020c152885506ca0da462589430282008c2da89570d7645b448d45b590aa008c002836308e2246c49c816700e210bc71945a9870238d2152c01d002a0a94041800506ca0da462586170c1617f41fa84748b1338d41d28e3a892f008c1b28335874e0eac801416780460d8c1b2836920023fe41d38e3880470cd40b38023000a00741b1801506ca16d42c4854d1756125c0414589803a00542c4808301f20cd41b183670b8d162600285a90c8a14bc011885512ba1ae419a85b30b121f3434487af17462142344c335004600141b18471108e10bc32cc4311fa116d619a8167003a13a41b184f1002a0d9404385b50aa22eaa2dac005004620e4173883f0c2e0d941b48c4b0b6a11d42fe82e50d8618362de86528b6b13dc278802309d213ec1b2836910720b9c41f8c4b1092059c00a801d010e00141b18471108e183432c83ef108a0e042da46598c1a008c0028471108e20e40b38015003a021c274836309e20da42a888550a6a39342178e5c8c1b008c0028471108e13dc27884e909f60d941b4883905ce20fc625884902ce08cc039880107e221141c083f50aa2408a2dac36d1c8d16a619a816706c60d945d54589866a059c1b1836506d238a47e983a71f990ebe2978baa869b021c5d54335866a0ebc011828710710cd619a834c875f0cd40028023075e153417283b1803a00542d343af90020a2c42a434d804620021a5c83904fa20f219ac3b100460cd41fa88390512215219ac3b112960d341a58167004613ec27484f709e20d941b48839108a2144117822d05ce0ebc41f838106690ec6002834502ce008c27d84e909ee0d8c278836507623eac42284970b1211bc2388849108e0e041b692872011162601183b1092e12967d583f6892f0fd42be8851095221721d8c02305ca001441e828308ae215219acc4b10910c1e40b81dd0d76132c2da87ad12161bac7d5875d1171059e4218023804600140b3847105ca13a427883070aa20cd430b86b305de162444f433580461962183c3b102cd0a969d3800484e300142388027002a4e6c09d82a51cd5059e0b382e509f6009c13882a9094a0ba4183833484e3125c2d2827102ce0b9400284e909e20d941b482cb1896185c23a85fd03b20bbc01188a50aa24f7c44d88990d66194c97388b10d2a1ea4191865702861d1c3c38bd721ba35f48b7912680470b940118236892f0b94002836506d216a4625861708ea17f424b82ef12ae182c452449783b60d941b485a918960b2c011827102ce0b9417786bb092e22a49ef889b11320fcc0a08d6721ba1e2c5d188910f561ea406985970f3a1d1c3c3925f27361a24345886107c20c848b74497800a0d941b48c4b08ea17f430b860b134a001430b85fd0c16475495e894d092e2212305c6c30a9a194a2d4c02305ca00141748659274e23b2252c2e911d1008e172801d002a021c011823887630fd4138433585820ce419b860a860f00141b28369180e17f423a8c4b11d223d425288de8047005400e808704e20b9400282ef03b20ba4033816709f6009c1b283690a5e153432280230d720ec418385a905820b24154812118960b4c09e81590dfa1bec3bc87c90f560cd426590610b6516a619c83370b5223a4305c8f5095a219a2d4c00506c60d941b48c4b19ca11d41588452866b0764265894127623eac88f8926860f1ae40ec800511ee236c48b8ce505a6132c19a828f027a1eac3d486fb0e8e24dc09082c9063e0ce41838657123d0ec6172816704e200141748015003a021c0ec82ef0a5e15343228023004e11c41d888db05a606f42d49301194204ea2d4c33913490ec6002847108de1ae417480670b5224c4202836d0e9e0ec22d4c00508e209c41f882e500ce05042d4892106da0ec43be8701126e048409182c9066e21ca2d4c6b900ce161497e4023800a019c070835906c60d941b38369123623b43fe8c4b05a6) (ReplayFast.packedGroup 6 0x38fc1d4900e802b0e9c1d28e42800b0d94278836309ee13a427d8005004601a404281430512005400e847107e2210c4228839108e0bec1b6846f069a212200ec06b003900560358015003b01a40a185a5094a4ec200ac16704e6009c49a8085000a0fc4237806902860a24011836306d20054491889d124a0db417d84031ff100560b38273004e24d4042800508de01a40a185a5003a0054747816b0c920bec6be808701a609c20b5c02306c60d941b3816a84e702141f8800508e211bc03481430512008c1b1836506ce24c4490889f07020bec0b5cfff07a23fd2013c027000a11c400a813b010a0fc4237816700d2050c144802306c60d941b4816b10f621cc430838105f63bb480084371fe905ae0b384b3024602141f8800508de05ac8ea8eba82d702141f8800508de01a40a1828900460d94497894911620e0417d8eec82cf01a40a1828900d6008c002802706c600541b48917113611c417d890f02ce04ec4378ccf096617e448f416780d6245c0028471121e24d455b4143810a01ac0348023000a050c48b846f08e22444421890f0282076454287550df6056c090812310de0cdc8754143800a059c2378143010a01a401184fb09d213dc1b184f106ca0d9c0b5895d108a21241c08273150a069c0e99173106a20fc05e82f91d523ffc1e98ff484e705ac034895d0d721d5c3e485b30a6a0c1c41c416b80d2008c0ec8a850eae1f243aa86fb000a059c238846f0d8a021435c816b194e057c1398121027a05046b2840511c2048c2d9861705f20b7c43d852f0ca60acc875416b80d2008c0ec8a850eaa059c0a1836306ca019c03a8a37000a11c4237802305f6359c4508add113d059e03486b900d6008c002836306ca418442881d9206e2a143aa87570df61f240af85b300ea0ea41d588a505f63fd20a1c08500d601a401183f120c247f40ec8850810b01ac03485a50046001400e801506ca021414590450512209440b8fab101211bc40c82fb1042020c12083810c8a059c71a408580d21ae4011800502863eac0b588171216031c6c08843241e4ecc29785a905f602120b5c1431f5601a435c806b004605ac412892703ba33a49d5416b82863eac0348023003a0d8c00a8365010605ac1d78d7682d7001423780690d72008c0ee93ab0eaa33a437d8e53237221120a1c0690d7201ac0118143122e20944a9920f00e221420a1c0690046001400e8363002a0da423784710106050c2d482fb054a19140b388431222243c40b81d90282401c97593aa82cf008c002862506c60d940b38b650b860d647fa8f3b006605ac2eb43598b86008c002862506c60e9c79c80310862175a152c3b10b51050e002836306ca0ed432882fb05f22eac705889b11b6080445c406b80d6132403485a5054901ae035838302863eac1ac414380d20a0c2d284e91176050c1c7c157174d0e0e264838286b313241ac438387b20d662118068869b0e047fa430784160c1c042836300463ee41b48fbd0416001431286451f8241541ef8f24869714241b9430785f600120a2c3a91fe901a6034800505f6051411c42a587fa3eac822806a828b001403482fb00460d8c2a68645123605147fe82a5060e3bac1b1800505f6008c1b48ff906ce3fdc1b28ff506b20e0c79c4307800a01a42a682a5127211c44ab8137110a477425691d512c90a961b1800500d20bec0118369028a3fe432284311ff9051600280690c8a0bec0118369209205120b5c02306c60d945b2843502cd051600280690a9a0a94476864505f6008c312836506ce0da449c846d08e2250c4ab88550c1e05140ed816b1ffe401480091530b8614243d085e70e021f440ad87910f3d05ae152800500d21534476846d1286051442a847112ae246c01183a725b5021601180050c4a0d8c1b28fbf1f723eec8c08f2480d3007400a8087054a01a41c78307010a05ac27884e90aa238aa0b5c34b1022008c3658f7710321fcc83c84bf049e030c0df8815100204fc0ec815f0df21b5c0b585b48697008c87d827d11660fd446586bb25160d2a139c023232902161a68307071e01a400e82a5000a0d8c00a836504e6102404283b688130fcc87d83f5081201ac474440988fe0804204447f80d6232a204c06b1196008c002836506d2249c889872f0df61d0416a89410c2a11a4428813d03b2057a139c023000a236c40b83f321f6242c45c80cd0b1e0804139872f0e5a1d043a882d50f6224442378916869b13a42788551123600741b1801506ca0d32183c0e1071e01a400e82a5000a0d8c00a8365010a0c1c46d8287076f0ed43288baa876b008c70f4307802a00740708085071e01a41528023076a0a1c70f8287000a192400a801d01c202140118005004e0d8c1b4830703ba245c2378471108624444878b7d02be183c86786f902761e6c49a847f12250ed600a801d01c202141c7800506c60d941da8651050e2eaa1dac069002a0074070808509e2008c274836306ca38cc71a83a521e238ea1c7c069054a22a444a838f1012226c0118005107204fc0eb860b114a11bc1f788a11ace4c0a1c7c3f5107204fc01192db114901ae011849080d30a94011836306ca16a4034860d00d60e3c7fa85bd092d0e3e87d838f0e160fcc0028d6708de1bfa1c7c02306c60d947ba83a71ee501ae87d889b11b6315445c40698b52)) (q (ReplayFast.packedGroup 6 0xcdc4798907111620bc0ec92ad02ca03141a7894705aa1d6227bc0810672216a278c1050b8a1a8a275c1d925ad0ef661183bd0399070e0e081c282b707740ad43af8d5e0eba274c33322fd12961068d38893707849d44293807e0a4a24bc51120d509be1378e10892b0be4762447f99ee307a21ac0370f9510962868b348847141c9e444138896494a204c1e127e910160ee93aa87070cbc8fc4369865a48321b2c6b526850d8e17992b684df089c8ba421b89624b520a1c16d13f903be2708f111e4a086c6fc408181020da40774081828615f4040415b85020d5a040c26f0042099400d801302b602041b28857275a20ac4af81d70b0e470c2028a848103056c13781f50286008413280850102201c45388ab03ba161c2fc82c105ca47f20adc26f02b602044038363114d020600d8013010238aa1b1c1dd0d6a00844c480a92149056e35a802103ea0e0c14183630ffe07641798a850eaa1f7c0ad880f255a0bdc40f934705810d8e1c18a2106c5101617285a686c70084062828322ce0d8a1c1c6b50042209c42980c50502077417983570eaa056c1b188eb00ce0bdc11e4365828607d42fc82fb05810b4694a82ed02b61eaa137c1f5028630d42fc8651058103be077826f05a2262427584f301f206442a742d185a209bc0a181f503e643d4010826506ca2624181c0f904750b464c4820b04de0b4407c8e2a85a313ac279855084df15f40a1424d8d5e4d548748802836300c467641438362050c11b81f5049a09bc15f82c1089e1012137c9890036004c78c414385ca07cc4c4802103ea0bdc17d826f08261abc19382d106064424419888710ca050c18b8315027e182443e865502c612ec658840910e10c0e4c48413064e0b4419186af00420e0c05e884111b2240c181881288270084479885b12ce076409f86b50c12104c05e882f06070a041818356882700840fa81f32212050c18b831512a219540b184bb196224b4204c423147909be13788f310b6259c0ec86b518160c0e0ad875484df262435784b505a243043aa875306061f0c1378674860707d40f986550cae0c5c42088d902b6240a137c49d131212d4168826f02860e0c43e42d183ba07643ff80bd106509be0fa85df058e12d4357826f0606219447785e105a10c0e86087550df607d42ef82c702420c0c9288856860743043aa86fb03ea177c16381210bc20b44928883285a326240548021017a04dc621881a84df0484434884111b2240c09b936511f5093627584f9047215342c041b1849a008427c81b104fa09bc4c480bd22124234916426f8362109453841b1849a008413281f503e622bc44b84090d5e104ca0588071ec634dc7c98faf018a07741d7826f06061d643a881b1243e04f4168860505c6224a209c989017a104a212d35b0b7a38aa211c3f314e110264578323112d0b5625e91b0849b07d40f98143062a05c41268951093e222a126c1f503e60c540b8840905fe008416a8423084a080413e898908fe31547888f5d1ebe43242b08093049a1cac3928ed50e721c4415d84351ed911fe010827d028608046478f68886b41b43e54425864e2192211c32710bd0b56010842505aa0804211442583ea07cc18a81710812050c47184a110c90b5616a842383ea07cc18a8171082712d442f42d5828607d40f9831502e2008425a887d04fa1abc17383510eaa1d0416a8879092a126c440846b10e910260fa81f3062e0c5434c92f2880b4f845c94403818e483a1f0d2ad08ed0f7e35c93b6876f41f46e78dcc876b161496943af86464d520c8c4eb09e61544091c651046d008601080258c6246a40f987f307f500860108863004a12d40914021866e13e40128191119200841f783cb0afa2354257849d117a23140b993e9088e122a0c8c0250952048e2be88d4804b048c1d7819110c60cf401281f505ca0b02012c123075e0644431833d076a22f446684fd004a13ac00983df11921b041db846b21fa048483191ae87bf0ebc0c88863067a23340f08493118a05cc9ee93a910150ede238846b11a220ec45b88c10a620a421dac4a30932232446283b18d8243f20c8c3af06ce22d409188cd0d7207d40e9816506420ce416382c102420b941a987590e0a06440548988875f23541d784b510c50ebe46a812303ea0cdc1638137095e22f2091c12314e10e0e0fa81f30662104a091c339075e218c0fa81f321ea22d40b288cd07061ae413180a91076074c09181910e061d4c1a982f30bf223421d7c8cd07061ae419e83af10160a2c9aa87590eae1bb43e483b1051607cc13180a90b5e4da407443b1919a202c14586b926aa1d5c3e4888f16fe16ba1d7c33d06d10e0e2ef81f503e60c7c87a88b50642218c2fc88d110760bcc1b4880b051618b429888b686d302f44c441238246180445e414382fa050a1b3c1f503e60cbc87a4365911e229c44b885f064245221b1c6b5241d0d660028be8869b0e043c3879b07c21a2c92f431da7fe478a0adc609027e1bec3a087df02b6314c315812123fd0c1e99d842524290b7e31a86410d4d0a9604d914c84e716e42df813484e314342828f2e82d7184c2964167843e3c6a039c07310d9050e0fa81f30cd60c72077ca3d131102164d7898a80d706240774069961e298c2568b14804f274c14582891329008e9ae8978803b143c2c04015802a) (ReplayFast.packedGroup 6 0x492c229487d8d1214240e6487b8f6e19b243cc5d321bd21de0dc81c901fd21d6439878f02fd21ce07d80f3039921c630d85fa90df0be40b2865290b7216c6ea83ab1d8121ae2378033073921a692c8af690cf1b0423c48658c2e0be435947878d7a1e1a431d31d08f121861748ae090bb29bc2558b2c83ab07540e8899a90b73ae475e83a91ba5216624e89c290af10f42e648558aca214e33284fa898b131430e84fa90a332fc229845f08f12136267847882a3133c2358150909311dc26784670399211e2e98452908b174c421c75d21bd2106294839e8fe31fc477f8df1074e3c0a3f8c7f107560e946f547f19bd20ea477d461b8c3e186c27d465d8cba1fc231bc6370c8617ea41fc56909f505460e684770f6205443ae8452907b119c23c483b8cf219f42fd48398c7a193c2fd48358ad611e2419c39d1916119485081cc814f13fc31680a69063080c61983ab1b0520be2848d5e905b0e6423c43b39c0220b41d98e16905b0e941d38e1a823f0a8408f482b8d860594408c6db0ca5005600a8811201120a68f08eae904f14b42c746678cce2f4a412c0a319b9208e30b86528dab02040df81b70daa0662410ce1907a2385240fcfef07a23fc240ecf9907a23e6a40dcfa507a23eb240cc1bf036e0672348c6990d22194a40bc69b092e1a0240ac1350baa0b1a409c1510399204680983ab1c81203e2a7880d8db616a2405c67b02692026232839c8cb7159432d480782ca1502402cf2d07aa39d2401c50908d120060ab85a88fff198c244465d814219723fec7fd00ba020a3fec2d305c214942a747fb84fa26b22a9c6470aa60bf429291f6891f1a7424747f98a1645e23fbc28113811fc608a81cc8fdf269c13e89908fd312140e147d78cc6123a3e9c31304b11f4694a90af2739176e37885da8f7f12fc59f47b9875608ac65747a78a06417a0a3d207028e10aa1a5c4410f4e431c1a546e1832607322e6c5cd1e1a10ec77e45cd885e10c478045cb81420732246c2f70d050f261e583c90ade1232031c60300c6172c2e686e080c74c1c30140338066018a294c0330a5109ce019827285bf00cc16f47b78066503a3dac033154d1dd601987748f6300cc63747af806641ca3d4c0331ddd156601985588f3f00cc9e2479b80664dc23c7c03326ed174e01985d2826b00cc09a478b80664e123c3c0331f391dfe0198e0882c300cc0b045d5806617523bec03323891d7601991d88c1f00cc307474f8066462a3a5c033216d1cb601990ba8b5300cc2d44633806618ca370c033210d1a9e01990a88cb700cc83a456180661582086c033021917ee01986a6839b00cc0e645d79c920f5c6eb458d8066174c92241838066018c1cf41038206060c09444f7885a32ba263c7130da24aa2103c03104221fa20f6c35f03da024c10344c184321302261c03906e513061d586e106b50f3e6df83ce88e700dc2eb43c78a163792118c5310a6a29b20ddca8b1545054e01d9138806700cc26084c707ed00ce23984c7098613dc1e384c1006606ec6c8403388e6131c26184f7078e351c2de8d9b217e169426083d70a0a31f41fc80e101f231041d58033046214f43e086df00f20144029815288e716f41e883d51b3613042638e1318e60fe46698d3d01f230e4070847300621e3484d871109e2054a2c5c33b033913de27684f909ea1b2a278c71d20f510a62548b5287b710a42e7865b0d010d3e19f84c10d821984294427f86ee0dd40069090849b07648b54201864e0c8c4f841658bf617bc27d40ed85020a1c5674073a47a08cc1ed406f85520acc378401b803600843a5827f0e7a02040fa807306560cdc48387f710d21abc87487510e5a01bc46c8c5504020d3c15b8f5f1e22435c7b68ed50a1616342c584f080df020418f81f5255a23fc420814100de0bbc8af4073803600843a5827f018a1cf4040831f066e07740b2888b049a1d64376807301d9059625a801b0e9e0bfc010874b04fe02bc73a8e850402083c0b284f68e9f020419b8a3c8e971cf4040877d105d006e040875d00360ce4417401b8eba1d3c04083370672222c3a5801b12c51df619b84b510051d763a7875d0037006c00985bd13791d763378a708e9f020419b833910be12d4457474b8d72020418f8021015e453a3a0c6511c5513ae09f84ea8e7f0cac040473d8672020239cc1c103724d2a031c0631a211cde0be866b06564d42397c17d0cd6484c21383188e57376c93492ec8e4f0374014432d817e02dc28442c3865a0b0a2a1c50b04524a0c69340018002001c0934411820e1042279c4f30a4e019401445418d3e1a5432944d38a86134c2a045298a524de2390c52100b2099c1c88721070d00160028dec84a70014129470f800a4f2a385c00517391c1600293e68cc700143314703800a2f9a0bdc00502f51c0600291ac825f001409746ff800a465a37cc00522b11b6e00293bc8dab00149e046cb800a3d42351c00516d91a2600292ba82df00140b74683800a456a32ec005275d19560028cbc8c630014691462d800a48422cdc0050b35183e00291a28c1b00148aa460b800a43ca2dac0050fdd16a600290bc8b4f00143f8458f800a19722b0c0050efd14e600290588a13001482d44ff800a414a014c005005113ee00284fe869f0ae404042d5807617142eb416581020c7c01081f50672))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ec23c850908d210642794689918e0732278c1190399085645f8a08841f308c107821519810fce17782e7144d02e605c8c22810f16f404342bf8f3e1b2a043c82b09e2021c07c80bd0196097c6fa86f1057d0f2e0ba8872857f2ad445d4087810e0f2c3f04087810e0afc04093270e810afe344826309e20fcc2df85b90af615dc065833f08f611e42628311057e113c1604689810e032c6fa84f1066222221f9c4f10e7e021c0658df50b7e16e42bd857707e613c436d8811214e31d419584130d1217f444b881f14be0c9c57e46f98d86194a043c6f909e220ac13180cb0b7e16e4040857b0aee0cfc23c8087098a010c18882be90570cac27846f9819613c4361833f0656020413185910aee15ec41583f301fa03d40b5852906262022278c88f0df202f441b80cb04c2097c6fa81790fc23cdc7f98f971f6e38c464f871109e23dc2447c0f90df10c0e23c84c50d32223a043c08708f211ec02f861d0d96186420b92aa82f30c0c0bc489780d2413c1b68ea68df31be406591c1111322e442e46f98aee032c0f183370286020413186f90b7216fc9cd91cb04b24a8c38087a900860afa41bc577019615ec1e58261010202f407c8df50d8620da430c897146520de43088108797032c2dc8689079637d443b83f30af615dc3618837113e21862fe884f8946241241ec86114250f2e2dc83f3079520de0b591c1111220aa1e5c0cb0aee15ec9709311239620ac1e588f502d51a262bd8577066e020436d882b0df24e6c87590b10a59032e2be83f501950c0e193832115d905e652e8a6e819716f40658303258a032c07c80bd02f238ac08fc8b91659032e1fa8837010222f417d82630196095443f847908f601fc34484ff0a122fbc098811e819720dc45e8179109e21fc2bb826305f6020411a807d00fe43ec47b80fd0b7e16e487d9291019e15ec1f992e100ce2a3c040883d0d3a23fc0e68ab9019604f41b1483d907a080c1eb8c6c909f20dc45e82fb120520de41b887f117920de2bd88bd063e05e417d82b705560ae423d8479109e20dc9a2860a906f05e445e884f08f211ec970823508a6117420b8836909f213c473824d12b122f687d88cd117a0bf2476c3d50bad233687d91cb05fa0fcc47d88ed0c7a19440bc92e119ba233423689f9252215ec04086c30b7205ac35348fb85fa23f447d88bd87e623b40bc8651120e11b471588bd15ed241e7158905965a2c3c2598a6891f74c4447682fd0ca21b0c0bc82b725c223ec23683f30b7227e40b586cb11f2211a47dd1cb25c20fcc66e88cd8b8e23ec25888cc91db0cdc04088ed11e523ee53c827d14d123de34488ee919b2c3c13e8b5a9147002c40a47419c56228a0bcc57d02f21d0443fc5bd047521f643f82c682f303e42de874104760fcc47b874104c641c447d84c908f2241404080f501fa43ec0bc9291014223320bcc07f067e05e443e48cd8992233455a49058e8223dc264890381021be423d8891273524062e987fe837706ec1938321173523fe34c817b0cc6202429648fd84ba445a47dc2fb0e8315f43a048ef8142096241bc61d0d951d0617e88ef26220b943a08081063e499c41b47758eba1dd2477c8ef11e60fcc2dc88fb222e446406b825d04be06cc55a848b249612a432482c7088e473244bc321112d23ee47788f309c30b9425484ab14fe138453748f7863e0b9492c48f3a7360cdc37c48ef8ca223bc8e580f907e616e466e92e111e611b42c991cb05ca15dc2bd86db0d86496418f92a3102a23dc36548f984060f5c00548f78a5a23d601585c691e743ec07c85b907e6472c2bb857b0db61b0c4fc82e50a5a4964353831f252123be07c833711db472c07e90d321f64a42475c619082e071c23448e981fa03d40e644c5898a17ea472c53d11c7461c38648e1894a3c946fd82171e25138613e8490894b138425282230442383205ccd33041a3322059c0b3017200a243dc17310f5237e0e9835691bb04b4099802890f707040e1817110f5236e0078c9c86a31ad41a8480795a219b22c9c043265604ea2c8c5910b26201a46ccd5f240e0e6a2b7c5fb0f6a174ca0b856e91af08ac1088f8891ab0bbc1788a3a91a72bf457b84ad14bd23460bd848a891f070424747b18dfe1ec2467c4930956299a466d1d7091522e625488b8811b023400548cb868214e401481cd02320b8a464c60f058d231e0bd8be0918b0b1c8e382a890df185c3db886e918711b48d748c1941a0ba456d48bf85d22b5a45ecadb159e2c6499b8b04894712ac2518a6291772c8424f8a68917312d4534461d8c3a14b245bc14106c522d64f68a130942282a459c53905f922c68cc8e028adf15bc33648af89222bda454c2f919c9229e28c9062914b417459648a1862220e2404c0331012073244fc6911c0e1e2a44ec341029e18840e683130bf5226e7e38e2107563f0a44cc14f0c422b4244bc20113fd22561018c2907563532032c0650dfd224e5c18a3b05d628922ecc5d90581224607e80f9010205bc8e7488781ee221a447d0c523ae11a2446c97b00e2297a445c99f00e22bea423c135108d222645788a3095a217a317c6b10c5d221e078810d09fd214e04d83ec82570554095448d8c421232353c33f0bf61a9c4294885826200a2441c3d11b6922061e88da0907b17ec07e883d039910ae3ae842a90ff) (ReplayFast.packedGroup 6 0xc4c464459f866e140647f8471096224d2135c939003907d617c8265157e034c2c0801d0a02139c13d91e31ce61a6c238825d049e11bc3cb888f25de436c0fc81f5009e1c4438e826b124a0db42ad8d07090f3dfc1ea8e8884d709ac6838e8707ae3de2034c8a903a6245c08f91cb090e15049518263252215a42c0801d00d241c466c866b07ca20e2034c4e705f20b9499591cb0112019c73987ff02420b1c49f919b00d21a14461454196d60cdc29ac4ab11fd121e4548305a3520fda135ceb507aa405a0e9c0892396074c66e83f1193a047c015895083a7022407e88a90aaa047c01591cb00ce0bf424381d3169e39cc18283f10a82098c94885690536434c2cf92ad0afe054e47f826b02a614d22a0cb4f05fa0c7c1558339066e4ab447e8535941e2334597430585fa0fdc23d84790c42312c5c684470d59074e45480892396047c17e8487068203f407a855505ca00ac070932b2622019c132872307ee223c739827b23c6160c0ab838f048609741278501117207e414782ad05ae1c54a0181cd0e6205e40b1828d0d7214d423585410dee074c9c187510eae1d1c3e483050b5614c457546f7846227b45368a6503b241fa2a0caf315f620bc50345358d7214d42a081d327061d5c3e485ab0a6218ee2588b128a8329b45318a6f0bc24c3a29aca5f0962243a243d311011222a415c89410af222fa135c8ff1206054e1418ad314022b3437b8ad4823f22a4044815304d60b548e585c70ace327408f864b0c72143c853928725b24a4208fd31102a609ac2e38567128a02248e588a92622054c13582d50b8e33741f8856701fa4cac9cf831d023e4a8c13182c905824b64493860e823f0cdc8e0882d023d0c767dc83d71d250b562b1854084d702240a988a90aaa472c4a685c719ba32741f8932908f61f842168fb926ae4594792415392ae0be431285c7239633741f2808907e232742b3894d05ca03f499588a9122e254c18e81530c7a193c41c90a70cbe121c24094170f521e5c67a826b07e635543f782d5175214d4797431d99ba0f9464e85670c76193484690a706720c749484959977628d45a3834b16f5255e8e585c7193a022466e83f1129a25424a0c2b912820bf24a9c2b7055a24b41314951a6520bf24a7c3e31a12322a4a6d1cb0eee171a490c339124115068708157273e15024a5c6bd0d0125268eb808a90e30d0443842e785de0b9c517494792564ad24a2c57f0db61aca496d37d12591e5e45f85810f2e0b1a499ccbb126607da4a1ca8313ee2aac1a58a748fdf0aac3f791651d9a3c8c8c78f3091ff23fc144912e92830d0428a88bf0cf619dc30d81570bf51ab616391a90d5924fe187893da5420aa249dc05d05a6470495a493989da13942a849359e4e4692499c037007639a2487cbbb05122bc216ac90f04263b9c7ee82d51f65054e6118d4d0406464c0a98cc09263017c99e492f87ee0fb4496ccd927ca4902495c28315860ba450047ff96d61aec88592008837106c3ff492986462b9a253ca050646284a1f9c92524b22c3a034d12f16d6129c034421587e60852493c30f2521249657183231629248e58a832714c52486951815725b2241c41c491f8c6a19043db939e923b15a49cf40699e4e01a248dc1f3023a492c12a8028922f17e4489c2b9117d24465468323155d054e28f821302a6341401b8e64921f3b547b682d51ebd242e0218700921341bc91c4537a4924742118c231157a14dc53549078cc24a4229cd32b0a724cb438048d591aa489a482c4472555240e47f832716e209f459848fd85120a0c47e8ac915a611ac9788acc91ff44bc13e8a7a91fb0a24141912f15aa12cc56548fb85360c6447ac69915a1239e27184ed250d233635a882f163522e61638043116622e245fd39f0ad2098a27ac4f51b3922f627a84e7250d167e040861b23964cac2cf8043055a4a5c014459f8102186c163829b053e4a4427d859f0a5922e6380869f05c522a60438088913f1754305488f911e0f441ea8e7a911f39f41eb8f4690af0a6c18b41b5836a0662417c2f326691746354888e8697076442b4103a5fe20ba01ec03d069500d601a810280df1744037435986ce0d62129c4e504a50a4617982908b6b188462c420f804a16d205cc20f0171225e01f91fa870b0d7c1c2488f85da4d92439c6b123e1215e2c39190906f021c94d4191832230d2197c32f1e1101ae01d806a82a7147c0a9460b8af6021c00d86cb0c1614b2416d1d3095612a41778a6e905704dc8a6481f8ae6231c002479fa7f61e7a201c28108051fbe7e88fb11e520b54770479f932a0a04565473f850e1fba1fac00f213d021e1fa808683eb2bd424e8afc810f021c39f81f511511d0640f879e8e7f07d404392ad08f116ee2198857205d0c0e58982f3141107d618180870aee1cfc05a81f5017614e42bd86828607021c17c873f010e02d40fa80bb0a7215ec2bb861b0afa0d0414e829f05361834365860b0e8216ec29383028e8320b4296473f8af6021c0fa85770c361cfc2de87410df217f42b58474903f0bbc527479f96560bcc50647418e7e20d4043473f8b7a021c87d82d70af607d42bb861b05562b441568263252223bc8cd857d0e7e472c71588888e7f021c2de92f88d07186c17040cba69e1a0a043c5bd010e032c11c40878afa021a20cc5250a4e)) (q (ReplayFast.packedGroup 6 0x4e9471f498b9b7632ac5288db091b704543d448bb919e22ea334c8db0cd1262673c8caf1d61072e0e582c68d1f1a4c347497999de47f24b4d10318e90f8615783e092cf0e4c30e49658b0e450a3a4c7491d6d258e26285ea907b2a5c5dd8b47107a26fa4b0c203195e3332108ce5704223e1a4afc2ad12bb0f8417e495ba05e40ac7f282991f490a567ef8295204d255e38586550a59254e28f80e2927702042bf858f0d01209e040857f0d021a6c41348cd9b0e1fa23dac4250a16141c81843df8f6a295c6068b9907be27aa3dac531172e29543da89e8903b207449d46e390b637fc1de83b3011e142c371435197ee4e445ed4325855a0a3c17282fd119a0a6c58a892314c62c4c571832506a125462e990e2929b479c5984939a08224e24a2c4b1095e29ba4a0c47707260fea49dd3c31e9924e68168431206124b625784b1154524ae72f8e4b0862393a494c3d507ae402a10dc1870435249e4948b2c87b743f41ed492183b2161c8fe4917893212c455848e182e6122a466c6f70e46383a42bc00d27a5176e15685db0b7520a608d9130903b10ec2178f588fdf02bc074474fa24a16ba39fce6707a63bda261c42509851b1e2f886770a521c2a344c6990d3e1a8426245db8bb6492a334c56707ce1a222e5cdcd04663a022c4c66910ad13061d08014877b395481d9025075240c212bc36d0f3d01863a7825700c10dbe01981cd03060364014431d8066073404e802885bb02742e540618e9e1fba02bc0870036015c36385bd00c215f42bb823f0af60b7440886db08e20fbc2dc831d06821ffc09a860a863b0b9c257821485bb15ec2de823f0aee018402b86c7010e006c1f785b90fc20d0430d82dd0ffe227a138c39b073a13b45ba414588de0e72036c6a1109101862de805707de01840368829099e047c66e80a3013e0f5c0a2406d80c2015c2dc83ef0b7a08fc043811f01ae0c3418e40618b7a47cc02b85b907de08fc2be86c7010e097c93482710fe6477c39f84cf103a01843cf836d1c663dcc4668ff71e7201b413380932509018619a9269085a11ac1cd8d5f073a13bc28d852b00c228ac43d814500660ef4441836f06e21304617433591c20cd42c4414584063fec719880902891ed635a93b682cb117c3da4057810e006c02b86c30b7a15ec2bb8811010e006c2c881650bfa05ac48783f892230f9c0e6490f872611d2472c9a10646263a429c02908ea03760a680dc8bb3176445c4057846e015c41a87e085a302544294057810e16f411f91f3121e477c1fc8479235215ac02b882905a203947198e3b074a23941f18e3485a316f411f91f3010e15f44d084a91335015e2be80870152098402b898d1342267c4b6899b0d52076c168490f8b7a08fc8f9857d15ee12a457e4271810e169412f82710fe60c32472c0e51c660f4c71b42719f723d847df8f2504e2147c4724903814a24b247ed259133522a64cd940d1341015e454888514a6015a06ec0dd14f923867fd81451c65056e0ad91352255233671980511ee504be0db812f0335232629686a68bff17c42ff84fa918702fc05b80ca8f1f07a43c780c08e7f22a44b6430d8e7e0c3245ecaf514be128457e430394860c0a12bc25709f522e6160927905910c36186899091530a04500488585022b4a380c5970e01218600683a08e8703143a142018402218241ec6b9247d0b9e173883c8adb07cc2b6816490df021c1fc482f9ba23abc1158e768a73459471144a58a720732077c0ef11c21294959482d8efe13ea3ffc56b0736357c29582e08fdf461427d45eb8bf614a4311456d8ada15c431945e58bd6135c2f247e983b22a123cbc1391109190e2c390ac821f1ea408782a8885710ac22946378c8604d431b466b8cd60e823bac179152214cc549472392220c9c1908b9e8def0cac98646ad8f6e007210dc21b155118de3368636853f0a7c543466ba18a14a2310c67b0cee21c20dac1bd036901a661380688b9b02040cb93d889e30b941698214807b32546a8803d1a61045608a84f08b77173421f85ba8b3f1a8434b8652861f4a4418782628b2719541f64551a0e2047e827811f07a23aaa2a0c225195d14e63f487748a6f21cc94a42d58a3e3d9a0fad2591419054e35e865280d34b84034411fa09e3a9a034c8a900d202240a9811f03ea472c98885390a6e0b540f38471126a150425888fe8a830cdc86992908a6f24e428792870aa2192c32292a32522098c16083110efd0b5604482d500564c440b58f1701ea0fdc1f685670b4e14dc35e857f102114de04480f505aa00ac99580670a6e139c59e812121b61ffc495893a8a730d04672829b2522239c19c833704d623fc43786c509562daa189c2831589054e04480691152155408f91cb2622019c0fa8b4f1e2e0c4c28a838f02a64a8c9488263117e095c330867b0c02131423b41538a2a22f419c83370c06054c2358540862707d4454808900d2047c99591cb26220c4c95182c12522098c164830f01fa183a189c5551e2e2d3c9958067117a0ce419b81530ad62cf42a0846b0b2507d6034932b23964c4404488a9157e4b648f18157071e0974127939f09ce0b0416482a9008614e20e9cb33096a29b2034c1d32396022449088a903a6245c08f932b23964c44044806903ce0fc466e81f50b3e4a8c13192910ad216049c088390622) (ReplayFast.packedGroup 6 0x83c0a3817705fa055c4e1827d0436133443a421b828e0fdc23d8911043509f600a81b327ba4bdc13e420f8672051c10788d90476051c2bc91f5023302042bc857f05fa0d041c1861b04c602f405a80bb01f603cc45981cd11963564171811902fe1c2c32f839910ce21c246cc23b04be495c04082fd1ab2255c38580ff106e079c1c98478841f15fc0a380d3041e097c421d1a9106d0c962938651277d051e1928651064a143c3679287028d1ec635492988dbb394472c83a51c910c960bb832517561b7411d8084864b1b740a38261064a305c3d8483da55a2362192c6dd064a051c13092490f6308ec04285c68dbb46ec0a343258672051e0a391bd028e194419285d7028d19668f49047128611ac0e5462f8cb224ac21d83a71fad18868089015074e3912192c3fb07fe051c28782fb0a9e2a9429383250a1e0bec2a78527154a28f415d833f001602a404e432585ee0fec360801b107a1a04527865f182228ac647910107da0b1c04a87972681051e0a383ff02ee289411d808511360c94324847108de18f43108085099a133c5d5889b1c5613d41fd862f07d221ec0ce462fa51213d41fd929d21c60fac3be84a7124a2394038892a8c4338ac1f0c94512450c96192814702ee0ffc512823b010a133c5d5889b07c209a409b80b7234e38ac3bb84a711ca01c471183d11c4d0f8617e83e108ee257c8f488991c562492192c147047628940bb808511360bf41928e2b02f24e7c2b48588864b05dc1ff8a25047602145d58147064a11ac17e889b003638ac0bc829b27261bdc46c879707c628ac2e3432585fa0f8423b895f255a47a4192414782ee0ffc512823b010a2eac1fd83eb0af247d426684cf0036051c17c85f908e211bc49d894b09de0d3c1cb869d1086236c31087b1058d18860bb82e51c56021436e836d0cb1051e512817707fe08ec0428bab0af247d41fd862f07c62dbc2bc857f099a006c17e862112760e4c0a39111128118be512817707fe08ec0428bab0af247d42bf84cd1136006c17282fd0c3621c497a865f1c563b943178b25093e29b2317c62f0d1625e24f2c9e5143d21d62bc857f0c36188441344e9a22a13a239cd21d01b6037c1ce436984be0da494844e9841e138c96041b1820a06c20bbc4e90ca205dc2eb44f7867e11fc0bc417782ee13a428786c109ee0cf432888170a9e149c39c8a4f107a02f41fd47398ca228f415d8738907b0cf404081e50d8243f45278c8f017e0fb466280d889ef13a427b91bc8dbb02145658b1114c626542c381d123f9191e78583d31ce114e674f83d51fbd13de27486510c8e02a427484f7147a0aec00544f78c8e13dc0bb86c109d2143c2a7820b04c2149c079817503ce097c29786810d3a197c6478539022a043416345398d02197c34e91e301c202043068875009e4e5c0a6910108ee0b1c2168121107a415429c86dd1e5120f641e828317962f0c1488a38907b29cc24f8b4a89ef13a432886471822098412f84e9041605dc287854f154a13bc293827709ee28f44ed8c110d820fec340865f191e0fb404a914d23d220f4528c46b235d191e19c84e914a2191c51e820307ae0232528c4e902ee143c328854f154a149c527c9e9137929369ca88ca82ef13a40bb8a43803a194436744f78152080c005807b09ee4d02326c49f1805175e367801c82ef05dc8de84e886670ccc2eb88ed07a2374a199c5c70446223a0bbc3ff09d205dc326817586660d9c19f85790a1e097c05a80bb21aa478c0de81bf02ea183427993a323ea203a326c177066613a41ff826307ee03543268aa5277e149c1f68a3799b2475c909417789d228dc130864d02ed28f62878a3b8cee19ec3cd464d8c8e19342a3893a82ef0fdc1ff80f3017602d42748aa5277e149c1f68c8f129206f40bb84f2946f13a41ff887707ee194455293bf0a4e149441d809c946b19443cd409da352098c948809d10fb4ffc920409d813a0fb20e5c87d0d0a072a519d07104c5274e0578a588f6304cc3d849c78d1e209a4d3c9a7138e45244c148af979a0a0c5a944e985ca22bc12f823b1c5613a48f18920915f22bc172823b09d227c44e944e9847613a4512d1a907f51d263a49010944315a44fec19f21a623ba4f8c1e725a1196632c8fcc93d346a496c83fa89d30b944e9435986b213a24e9ce2b12432d3c5038af912422b1a4e1d1a91a2a0fea0a3c4ef19f2051a4dec2630d82133c340937f0cc24a44920809d07da03fc1fd48af860a22ba4d7c01f0b8d26b65bc8321151126368eb8cd88fa32cb459987d11425258e2138951058d255e0df809d25ee4a4248bc4f5251214549eb9366915f0b9411d8e2b169e22ba488c1570c0215fc1308081055a04c4223860d0d1e163c1cb852c8dbb1b741e88e028a73427429c4313816e02fc014429f8c42258a10dc5790afe020414f861b12ad061e0c38917043509f647f832106263b9413e8b4286270a2418945dda22a034c41b420fa22a083c95782748b1f1c2c2c785dc9053114c2e388291221262673a8caf1d2d06660df81b703311f1e04f8cdc8de31bc438f83cc8c5f14c42d787c70c5d13665e68327153d130e4c4898d1e863c5479f8dfd19321364261498d8e521ed44c648c582f61632393c1431189036606c8726934b1edc8fa85fa931f19544b3498d83f632bc388900f1ef2))) (q (q (ReplayFast.packedGroup 6 0x6ee0dd8960853f30144d8896f134627943548609027e17840ec92ce8533035402f8083008626e48ce803925120ffc4f4877724ba0e84235846f24fa16ec60285c683070adc5d2879682ef4a2492d40fb866e1c9a01cc0fb02ae035413e80388207323c1314039820600e406a818301f5040e07d803901aa040c03441759b6a3294695403981f611ec23c80390c3a1cf40bb403981aa11e4232845d08c611ec03480fb25b201fc33783f707c60e4c14c869704064a3c19c8c07112202043858175114600e41e9898b1afd0a6607c857911d220ec04088f704c50a5640f8661248103ee07d801b052a0fec2bf820e852b4bec07d417f8bc607e207dc0d500d20bec07d80d5067205fc360919d003615e42bf805f13724a8c4f481490cee0a5207dc0d500d20bec07d4149920e1a0207dd19d003615e423d847901f618743858619082e05249558029008617fc22940fba33a017c07d89b906724a8a14ac80b053d09f617d8068841f17cc32a41918672098a0c1c33901ea03e403492d90d8215e4040826311ee060c30089c683070204360847700da187441385f30e1505fe06a801b0d820ce48ce83fb02fe26e460d805b07da323c9f482bb21f905fe2bc857f2546027433084c50d02180423b417782ee23ac385417781aa0fdc07c80fd01ea0fb4034807d00fe15e44638339013a098c33082550632197427f41758afe43e4156858e828f006c608870e8233308c1018d4d1982354447187a6820701fc96c8103067203e40e083f1254627e423588f927ba4daa081c6c100be040c33c83f11081040e0f3805f07e203e407a883304c503ee00d805f08f611e4041845d0086114c079c67b0d8d03560bb820f01f6143c06a8103251216045d38183277e159439640d5828e03540f3817701f6083c3608103060a0fc4328881725b2046412f80bd016a02ec0ba80f324d2060c28781910ca2153c2928a4d02fd060e1018c29074e34fa0bfc5550416205c3378a3d11b60b1c87c862f02fe0ecc14c417f9fae4d7c716411990ee28f44de40d581f6290c07d80d504c2194414a40d581f6143c0a39257060a0fdc06a81030ca2153c55284790a4a0fb4234898d04c5040e19280fb841e051c0bb8bab0206193c44a80fb03ce0fc4237814507361e2c00b801901a200cc944834f0cbe4e6c0bf40fb82ee083c44a81030c9e18f45d5814704fa097c13080bd017603ec2748081113608ec71589a503064a240bc8119253a0e0c1b741838cbe22ea08cc17902fa22ea081c20f02ee2eac0a3837107e2060c12f8261017a02d405d823b1c56226c08182fd065220f40bc82af26fe04620c1c177041e2eac0a3837107e213340f38877036627c407f8033030621040679289069e19e49484371841e05dc5d5814705ca11e4232827d04c202f4040889b07ee0fa41ca860d06e2086c1c1c33f07950dc612f82610476046213ec20f02ee2eac1fb83e30b8d083e0a3820f04fa098443b8161060b051c287826110ee19e433e8a3484fb083c521820f0ca2083c0a3827d052a1b0405483050d3a002c15d8680860b083c0bb855505ee051c287827d052a0fc493486c101e603ec0ba80bb017a097c552854f0a4e146c105866f010228f446d82c721f204343069341009e10b4182829986e20e0c7998f471e920a6479f438387a23d3c1d38e0286e33c8441083a71e3d0c1618283b306e2256c310437186e214341e883831f150ece28581f90e2e1eec7bd83c71fc20f447f4430590364b0c41090cd1f4e0e9c7d04295828e03cc0a380bb016a143c2a78081083109f655292d90a1e153c2938877147a26f4287854f154a098c0d9852707ee03541f6894919b1083e107814701c205dc13e826104ba0c1414a81e707e203fc944937510b637fc1d984e11c561ca404781fb0e321b94058885b056e062c3f84295860a09f4107814705f6097413082e50bba38ac14a44e19bfe19243da429596d60fdc06a876706560a52182c33904fb083c0a3827d04be02f418282fb23c614021c1c26701c50c1613e8147017a097c1fb9115060a0c5e29a8b6a860b0bec107427d8102083c0a3817705f623cc13e830503ce0fc44f880ff251223fc9ba8015031e216a182c20f028e020447982fb04fa0c142708b6a852b05e492c427d828e0204479820f05f606cc43b81570bf220e432f827d03ce0fc44f8886b137909f64e18e2b119e2daa107c27d04c205dc107885b04ba051c07082b705721fc40c586e2841f051c13e825d041e13a411d82fd05560cdc715883d11fe0fc442e84ad16d509f6040820f028e05dc172827d070602a412f80bd251202d405d823b05fa22cc29b80151bfe1cac2c4939f05360bfc1d98dff01e602ec05e80a9062e1bc434d83ed052a088c11286dc8e5705e410d877504460fc436ec72b1c9914de71583290a6e0fc41cd846b128a24d2194c29b11ea0c5a14acdff002a0ef43da81f90e221c5c39287bb0e9a432436e80310ce64f6c194818d0fe20ab487c829520660e9481e4383841e09f4040814702ee0b9492b823b05fa23cc47f8383002a216c0c487f11086133c07f93a312be033c3cb484388f2226410d4383810223cc0d9925711f60e0c29bcb6b043649621c1c4cf07e203fc944937484fb051c516814701a6210a10dca931522080454785310a6d083e19c823b0102) (ReplayFast.packedGroup 6 0x2b9c63f8a6889b314e41eb83d11d410c1611d8651047613ac92b84d9010e0c1400292bf0a4a149c47844eb8476021c886800489d3294423b44d9867208ec17d84d889c32a0c12689f689b3021c2eb44d39b860012252c5170009123e5c28bf5049a2902182c1e7010e00146e190ff25a2098c007856904b23c74330830484ff09fc2358d7088cf11ac1ce44618a520e8222fc6410c6a1edc2d383250b3a19dc16f41c38e0e156a07fc0ff0f8e171a050c0a1038615c43e9445b883a122a226c23114be2a842998a9e884b19dc33d85ea879f045c234403d8406225401e411b82360f3a18dc08706350f3e0518483079d10662988d8686374dec07f4115839a045418d42d5884a106438687110e261b3436882d51faa428c7b5441988323cba212cfc91eca428c3b887c125523f3a20ccf2b1e22426495442d58a7a4aa416a4417890e0f441eb8e8a87930f24245435981ee2074495803106b207ea0b3c1671c090f7e25c84bd097e2f7a1e5c28113a50e7e38d878c8737278c4d99177139903ee07d8ab515761274558438fa16628ca1c1c9d7093a27721b8c9e1093a27aa1b7cb25093a2cca1b4c5fb0a5a198a1b3cfef07ae3a921afc6db0df10d6638986d109a624e21a8c57910190d3e9b5873b01163272194c73f1de50c9648f927c828f28ac0a340fb895603ea18dc0a1127d0c3e043838e860b1b04340429f8b3a259a13cc2f700d1094e0f9883e8423006c04389188377114c427415188e205420d8c849197d060e2888552814f01fc05341778d2a205a031c51100c505261b3870a82871bfc0cf4065a0964144032819e819746fc34f80ca822f1a4c3444045808a22c410888d7015903ee25a864c81ab13bc24789008133026413c88190181024e07d827d05f2035400d80050a2e045c327863d20c600440a193ed174e160494484f5060a15a43db82a91846345c6148d43192a3304698835f012606c20a1c2f906720b1c880894a822f03ec17c82fb01aa006c0028517010a0d0c08b86bd06720d648318011058e4dfc3d4411784a61602087ce9507aa3f1207dc0fb0d9e0074002851720c6003c5528dc307fe27a43608339029103ee06a80050a2e0b9407d806905fa043c9f68581251215a46e18263066e0aac1fd9063001a00bc1659115010a38ac95689210742045c40281f70e221ccc0a18fdd0ec23eca0a1c231096a253208bcde11dce0ea4771410f81f60bf406a80050a2e0ce46e190630dee003c4e192908213181c0a0844d08b503ee07d800481fb052436083fe81f74b8411d40f1a236501459840d58e6a001201cd37f174d001606a8005046a01a2002c0d500d2035407880f9000a0ae401c88be81e3035401c8177000a0ae405a88bf003601041fd80d9122d00160788004816b0044964406da55611da002c03909ea01b404080050d4a1a6c34a82f701aa045c16380b501f6098c18d80bd1f96043a07dc25f0212078c07d40b58b4202d407e83fb04be078c0a1411781aa0204352869b025a03f408b8263016e064c0ca860e822f020406a810902de3282084c0d5233a0ffc0f2836881fb168405a83fb04a213fa07bc7b5084a3d342818f4a81e30974130800501aa09f401c92890ac61fd44d780b5a3c649ea036c0050d4a03540368c1b010201f407b80b501e20b1a036c0d504c6001417b827d007213d403682c7021201fc03e80fd01ea1a8c12a8ba08213098c91b83ff07f6168400f865880db098c91b808104fa01b403e80fd01ea4b940c189ae80db48dc1fd85a1135d001608482f701aa09f40bb803909ea29c40368337058e00141ff84cf198a469c15440f1815203c2036c0d5022e01f496c807f007229c408482f704fa05dc17280fd01ea001418f832b00da23e4229875d037621441fb86c90ade0fb20ddc46b099a23140a8406d88f611dc1f884cd00da0a7c0dd8943096a0d4214fc5bb06da080c04e41bb91f202742dd8943096a36b204ec46108be1292036c92d12b1001607a80fd01f201f496c807f058e098c2b488f7123600141fb84cd08a601b447c85fb0622236a002c263013a0fb41888004822f042417b80d504fa082c0bb803905ca306c8ce84f52512019c1ff89e907f6133426781bb063e0cac187829f08a611ac2008623064a47ac22985c71052045c2b7432592de26c44d581d9212e44fa14fc29f23d2250c25a83df1d390c3e4ed89a723d226240578a8109d627ca0ddc4cf099a29c427a928900ce0b1c951929104c60c3c188874b0bf6188c235845f08ce0a7c90986690cb103c6078860d00160452084c2b7055a035417b827d02ee00e4084807d25b20204021820b01f203f407a8263053215a447b892f27ba0c94216879702a21c7c10181bb11060e944404109855a0adc06a827d041605dc17280430106016c8df804f233a0ffc1fd84cf07b20fb42b38299079a28ac0b981370e9611dc101810908aa1c3438886cd065247ac1b68c048653276c1c58d3e864b04ec9b592a302190c1619f8855107109b613682a88533240c13140b5816a221a0bbc0d5126200e414c817701aa03e4489421b864e4e2c26c417781aa00e414c805f25120e7c1f880d500be01a417d817708ca117423d845301aa01a417d847b085a29c496c820b05ca0ab415b81370f2e02d438f826310fa15a447b88e9040606ec10d83d11afd)) (q (ReplayFast.packedGroup 6 0x77496680e70d0e1abc37386d7179e2ffc0a0815081431ad4050825a812b025407b837116ae0774074920f0dd21abc37d8bcf173245f40a840f78d6a26dc050c62b034e06940ee81d90fba04c41c1834d12e9025604a837105022d141918b72812b0d241a3862b0fc61bb43bd80950502039c0d680c7259e286204ac349068e0e0c1cd897d064625c2026c01525c2001413e83ef0af615dc2dc857d0b4a09e403382e5003602248ce820b19ba02542ef82b9055e0aec1398603009a1b2c216844508d6146c4fc860b0c0a1a6424480a104ca410c13d80c301ee043c0e1888f0a0e24cc38a87130e621b44146853b0d6a24a496640f784022a4c0ec85c7069225f4967813f135a12745c540a18416028410581c3111e141c0ae40a18b8e070c447850712661c5438987310da214ec29e8cef069218ac3f1877b01420a0407b8327038a25f45b340f7837a25f453b40a182f6066204ac01525c200141f7919d19ba09f42bd85770b7216fc2be85a504f20b9400d8095063e0adc155825d066e02842e986cb037611dc21680f68377117430e40f780361b2c28d87f3233a3374044857d0b4a019c4fc860b0c0a03dc10581c3111e057649987110e2e1c4c39987bb0da214ec26c8cef0d6a302c3aa86fb0fbe18ac1e384b5037a05741268760814303dc044820b003616ec2298477098a070c44789330e261b4405086630a3614ec29e8cef181613843aa84b50df627545c4917d148902860e1820b03d214ec5f884e0812b467405a84cf04fa09e400d826303760bfc127868521a6028440a8095098a13a2050c089233a02d426782e5003646d4156804321f2183c027805f10ae058c050842d0c0a072c0f4c1c30a3e105a0e5c20b039603dc447874903f21c4439984d91252285475941cb81ee171c0e1888f03f21c44389871d0f221b4429d853d0396136420b8cef0692082431582cf03d2341c3f192311406172420383bf26d907a681c83a5205d072e33983b2838b0c9c51141bd92d627fc4fa89ef0d52100a0ddc7a92522242c163419992fe0a344c29337130d05ee193839a82d72d4c14089ca82b71fdc5a44015802a145400d815b07fe15f413986cb0c92180c11d83f90c9211e41c9884b05f9056e00a8413000a09cc1f7823b0afa14543248603003615dc15781450c3620f4305404d85760ae40cc81b504d21fac0f2877d0c6e180a00cca17050225ca00ac23b0032370c002857b0aee16e42df857d002a0984163825f0152006c715815b07f205ac17c82d7009905ae00a80191b8600142df82610b72205400d85770af613ec054825f1c56056c1fc898f02f605ac17e417b87c6072c23a415b800a16e413b85bf102a006c2bb857b09f615f416384cf07de056c17c86f705b221c444f81c5218a11dc9f4845d0b7607d20adc2e5028a176c58a8acb132a1abc0ad414588e20bf204bc94503e9006600a94030031025613182c7102a0c44136404d85fa06f4438861b1ab2201a00cc015012e024c11d801b012a0be431e857b0b7216fc2be801b009a38ac00c83f903d206ec2e986cb0c16263c48783eb072e10ac3ae817b102500662dc85bf0afa0fbc238846f03ea16ec2e988790c1600640a241f594c6053e25a8b14812b15ec2bb823b05fa186c2df85b910e2013437b81f508f611dc2678b8d255a053c1318095053a227c477831c83eb15dc2dc85bf0afa114c423860b0cda11748eb884d07de07162bb857d08a6211c235860b0cda0e742428032837b0bf423c887102ff0a7c3314151945e291c3df8a3e8273297c25a8afc812f0054049857b2806450422190ff001e0dac2bb85b90b7e15f400d823b1c56025c18f82ab02a20be430d92ad05c611e409e81bd07de0f241b788b506c622f4038813882a30b9400d82fd0c7a11c423689fb1152234c0fa931500e2057c37e8779075a0dfc1b480fa812f500c87f8011001a45042dc85bf0afa0b9413182c7102a090c0a882f90dee025c275415185fa22841544139934212d44bd413190b2272a04bc5b90b7e0fbc17e82d908ce227a04ac2c7053a1c0200ac01b056e0ab40988dc3000a15f42df85b9002a0fe404a8047026e04b405b8852812b0fe402382a50f1e030451590f9037a071438f848b07da119433540158262370c00285b90b7e15f42d280f7008e0adc00d84cf07de49a400a8137025a02dc0c98029047638ac04a80330c4a18f4237860b12c617040bf8358812b04dc4af4015899e011c15682b7018228ac87c936f012a1c7c04b848b02a2202417b8e2b02f2005445e41319c561cd4002857d0b7e16e42bb857b06660fe415b82630b4a03dc15682e5003604c431282fb0c7a04e409b904b08ea240c14f83ed0d4e11741f9835912722074495872903ee0eac38986d10a76147c2434139848600142be82e509d64f9407d413187f20adc39a800504c616e42df857d003611ec23c8137026204e406c823b04860b940f482fd113a13aa199c2b704c6169439a84cf07de41c426182fb107211c42378951066611bc31280f706b20f843f590d313fa19b439c85c102ff00546ff83bd0ce605fa1f0c857028a0f8400a435986b22bc2261ce2b056e098c00d823b05fa186c261812d02661c044fe44c385fa0b2c15b82ad00364ab441e8477119210b40bc80150985140619389ca89d705e44fd9259165a) (ReplayFast.packedGroup 6 0x664717815d04be08e47ca802b04ce0e1c7f341998a3e0a4c38986d10e221c74286820d0756396c8c487ec8323370c0c3cea3030e0f5c7f241879e6a3a8c01b8f6f041a145c97090631c5e4504007805108860f547f58c9d242621f49f88f9482eb0014160416f80a60e9c91541638a0e08ac64f83a9098d058603e808882bb0044043809482870a2c9408404826b020447940f781ee050c09a833d010205bc9ee414380d204d601c857d07fe00e40f180bd063503ae20480ea822f00e407b81e3017a01f418d40f7807215f41ff40dd8576015a037c37506ee138c43040658c02058201cc33b00ca00e4875857d07f500e60378065099e1b041f783f100360cec0d08f9f033a370c0df81c10afe02842bc80bf0dfe00e406e80f30be2164a06ec01b08be037410783ec81bb0fa41ca8683026a109201cc57f00720372037c065099e159c826858a80cb133c0328567209a01bc1f880f680df01942b3904d099e01bc07bd2691d3101be0328567209a133c360806f09de0cf40cf893b1b4e323a037c06507ca0f8c1ec801b0ace413439a8137099e1b0419e81750afe1c2c0cf851b0152323c04d804704be415c32f83b10226438c43884c500de00a422a8c23040602e403d804f0e1a1c44366871d072208246b582cd1ab9037649d839707d901960b1833d01022dbc2678cc5026604dc0ae80f720a2050c2bc857f00ca017c1e7847680cb15fc2bc857d067a133c0cf81c10102050c360806508ee037408b839907f624ec80c856081ef2dbc19e84cf198a057409b813302c605d404080b701ee00a20c1c0dd07f503de05e833d010215f41fd8477065a03dc06e817b847201a20b1c175067a133c3608163026617e4359868112761984293854700d2019446185d880cb020403241758e6a02820b1c6350d1d05862fc847682bb1b04223844907b505460cd82b7033d051635f85110cee15d42db880b105904fe14580f4827321bc1fb4131851610642024119828246e2087c2f3119903d60eb80710d6a0bcc9dd920e814f031c841834d0dcd029605286b72625029659486b116550256970800480ff0d043f0407d81f201a407a854b010e01f403f8191249101fe034808701ea152c2a3807f012a2e9c32d801c812b01f407c819080ff01a407a854b010e01fc27c9287010101fe043809507ee1a9491493e300fa03e40e0806901ea029c236807f08b6061a03fc0f9025a4e6203ec069010e03d42a5854703e601f4129856904ba13d404385a70d2e24ea03ec1f300d203d42a5854700fa1a7c4008087174d01f6034807f00fa03d42a3854b010e02541fb81f3014a0f742d4810e814b07cc914856d014a15cc876887d19b200a436d8665054e1082087c4f504a5040630a880281ef30d4367850f277e1c0c5f240f580d2021c04a83f701f201f403f91a9010e30d4367850f277e2a942c0852724524a1c14a8262812b021c04a86cf0a1e0fc492380f901ea171c04380f681eb021c1f880950d9e143c2c086c1277e149486c80f900d208d407a84770ad604040e081c708d2493419c8ca1265e4dac9514101810e4efc29286cf0a1e1604552879b107619dc33085d881eb021c04a86cf0a1e1604360924701ea021c2c092870d3a1a0422788f881eb11ac216808707e20254367850f0b021b0433793bf0a4a01a407a8aa5248e03e411a81e704161e6c41d86770cbe0e3c2c6811f111e0d143a4850b03f21c5c3dd8f7b1d660f5c806409580d2021c2a3854b0d8a025432280fb8ad2097449d8580816300dc56080b0812b01a42a583f1010e02542b380f7a50e0e3a04ac0f900d2098c1f892470d8a18e404390d90416223c2e383390d5a29c40e08c23040622041eb80a7007e148402c8c5f18f204040f6406d810e4c82031c50f101d00f60368082802b19140314011802a0d040e486a5067e071c01e85bd012a41a41fd801101f6443407b40fb8306024a07bc5bd05f64a4c95f82a90a4e239c14c83ec812b00f42de8004807b005401e8dc301520d0413080a100160aec07b82fd00d218947158095112a046204ac203021e04dc04a40f7807a02a46e1801500160014101807b19761c4c36887110e3a1c942d2928f2562082c17d823b233a46d4415804f00be335423b83ef08aa49a407b919305a903de61180fb0a3e03dc29e40fb82ea308a07bcc230a3e0e946b78d24807b005419f8341068600f4970851721fe0dd400780f70afa08ec948833719d6051407d40f7807a104c049409598460cfc1a1830d106205e410b8219188d00f601e80a1002a0d0c172809500d238ac07b831f056e0cdc43488fd00160f2c44a403d814200541018341012a051407b82b705560ae40058069021e32540c5803c821f0d0c12b830c81ef06e40e092a3033e0fd427b8e2b106204e204ac015067e0d0c11d919d25220adc47c4015802a16f40028161220e18040494015802a013404a83ff07f216fc2dc827d003626e402e805f08f20a7c15f40a18afa001204ac04d002a4b8400d800507f216fc2dc827d08f211ec04a829f108e1b2a04ac0b500360adc1568043236a0a6406c805f07d9013600a92e104f2019c172801b000a15f42df85b907de09f402680a904be098426787f3016a26e460d874b00be05cc0b1819302e220543d486cb10f60b1c30e86050bbe0254050837116ae)))) (q (q (q (ReplayFast.packedGroup 6 0x33c259938900ce22dc2359386832300640438153115e2f1c0b584ad2719054e00c80870672054c00c8087169e06446e180a1046d064607c801882d70cdc0b54171810e054a0b5c087017a054e00b8262821b0064043821b115d01860868019010e018403e8237169d043632880618032021c5a782fb00c1033e50b82831471018600c808704722d3a00cc9db061a04cc0678a3113b6006435f84a902d5006600c828113b6033c518857d085100664ed8061137604340678a3113920c8c00c406193b601844c1857d019e28c44e4850100334ccc00c40618656276c186931b003605c403080ff802208e2067c153019e260c01c89cb01fe2162030c5490a8a01820a9c9db096a054c140857d16a5054e4ed84b5021b15f44e540ff81fe033c19b810c81ff0c344ed80ff0267153408fc2fb02f6090207fc0cf061a272400c81d901fe043625a898281ff006c9f487eb024204dc09980b7137e11dc24685d11369033e4ed82810afa033c5a940d186621cba067c281096a29cc19b849d095e2d2c5a3817303ca292a032d07718a5005e03281e7002e097c0e592d080cb005c8d48138802f033c2b4801d002e033c2b4825f02a63c74034925704ba0344032811f092a0194086825f019e097406881530ad23c7400b811f03c647040c892b500d2251c0f088c103ce0fc407f41e183c21aac26587b30eb6190c8748a5883c701a40d98691063247041b3829b0322078c1938a6911fe12420f1c06910ee06cc0f383f110d603fc19a8b4e83232b845098b3106962b5208fd0f70fc2047c1f88550823f28dc08f4017819e15a412f81531e3a01a492b887704ba0344086806524820964007801705ba079c00e91c102f206440f180cf02a615a412c801704be01a492b887705ba079c032810d04ba034478e800f003a47040bc88350323470403482d30b5a22e423684ef0982234a0a9c0d10223071411b40d1819e15a42528580819f01942b4857f04ba072c0678305000a1cd4831800f04b219844a58190819f097c0e592570366019412e810d03e60b0416487350222033c330825505360a8c197894b0e161b040a9800d01a243e42799213048233640f141538f2e11ea067c25d00ca0b2439a825f039615a49208259019e495c9bf868f106e0fb411b82e1227a054c0f1c7e1023d043612e81ed01a60d0c0f181f304be4e6c128806909fe04348ed41ed84ba097c0f18a2080cb01940e5c07d25c2072a032c91d0a2a19ec33b825f10ee15a40f9830f098a01920e5c00502f50586209800481d7158c2d140e383be4584075407983963c040718f0f00f20e9478281ed000a3ba41d581f11be501e60718f0f03da072c7808ed3007e14340b081fb0e261b4438c87650e221b3444b80791e0a14740fc820108aa0e241ec83fb01f20f5c7384201989e48e20fcc16103963c04769803f0a1a07ec38986d101c63c3c03c8f052472189438c8765112e10b438886cd1be649cc91e40799da6038c787807903963ba407181ed000a07c611c802a81c7038c6f981ed0396001478081f1074e3c1411b913c83e3038c6f981ed1dd207c407080e507f639c412f9115143907c60e58f011da6038c6f9850d0fda3b620b0ced31dd2088c11281608397072c0f880e3221a07b465c8ee907fe04e40d99257261246a418b81f7860a08da0e5c1f10a26418c007910d1ce20dd40f68cb908e2153c9a68525251220ec1d88c9d039507c60f892e11be507d6105806883e33ba40f88dc31ce107c60e58f0f01ca4a34782909b1da507b676981ed0b7a3c3a0f6c1ed00f301e46f941eda5c23c04043836b03da3c1402f83d7137239c20f6ced31e02038c78785a51dd200fc283822503fa461c4aa41619be63c3c071c0e3248e3c02071c07d02c2082c11a8ed31dd23b6477882930e221c7405a919d03da3c1402c8521070e17d46b7826505960b3476e80e3061624f20f6c07d00be4fe44dc864680f33b640f68e7100f2370c78041ed9db201e478090ff001e3ba4072909b1e0a1ddc0e5c3d51e1501e610f851f00a200c40fe87110e3a082438986d10e321b7c28383ab0a7e01e412382070d6219c20e3c3e324d105fe0bf84c4833300f4005410399b2040a09dc509079d03760f8927e807b098401e873501ba02a403b817481bb037404380110e6a05ec02b40dd81ba0d040b09067258a015a06ec5450a9a4afa01ec13b007a0aec06e8d731992308c6178d33033243ba01ec341007a037415d81c70d4201fc35985fd05ce12bc278413b807a01a206ec03d02c2419c32280dd0aa900f60e582bb03d2072c322844f057614443508047046e04ec01e847b007249520f4c07d046d072e15d82388277011c09d80b5038b01f40bd41458a2a051451d41c3816a26e423d934100ba016c0f286e0837b124c24e8b2c834f0c1412041a5a28e1f9a0d0c5c31a05067e1f8847a83231bdc17e41878a8a0902095c2270255057602492a4824f170c083863f0f763dec09385e70d5205541834123888e438a071cfb51ede061c071826704be3e52071cf6f033e38bc028815d0b7a143c79a81911fca0a4c388871d007e1434106838701c63f9c28d913d0246153a0cfc15d1e6a3dbc0c88fe505261c4438e8725030e083412f8f9504ce0e1c3ed8fe727f23faa0aecf351ede06447f282930e221c740c3820d1fda) (ReplayFast.packedGroup 6 0x1f4297808716ba1ae450d81d903d20b9417d82f7060a2d7c59c85df0a220ae431487e50eb61fa41a9816b02e229d405d832720ca02846d6423b85ee07a497c41458cfe02040a24213899e084a0bfc07115ed0006000817e838700040e1414580020512026c0010099018e0008062802b000400a42258002118208ac0010229087e0008324843b00041a8409d80020272079c00101e50436000810c843700043564219800220ea10bc0010989084e0008808840b000442042038002202a019c001006507f6000827283f3000416f41ef80021eda0f6c0010f350786000877e839b00042ea41c980021d2a0e0c0010b5106e60008632834b00042fd41a1800207320cec00110890666145905c82df143c293816e82eb0cdc9f4416f8002153c33187ae82d3000435f865f0efd058e000819311ba0654019415d8b0a449c1a687890f8a1e7498585b0824f075c8b8410583b24572081c59b2265037600087ae8193141c4a9405581a6015205cc2fb06560b6a04cc3e304e101fe10580691c5501ee2b383f127e649a441b406d80da379c9708ef300f60f5c1e88e671dee03e4647814727d20ffa03dc57d00da379c9708ef31dbe0f5c1e88e671dee010412f8567038e107c07c8099211a3bd477c83a5003101b60368dc304c6145c03d92170b4a15a47678e6707aa3bdc846928d1df2058c77a407b80da145c1ba86010afa01b46e181711cce0f5477b83ff0762040a036cedf00da088c767406d9de601b412f8edb1dbe3b3c38687110e3a01ec77a82071dad01ee0e383d11ded01b676f8ef31d9e1c3438c86df1cce098c19480e502de41c41f18ef480ab093c13a405183ae44848dc403d849e0c540df81a4806b2e1c17982eb144d002e03683fe800300d4005800125c2004411b403580024b8401e400b8686002c028808500aa006c01a80010a2e16f42bb90ff001e112c67583cd00220d7c03f8cff18d101566e1800080a301a401ec0011b8621da01ad1410001002e6118cc10016084c01e8d4c801701546a88001245e00d40288625001634cc1a0823b05f901460058d3300aa35440288000806b002c69980551aa2000401a805185724a940ae81ec806b308c6a6851f1982141c01a8c95001634cc02a8d51055e34c401d81fd0e261b4429d87110e3a04140008519039206e491792190c9230a411d8d8518c6014472d88ad133e07bc2ab4055998200d464a803b1846142c02a8d4d042607f438b87bb00f635249268d310b8a02e421f85e681731894000807b1a92110c02a800b1a660d0417e91a1047501ee6118cc100aa35341098035192a00ec0fe87190dea1c443c885c30872433420880658942421202accc1006a3254285803b001634cc611852f007a4b1c3fc8c290e221c5c38e87910f760154698924d1a92170c0838439219a0684207923b0d52049c03285f480ab330401a8c95007a1fe438b87bb0e321bd438887910e661c74611800b1a664b1c61480510a5e142c01d8c13020a17143b080551a9210e486680dd082248c484281a124761aa40b48127039e07e4064838680ab308c0058d33258e30a40288cc1006a325401e87f90e220004289850b00760cfc1a1844324864194631800d070a48d46a18d3f24820d740f78d16807b0004923847e806b1cd4000400b80020b940058d4d006a002c6a6803d1aa200041729067192a18946118cc10172142c3fc87110e2e1ccc3dd81a11a92493414b8d30807b002c6a686450016353400082e5006b01fc923823680170b94611833f03720704297821d001634c401a803d056608e469a819d02f217e403f403d8a5e002c6988035192a49346a48d510a06189c0d087d90e36108c660403585ca0ad411c803480170004005845118460b3410e852f05ca0d046a8859f0c4e08e456f400b98460b3414782e5007a002c162403d992a308c10e852f05ca0152005d22f0003308c000803d011a34cc10e807b001501561a0823f077630a201ec03d00aa02360028077810e004202ac0010a5e05ec000852f068608fc02b887701090006101833f0686000402a803d19060f4c6da924104c5015603d800100ee02342de8174807b02a40cc400191f2000401e805518c601ee1eb820280ab00f402a82b104060d041a182b70b7a268c1eb8c23048a319a02ac07d10ed000600082bd00020adc11c8d73006b167c03f40019846080c6a68ce105261c5c3dd87190dea1c4438e8725041a4a3c65a807b182a0cdc0f08dc7088200d412e8d2b011e099c95c824b000e015400084db09be15742af86f3039e081423987b10bd107866118d4d19c208341a082b30572358411c8d73059a062c52d407b8332320a005cc230a3e080c03b808d00f6002c01f81fd007a1c446438c670e3a0b340f0408d83320232107c45d254d082635c88de840f014c29082171add08064a68afc83f31c243f292dc82db05b42418f5b209907c617c82d283db003c95141e388ee422c44941e1981e001c10440dd86c203720e5c50512a901862778060836315ec2524017810e005a0c8c195007a1b820b2c6a10361054e03e87fc821b059443c40cf94e2245a030c4e70835006600c816b032200640438b4f02a622bc067806116a20bcc9c781d9021a4e34860824d09661d549c487df0396078417b82410a5e11ac99d938683c32cdc5c041cb810e)) (q (ReplayFast.packedGroup 6 0x348401b81230a86023c388871709be137439287bb049602ec2f28285096a02c20a7c02d010a01640468d6901aa053a0b7c059011a0354042802d0b7a057c6b4816f029f35ec25d84b90ce6063c0a787a5096d05be28783d51b1e159c943415f87ae016204cc56501ba1b3a02cc001010a035404c85bd0042016429393bf02be16f429393bf097612f425c819908da2fec0b783de833316f425f84bb09722fb45ea816f87d205ba02cc001010a035404c85bd18e2023463b819900b2057e25f84bd08e211bc5f58bd105160fc44e740598a1e12fc25e85550a9e082c28d8c5b00b20e440af8772833331dc2de852f18d61a340d481af0d0e12f425c81a703322ff45e085ab074e1f3460c86ed00fa039c4ec4199897612e42368199149230041768b8e834f14bc34681a9035e1a1c25c8bb917e60e9c2d58c190f9a01f437680e713a1066620a846d18960c2204cc001011a31ac6388085190a08bc04c85670ad231ec63093d50f0a057e38d870d18ad0266016800101aa31c40468c6b190a0214117815f0132315c31390810e2e1eec2c0866f0bc9057e313815f18ee138c62b8caf0a860eac2e18c1924ba3202010c1f3004231841338c5a813300046388c85011a31ac042822f005a189c0af8c7701aa021c2bd85770b7e006c40883d1013231ea0afc3a51212343204cc4bf07c6026409c846b17b10356000802d010a10ec638842d087e10c46518d9502260f546c780d5021a36240028d6919a20d146bd825d1a42047e08f8cfa829f1c6c66881238a1608848bd410d8b7216fc08640d588ba0262055d0951a190216000802d097e12ec25c8c6519860f541eb8d451a76159c970928d0a2e45041bc8c2b1a8210b464b87d503161c4438c86cd0f460e3425b8d4f0cde4232018c031184208cc67140318452089c6244001805a097c0428d191986000407c8c2b00621f2c38886cd0ed24f546a281c71a82370c0ae8d3a80030214661802d04c2097c68c80011b8602ac1ff8d3b1a9e32ec28787110ed24f546a28c8f07624922042c00104be12f406a8dc3000a0fec88a8085135608e411b83ff1836045c23785d681ab000412f84b901f203540d38123027244545b5412381f203540d380bd04c2000425f84bb07e2370c00290b5160629841d884b516110356000825f097e12ec25c80d502462f8c14480d31605048e25c825f0002035413081390762034c13540d5a22a0fc40698b6a8003097c01685bd000234646a780ab9b86330c69d803f0f961c44366876927aa35140e38d41009b0e94686400184be013409c91150b7e16f42dc8087097a12e42bd8577015600044ec828116c50006043801b000102ae04384bb0972277c1408b68809b00b425f84bb097a0fbc2be804d17ba11bc333404d8af609841f792690b7e16f42dc8087003602ac0438a2b1b8616f40439089009a015a055c0b702e64fa41e487d701aa06ec091402d805a322412f8d2f19ce00b46448d531b86367c0cc8c4d0a1a088c09a870d1b5e1c440e3876927aa36f2016cce707aa36f42b38199189a07ac0a78d2f002e488c66c8daf02be367c01680ab213637242de908d07fe09741d8415f87aa36f40a78d2f2446057c6d7414f811e07ac01683d71b3d00b61ea8dbd03323134016873522824a3403c842d1b5e0d74029814f278e041c369419983e206640f48dc9038a36f49708d9f19ce00fc12f8d2f27aa354c1cf878483e332240e28dbd25c20f4c6cf41e98a4e01f42de93e307fe11bc9df41c58332067e3bb83e3013e028c10981388333339c6d792e11b3e057e25f84bd1a26016429083910ee61c6c1498d5282bb12fc25e8053074e0e2a0a7c4431b8904d601f84bf097a088c02983a703f60e8c1c5411f897e12f41068720820b01a419b813481a701f40438dc3000a08da05dc62724c236e205cc1dd26a5009e49a80bb004d028601a89a91436075c0508021020a0b9417482ef16722b2c30b811f16ba1ae40a7852f0a8e152c05c8b6126e607042c189810b662d6c3e780d30eb64d5205cc14f0a5e047c5ae80351352286c08282ef159602841748b3901722d043a783ae829f028450d810505d22ce44328b61023e2d7435c82ef159600d44d480b916820c8c1d786570ea61f0c0a785df0ce9053e08f8b5d0142041450d82e91672185c17280351352194c362819916b5047e050810514360bbc56582e508ad04460a0815c820b04142488b5a820b04143aa86fb006a26a450d80a1168e04642378b58820b00d44d48a1b03ae1fa41ab8b5d0d5e15f45b040a196be2d1c01a89a901422d5450d80f50f3e0bcc9928b590d6a03fc2978e610b6a2ce2050c0a108f5034e5a08fdb064600e45b040a181420fbc5ae40a1806a26a45a38b5f027e286a01ac0bb006a021c49a80a114362d740698b5f0a66043a069c0bb006a021c49a80a114360bbc5ae87e90eaa1bec0ec8b4700ea057c082813d03e22ce205dc01723c5028601a8acb01a601a49cd8a631a2a053a02ac585228900d6050803500aa05ac68a8722806b028468a816b0476021c05d848f006a044452284b513ed04460ec93830eaa1f7c088811f06ca2a0c25a8b88823f2a5c25a8bbc82232ab425a8bf881770bec08840a18142047c0cf8b5f0142286c0438b5d168e0bcc5aa858523ca2ce40439141000a1ffc0e283348143) (ReplayFast.packedGroup 6 0xce01991b4805b044c023802900ae060a00ac0150cfe00b40408630802b29c49448014805b051433b81b8802b18c428893bf00a613ea001c06300ea00ac12f80031a76348408f8cd08007005400183a507a236da001c003002a01d40168c3700c60ea46cc402d802a0e941d380ba8007000c0158001088a03e40a3816d083e323c2b392690902017c1f381f902ca0692001c01500ea000c6ca83a500c6370200ac075000600ac00a8d95005a36cc12f80631a5237049ea8781009900b601580150006337c03a8d951a96143409a8c4501f2467400d804106fe000425e85150ace49a412f813b222a056a00ac075002a00b461b80370ee61b6403a802b1a76097c690820719f500b601580f9233a010400084450b9e030401684cf137202d499c81c8805b00b4000844509722ee42578bc8805b00ac02080f9233a03040008445097612f425c803917822f141ff841d021a2dba00ac001088a00ac024804101f24674060802d022e0052016c059009207d4671870d0e221b340168d0e809301640248063011e1dcc38d807280930004222804900b2021492a84bf097612e410580cf225a15540b48bc507de2ec2067c0591892338c1118d4e810b000432486451aea023c62487730e3601cc1168d4e80e71c34671405980e6013436687bd0a3a012400084450b9e0dfc015804101f207d400d805880e701343b9871b000201cc0428c21057642046184073809a1b343af87730e360d6c64f8073087a3232039c04d0ee61c6c64f85050002111425e82b50576332c039862503c502160428c1c80b3072c86885a50c4a0ffc1fd92550072195416880c08093145400040038056000c02488a70001000e0018059019e328a02cc059000603cc9e34059800610b4067843300b1033e00180cf013e03ce3c9876b0215033e00082b51ab502460008059056a11446ad4059805600041be8ca2800710bc001875f0d9a1e449e380908007000425f84bb097a01649e3809f081a102c001800709ae13741b98391074a0e9c3b9871b019e307415a8c2c819f033c0318cb6819f000403482b504161c3466340598f261dac02c8091809a00b401580010122343c322807d1922113c0e1409182ba018c62483a5011d01663c9876b02ba016404880bb80c63122048c0590f321c6c0318ce300d21434105917880c7000432285bd257e0514944402b80560f5c031405f8a2a19ec2df858080570004209800100563664288805f0b7a046a02fc0cf00c500ae031802b00be1c5c05d405f8f2a00042278445194603546ca402b8122018c0158c37075236240cf80ce8057018c0158d891a7633ec01693cf0ee500ae000805f126203cc10f8d3b014600aa079c67b0cee089423181a481ab10cc9e340a38b7a021c07f40918122018c25f84bb097a12e40518bbf17822ebc1f889c1015e2a64055c17303ca066a051c09100ea328c0318001097e12ec25e84b90146062c54a8a9d153621b41f883ef07aa363c1e18515249219ec32f80aa814701d403184bf0972028c07980d5176503ce03a809100c612fc25d81e5033605cc5d880d587c6033e1ea8d8e8147024400084bf0976028c01c81e5033606fc0b98bb107de033a051c0911aaa000425f84bb09722f145d989151b4e05cc0cd81b70a2a1c1432a84ed07da0f3c222847b090207e2048c0630002114466880010a2a114404885a50b7a07f42bb82111b3213ec69d85070a3634748474091800214540488451097e12e41ea8d8f07c61ddc924882517664bfc00780f300720d3a048c001012211446c440918002028c06a8511021602442de8d8f0237492433b867f0cf602040f093a127ae25a41f28202821700b467d40d58146366468687730e360352048c76d0f061dcc38d84bf097602441e084d503fe334206acd9901774f3469d40ab87fe0fec01c83e5042e2a62051c4510001023e68680371891018e000806318a2023c2288c70813f172408583be811f0f4463d800100c6314415e82b50531018e031842d0002023c3ca93c7088a3202047c71718ae31940478c710526316a047c06308960002031c00100c63214046c0150c8a0512031c06318ee01d46388085887a016203ac4130001018e0008063086610f46408c710b9e117486588a680c701d460c800100c6104c63840638756018a03ac00106f631c421e800106f631c425f84b907a231ec4a783e3013e028c1098bd480c712fc5d683d107c631ea02cc3a501562dda029c565037100de25f84bd25c500ce02e805b032100860108cac805b12fc25e8ab2804311741f1839d07be046c26780328003000401b8517244a016487f9141001e32742218021010e06cc0459248804300b40008085006e01640108517244a159c94690ff2282110c03180e5001e327466e83e500261cd425e84b900a60ffc2be85bf13b227141e7821712ee35543318075115200440c34063815a3112029c3ef08d649241d8825d222a26aa010c0210a2e489460c928d18ee014c2b384bf097a43fc39a800f18a2315c66e87d507ca1c44366923d0722321428d85bd00c6423202cc037005a000439a9141085a01646288c570faa1c443c893d10886320202cc037005a4504216873507aa32b466d87d50e221e449e884431b6500de0af816f00b2023406a8085005a36646b48503045e189c0a7825d19a2))) (q (q (ReplayFast.packedGroup 6 0x2b4c0349018807b22ac18f9407007a454415080db06261b52039c0f709522cca036c4b5166500ee298803b00da00e4100806f80721ae407089e700e24edc56f805105ca01bc19b82db03ae2bac1d787550eb21bec376815901d20484054940280df075c0d68141024e2c74375931d0eae501c89b405180e2460c0d68050807700ec0528531165648143d9875b00da075c07089e7092244dc17280f70fc2218ca03403b814a14c459592050f661d6c3d686eb0f561bec03681d700e2038422689e7226e00ec0938189035a24da036ca0f142214c4503406b941e26740388af88067302405080c5006646da033c33704d1019619c93b526e6187c0a44063810e134c0b8403788d62c7a009c50f006e004a00ac015252617b427a405989da13943b7403b8d76458a019c6ef024d004e06e81e10edd002e28990630026002c31885bd0066026478e40338a26418c009800b0c620dd42de8059001e4434385852513d208640b880fc8017144c1ba85bd20c6004c27792930c2213d40e0803b08e2002a017c8dd033500b60de8033164d00265a68b2d095e2c3a003cdc30a2e4504831800d000e00bc004851720c6003420987350026001c017802d00c601941f7808700ce0e8423c852b00221be2033c02f005a021c1c985950d96073400882c4805f19f433c8225040a118c10c85951af100b694485810742118c0f740098b7e4a241d0846b08da1b22003c0070a2e418c007873525c200bc8a0842d00c6019c2098009005a01ac28593db0ce644143ec90cd0e3610d46e5822b1cdd01ae03c818d020e04a431f8717243601b40358e1d08fa327481f406d9bba08ac765402d88261cd403192e1000e00248a0842d00da041c0168eb7203a39140c5850704561bca016c42d00c6383c016400980de002473c83d5251a3d02037ce8307aa4a347ab4009805e002473183d5251a3b42004d1050a063a041ea928d1ea9001e03380091cfe4b846ec80631d8e1cd47368c9f0e321bd48a0842d00ca0fac0038181024a05543b380111d59001e0048067082639fc9708dd900c63b1c39a8c9f0e221c748a080071d360974748907b1d19001e7648e7f1bb23b1c7368c9f0e2e1eec1158503085a3acc339818d0bca1bcc3128627000e3ab400880e1010e0c14118909c80131cd4031806707aa01cc9468f070316450421692e10e6a019c9468e571ea63c1c7ec806f0a0e03943798009016101ce946903c80df08ac0b3406380c6441a033c45d088601ba032c27f0271018e289852720d21dbc006846d2465017e13081b280bb06fc0974059802a17c427a405385ca16f411c808700360b942de80530d8615dc2bd88110db6000c07b8591066e17bc43d940320a2412c0d082b503ca0ee402684a905cd014e03482e50fc2015c28b808700360cdc2bb8dc306f206d4341404f85e20bcc509404d94522302024c14103ae01c4053404181da1fec4cd403f8a62264201bc08702ae00dc2cc801c806f00dc09c403b810e125c03e808703ee4c7a01bc523006e021c06990b8806f079c1f8852300fa021c96880ea806712a459040318066306a016c03b0ff21c6437a87110f22433403293ee80570a1c4424021818a038a000c001249d007e02e91b48007000c28a910f00061924099806900ad000e043801b0af615dc36185bd00222042000c063000600ac0008021003e48646c4401f80060084000802d003e0aec654401f8006008466b8dab003e10f43dc402d800600846b68dab003e0eac66b802d195210f46c5402d800600840008031088a007c1b580670056498c024801b07a2368c04d802c8063000c0108dab003e335c0298da8804300840208037003e019c00084bf007e01346ba8dc1006204ac2178cb7089e0f446db83e3047a2bfa026c03f0042010401b801f00ce12fc1d5822b009e0134029c42f0f71013e1f1823d15dd01361e88db2807f0084020801f0056000425f84bb097a338c66f83ab009a10bc6468047089e2eb44868bb5176e0e541f188d08043010401b801f00ce12f40108ce3199611741d58233007d008600f8067006e09bc0208037003e019c25e80211aea11741d5803f847a2bca010c0010042111410740218082007c089811d0e1a008438b83ab0e8a32dc6b1803f02aa0bd46874021995e10f41e88020808300dc00f8067000212f403a8d9919a235a411580411b2a111422e820f084e08f467d91b31ab60b3456c404180ea366400f8cd10456141c01b8d690082000403a8ca3089e366400f8cd1193e1c443c8809f012101060aa8107086648ea01bc01f000200dc32480751b32334415d8ca3007e365406a91570f3100de01b802b07a2071c6db403780020aec324801f007e0104026842f006d010600f83ab1966337c21e85411a9500fe01f8000803f014c02c808500e6017c00f403f888a117423b401f811e00ac02080030002335c6d480f90c9207d401f84450112020c23d84771a02013c02d84cf099a350404e801f04ca0322047c0030002017c66b82bb1a0232a46a080d519e20a4a042c05302f601ce0018c3b00560f440e38c3e80bf34b40154059800600ac6d58d2d1891014e001802b0002014c9178d2d1b11014e0158001243230da026c4370ec60d6a024c113008e1cec2e68193032a02cc316814d034100de000835b0ebe1e4404f82af1935) (ReplayFast.packedGroup 6 0x8414581dd1b2e47f449382e505860132010cb290b0e2b3c0108d57124d0086594868b1336006401585fd141a0a2c35793550eaa1e742368b190282008422c8ae68043266c594828b0d5e4d543a88747026e019ca0080a9051e452c0d5920a80330a2c50680f515ed004e006849d002e000400c802508e200ac35481e5026e469c011801315d211ac1918b1b00d622da009c47100561aa4012813703ca469c0118021133211ac4cb803f00250086238802b0d52009409b81e5234e008c238802b027e0082011c96d1416008c2538a05141e077405583570cae02a43a891fd0086452c3a3858322de2802012c471026e00ac179802480330004006849d002e00840298018804b05d4505402180422bd200cc3ef08d611c401586a9003600644b68993132e076497483810f4204243ad867306a50066000849d0032282c010c13702e900661f7846b08e200ac35481d700e2006458088b70ce625f200cc07108d611c401586a903ca031c9928b1702e603d41408acd1bee2b94191915f259a04f4054805d0341003600b89a1001a11c4509802b009e0064598846b07de2bf458f932516110066238802b142604fc57e400d802e0004596800d1662019c4d081df0d76132c3d686eb142602a457e86bb03be01c407381ad00a645b2006d11b165a1aec4d0801b0fa2229424d831f05ca0b9c09b85fd04d20b1c054829d00420c4c05b800d15a9005e0b580008027181c0ec82f30522364c090831f27d100060008889002e004c0438019093a12d4533804714d627b452f847103b208c4015810f0c0e0bcc47f8d931aae05e200cc0011112005c009808714de2cc450986b9039e00dc238802b0c0e013c1008d93031a49d2009c01700020064537849d0026299a00cc017000212d424f8013164d005e000809680270004444801313da11c4023897b00560bcc52f888d00c1004e00084b51112268401b801314262684238802b116e01c457e401383a20c7c0bc81851bc64f9439b8ad5051e2b8417387428003004c03684b1003222ec587865f002e266c0ea8a0d004a0c7c5c881850346378c9f2802b159e0a3c14d80c500022b6a012ca0d002e266c2be8b29051644ec3ac86ed02fe1fba00bca0d039e197c00b83390345005e00b808716521ae4506802b0e8200940be8b9106a61d543ab87df0f922bdc29891ee804b022c904802517224992012c401082a480c58c401980da127c258806f00d2021c00c8b23162201ec012401987e2021c00c847108de00d4578802715fe282458580cd022100662bf801700d20fc4043802b00ca009c03d846b003214c40128a0b16062c5c17991c8804b346c894844500be0ec200ccaf500320154012406580ca23541da8aee80cb00ac29885af0f9e1d6c0158209021e467c0328a0480df01b4258849f00de197c2be8073132a2bc458880af00ea00ac09f8a0880eb2c445788a0900e2050c10a8787067205dc432407380da12c424f806f0c0201ca037cb0d15ea2664037857d164501be505813f08e200aa036c01314d201b4531849914ce01bc2fc807280df297c03789ec80e70ce41d8406f80e625ec037813f005501ce015808714d611340878d1511fd01b60098a6913da01b40158a5f00e6021c23582f314d611341f88a650d620924530406183ae00ac030930514d60fbc53040738056297c4bd89ed05e604c4037c57d14d501b6009847114d1018635885a503ae01c4118907e802712ac46784a30afa27b40ed865f14d6018452f92e70f661d6c03686bd0bee068c18f801300de194c172938280df076c53592e700da217c34f8613007901b6535802b04620bcc439406189920ffa023c46b14c900c609b803122d200140018476806302f401881950326065c040832d0342011c036844702260ab4030846f12ba21fc269406188f6000c030406d80da02f401881950326065c040832d0342011c237806f05fa04b443f80d907f501be15692ac80db04dc0cb8081016e011c23d81630201018600d80d907f9016e03e83fe801b00340654025804a040a02ac4fd00c1010e1418964807b15fc10e403b813a067201cc0a911d9007e00f8011067205ec2de850f0072239c3b740398b7a18e4325821a803f00440bd801f089e023200fc043236a01a4008817b0b7a143c0a9919d003e00e4160803b0c96151c07d403b8a1e16f402d85691b1a1dbc12c81150a4a0c440f684d108f6241423c40398062098a015c02b165e00e41418ad313ce01d468a81d2807300e401e8054807301cc5958055007229b4360803b06422bac33086810c0218ea02acafb00562cbc0398b2b1666074c508806f00f100ee18f803b007b00ac5978073165600e4536913b0eb21bb4508803d133e222c3f7403d80562cbc0398b2b007229b41f88055160d00ee18f8afb00562cbc35c80731656074c50881d906aa1d5c3e491ed0b5e161401d8b0707e2267a015c073165601b45368039166600f45698087133e00ac0419407063e0314508888b23060b9416d87e08107021c4cf80c500e62cac01c8b330d5e28440ee83550eb21bb40938afa807b01cc595806d14da00e45998a11010e267c0ee803d00a601a486087550df62bec4458119163a11ac589914106da0cdc71f406d8afa01b2032c2e500ca1f82039c073095629b203cc105133d01d659789e70506)) (q (ReplayFast.packedGroup 4 0x262de807d00d2007c00a82350a1e00241808ba680130024034805b00fa006c36285470c7200f410d400980fa01a400f8015046a0164004801d04320b22004c525257d000e2e58229044e376a000c00101ee000400b8003001207940068173003212bc4d08a13002603c4034805300962bf41b680711c660cdc0a8803127d1004e50989a102e607940258afd01120db40094019801a00040018009002e28244ca80190056008407a8af08043000c0008009002e003400c8303132a282458a80270f3e01a46fb83ef2282165c4928af115fe01c486180d70071006658a86af132a28242378b0b15e205040388019004e0344029892522bd00660f28af108de2c2c36286af132a28240b9801b00924edc57f8ad707de2c44028803305ca168406f803b03421564470814b078a00a405f802e802701c4711400d8006003458a8499164d0036257849d1619000e00684a9002e0004009802d133600640108023004a0c7c0018268804b283401a86af004900d60a0846d1631009657b8a0d00e2457a011c5fd0d860b9402685bd10450086009800d09521d0400684a900262bdc000802d002e266c01080c5159e06b40618af700562834038836322a2249a010c6af1336019c05480b9141a01040388d57124e4b3200ccb29133604dc00c802b0bfa) (ReplayFast.packedGroup 3 0xa0004005800700060024003400b801a0bec0058009046d002e11c800a801b0014000c06901de0002001c00d0006028c0344003800a000c02b400d800a4d8a005c07f0001000e2098002800f001411c4003801a4b846e180050016450487f8443000e000c0568e5d1c0a08a471c400d8016001468592e1000f0014000800b0481000e001882e800b01dc0b0809302c2001404a8304800b004404381b1000a18f432781ef250e018a002c087000a450400682fd08f2001c936400d800201a404384d307e200140d8914120c6003c66e91bd0826110c1db83d50089))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29681 : (runProg 6 (evenMask 217) (s29681,get4 s29681 0) p29681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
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
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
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
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h46 h76 h82 h83 h86 h88 h90 h100 h102 h104 h108 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s29681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3976 u76 76),Z7654,(R u1 Z3 1)⟩,⟨Z922,(R Z4922 u76 76),Z922,Z922⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨(R u90 Z3010 90),(R Z6755 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z188 u76 76),Z4174,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u32 Z1190 32),(R Z5117 u100 100),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2338,Z6079,Z2338,Z2338⟩,⟨(R Z3226 u110 110),(R Z6914 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z406,Z4496,Z406,Z406⟩,⟨Z1452,Z5286,Z1452,Z1452⟩,⟨Z2541,(R Z6259 u83 83),Z2541,Z2541⟩,⟨Z3439,Z7136,Z3439,Z3439⟩⟩,⟨⟨Z671,Z4756,Z671,Z671⟩,⟨Z1770,(R Z5614 u100 100),Z1770,Z1770⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6510,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3663,(R Z7359 u83 83),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4028,Z7735,(R u65 Z29 65)⟩,⟨Z981,(R Z4964 u76 76),Z981,Z981⟩,⟨Z2128,(R Z5963 u82 82),Z2128,Z2128⟩,⟨(R u127 Z3063 127),(R Z6795 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4232,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1267 90),(R Z5155 u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u46 Z2358 46),Z6130,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u127 Z3259 127),Z6963,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z459,Z4624,Z459,Z459⟩,⟨(R u32 Z1503 32),Z5303,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2610 49),Z6311,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R Z7193 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R Z722 u110 110),Z4783,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1815 u100 100),Z5699,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2852 127),Z6570,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3724,Z7447,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4074 u76 76),Z7841,(R u65 Z62 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5039 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2156,Z6000,Z2156,Z2156⟩,⟨(R u108 Z3109 108),Z6830,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z295 u102 102),Z4346,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5192,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6178 u82 82) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),Z7006,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4680,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5447,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2672,(R Z6367 u88 88),Z2672,Z2672⟩,⟨Z3575,(R Z7240 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z749 79),(R Z4862 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,(R Z5775 u100 100),Z1897,Z1897⟩,⟨Z2912,Z6663,Z2912,Z2912⟩,⟨Z3799,(R Z7511 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5065,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u108 Z2219 108),Z6043,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3154 127),Z6882,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z353,Z4448,Z353,Z353⟩,⟨(R Z1392 u83 83),Z5246,(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R u49 Z2524 49),(R Z6222 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z7085 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z591 u44 44),Z4724,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5493,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),Z6438,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,(R (R Z7308 u83 83) u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4896,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z2002 u40 40),Z5828,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2977,(R Z6734 u88 88),Z2977,Z2977⟩,⟨Z3861,Z7591,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3984,Z7688,(R u1 Z12 1)⟩,⟨Z941,(R Z4930 u76 76),Z941,Z941⟩,⟨Z2099,Z5870,Z2099,Z2099⟩,⟨(R u63 Z3025 63),(R Z6763 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4184,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u32 Z1200 32),Z5126,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2342 u110 110),Z6099,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3237 63),(R Z6922 u83 83),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4512,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1471 u31 31),Z5291,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2549 49),(R Z6270 u83 83),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,Z7149,Z3463,Z3463⟩⟩,⟨⟨Z688,Z4765,Z688,Z688⟩,⟨Z1786,Z5637,Z1786,Z1786⟩,⟨(R u63 Z2820 63),Z6535,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3683,(R Z7374 u83 83),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4040,Z7745,(R u65 Z34 65)⟩,⟨Z985,(R Z4987 u76 76),Z985,Z985⟩,⟨Z2134,(R Z5974 u88 88),Z2134,Z2134⟩,⟨Z3093,(R Z6800 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z247,Z4244,Z247,Z247⟩,⟨Z1287,Z5174,Z1287,Z1287⟩,⟨(R u46 (R u38 Z2362 38) 46),Z6135,(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨(R u63 Z3265 63),Z6973,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4640,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5307,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2632 113),Z6327,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,(R (R Z7205 u82 82) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z730 15),Z4806,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1828,Z5706,Z1828,Z1828⟩,⟨Z2877,Z6579,Z2877,Z2877⟩,⟨Z3758,Z7458,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4098 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1045 u22 22),(R Z5047 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2172,Z6019,Z2172,Z2172⟩,⟨(R u108 Z3113 108),Z6840,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z314 15),Z4354,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5214,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2454,(R Z6186 u82 82),Z2454,Z2454⟩,⟨(R Z3316 u96 96),Z7026,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z551 79),Z4692,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1621 32),(R Z5467 u100 100),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨Z2686,(R Z6378 u88 88),Z2686,Z2686⟩,⟨Z3591,(R Z7251 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z754 79),(R Z4866 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1919 u102 102),(R Z5785 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2932 49),Z6707,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3829,(R Z7522 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z149,Z4142,Z149,Z149⟩,⟨Z1132,Z5069,Z1132,Z1132⟩,⟨Z2241,Z6054,Z2241,Z2241⟩,⟨(R u127 Z3165 127),Z6891,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z376 u40 40),Z4456,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u32 Z1400 32),Z5255,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2528 113),(R Z6234 u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3394,(R Z7094 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z633 15),Z4732,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5499,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6455,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3642,(R (R Z7312 u83 83) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4902,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u104 Z2009 104),Z5835,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2990 u26 26),Z6738,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3868,Z7606,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4000,Z7696,(R u65 Z21 65)⟩,⟨Z973,(R Z4935 u76 76),Z973,Z973⟩,⟨Z2108,Z5883,Z2108,Z2108⟩,⟨(R u127 Z3045 127),(R Z6776 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4196,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1247,Z5135,Z1247,Z1247⟩,⟨Z2347,(R Z6107 u83 83),Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z6940,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4568 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1491,Z5295,Z1491,Z1491⟩,⟨(R u113 Z2569 113),(R Z6290 u83 83),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3488,(R (R (R Z7174 u82 82) u83 83) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z692,(R Z4774 u100 100),Z692,Z692⟩,⟨Z1791,Z5647,Z1791,Z1791⟩,⟨(R u127 Z2834 127),Z6540,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3697,(R Z7396 u83 83),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4048,Z7767,(R u1 Z38 1)⟩,⟨Z989,(R Z4999 u76 76),Z989,Z989⟩,⟨(R u46 Z2142 46),Z5983,(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R Z3097 u44 44),Z6818,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z268 u22 22),Z4252,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1320 90),Z5183,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u46 (R u38 Z2366 38) 46),Z6146,(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,⟨(R u63 Z3269 63),Z6982,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4652,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u86 Z1534 86),Z5311,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2664,(R Z6350 u88 88),Z2664,Z2664⟩,⟨Z3547,(R (R Z7214 u82 82) u88 88),Z3547,Z3547⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4811,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5763 u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R Z2883 u40 40) u54 54),Z6606,(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩,⟨Z3763,(R Z7491 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4108 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),(R Z5053 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2182,Z6031,Z2182,Z2182⟩,⟨(R u108 Z3117 108),Z6848,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z331 79),Z4362,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1357,Z5219,Z1357,Z1357⟩,⟨(R u108 Z2499 108),(R Z6195 u82 82),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3320,(R Z7045 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R Z562 u76 76),Z4706,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5471 u100 100),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R Z2696 u100 100),(R Z6398 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3614,(R Z7262 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z760 15),Z4885,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u46 (R u38 Z1929 38) 46),Z5817,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u113 Z2947 113),Z6719,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3842,(R Z7530 u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z159,Z4158,Z159,Z159⟩,⟨(R Z1153 u31 31),Z5090,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 Z2280 108),Z6063,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u46 Z3183 46),Z6900,(R u46 Z3183 46),(R u46 Z3183 46)⟩⟩,⟨⟨Z380,Z4464,Z380,Z380⟩,⟨(R u32 Z1412 32),(R Z5270 u100 100),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2532 113),(R Z6246 u83 83),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,Z7117,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z647 79),(R Z4739 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u38 Z1725 38),Z5507,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2744 113),Z6470,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3649,(R Z7332 u83 83),Z3649,Z3649⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4909 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2065 104),Z5846,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2997,Z6745,Z2997,Z2997⟩,⟨Z3881,Z7635,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,Z7711,(R u65 Z25 65)⟩,⟨Z977,(R Z4958 u76 76),Z977,Z977⟩,⟨Z2113,Z5955,Z2113,Z2113⟩,⟨(R u127 Z3056 127),Z6785,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4208,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1260 u26 26),(R Z5151 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u46 (R u38 Z2353 38) 46),Z6118,(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,⟨(R u127 Z3253 127),(R Z6951 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4578 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1496,Z5299,Z1496,Z1496⟩,⟨(R u113 Z2575 113),(R Z6295 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3495,(R (R Z7180 u82 82) u83 83),Z3495,Z3495⟩⟩,⟨⟨Z718,Z4779,Z718,Z718⟩,⟨Z1811,Z5652,Z1811,Z1811⟩,⟨(R u127 Z2846 127),Z6559,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3706,Z7424,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4056 u76 76),Z7786,(R u1 Z42 1)⟩,⟨(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R Z5018 u76 76) u100 100),(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨Z2146,Z5992,Z2146,Z2146⟩,⟨(R u108 Z3105 108),Z6823,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z284,(R Z4332 u100 100),Z284,Z284⟩,⟨(R u90 Z1327 90),Z5188,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6166,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6992,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4664,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5436,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2668,(R Z6362 u88 88),Z2668,Z2668⟩,⟨Z3559,(R Z7228 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z745 79),Z4835,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1879 38),(R Z5770 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u118 (R u104 Z2888 104) 118),Z6620,(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,⟨Z3771,(R Z7502 u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4116 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1075,Z5058,Z1075,Z1075⟩,⟨(R Z2212 u44 44),(R Z6038 u83 83),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3138 63),Z6860,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4422,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,Z5241,Z1371,Z1371⟩,⟨(R u49 Z2512 49),(R Z6202 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3328,(R Z7067 u83 83),Z3328,Z3328⟩⟩,⟨⟨(R Z587 u44 44),Z4714,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1659,Z5488,Z1659,Z1659⟩,⟨Z2700,Z6410,Z2700,Z2700⟩,⟨Z3618,(R Z7282 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4890,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z6725,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3849,(R Z7540 u88 88),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z164,Z4166,Z164,Z164⟩,⟨(R Z1179 u88 88),Z5098,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6070,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u118 Z3212 118),(R Z6906 u82 82),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u104 Z392 104),Z4484,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1424 90),(R Z5274 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2536 113),(R Z6254 u83 83),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3432,Z7125,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z658 79),(R Z4748 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5597,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6494,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3656,(R Z7343 u83 83),Z3656,Z3656⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z4916 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5852,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u90 Z3004 90),(R (R Z6750 u82 82) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨(R Z3934 u100 100),Z7646,(R Z3934 u100 100),(R Z3934 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3978,Z7657,(R u1 Z5 1)⟩,⟨Z938,(R Z4924 u76 76),Z938,Z938⟩,⟨Z2084,Z5865,Z2084,Z2084⟩,⟨Z3012,(R Z6756 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4176,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u32 Z1191 32),Z5120,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2339,Z6090,Z2339,Z2339⟩,⟨(R u63 Z3233 63),(R Z6916 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4506,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1464,Z5287,Z1464,Z1464⟩,⟨(R u49 Z2543 49),(R Z6260 u83 83),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,Z7142,Z3452,Z3452⟩⟩,⟨⟨Z676,(R Z4758 u100 100),Z676,Z676⟩,⟨Z1773,(R Z5615 u100 100),Z1773,Z1773⟩,⟨Z2806,Z6522,Z2806,Z2806⟩,⟨Z3665,(R Z7361 u83 83),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4032,Z7738,(R u65 Z30 65)⟩,⟨Z982,(R Z4965 u76 76),Z982,Z982⟩,⟨Z2130,(R Z5966 u83 83),Z2130,Z2130⟩,⟨Z3068,(R Z6796 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z238 65),Z4238,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1268 90),(R Z5156 u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u46 (R u38 Z2359 38) 46),Z6131,(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,⟨(R u127 Z3260 127),Z6970,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z472,Z4628,Z472,Z472⟩,⟨(R u32 Z1504 32),Z5304,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2621 113),Z6312,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3506,(R (R Z7202 u82 82) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R Z723 u110 110),Z4800,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1817,Z5702,Z1817,Z1817⟩,⟨Z2855,Z6571,Z2855,Z2855⟩,⟨Z3747,Z7450,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4084 u76 76) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5040 u76 76),Z1023,Z1023⟩,⟨(R u108 Z2164 108),Z6006,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3110,Z6836,Z3110,Z3110⟩⟩,⟨⟨Z300,Z4348,Z300,Z300⟩,⟨(R u90 Z1337 90),Z5209,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6179 u82 82) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),Z7013,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4684,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5451,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2673,(R Z6370 u88 88),Z2673,Z2673⟩,⟨Z3578,(R Z7245 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z750 79),(R Z4863 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,(R Z5776 u100 100),Z1911,Z1911⟩,⟨(R u49 Z2920 49),Z6670,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3823,(R Z7512 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4130,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5066,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u108 Z2223 108),(R Z6046 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3162 127),(R Z6884 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z359,Z4450,Z359,Z359⟩,⟨(R Z1393 u83 83),Z5251,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u113 Z2525 113),(R Z6223 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,(R Z7086 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z618,Z4726,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5495,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6439,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3637,(R (R Z7309 u83 83) u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z786 79),Z4897,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2004 104),Z5829,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2987 u26 26),Z6735,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3863,Z7594,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3990,Z7689,(R u1 Z18 1)⟩,⟨Z970,(R Z4932 u76 76),Z970,Z970⟩,⟨Z2104,Z5871,Z2104,Z2104⟩,⟨(R u63 Z3030 63),(R (R Z6765 u83 83) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4186,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u32 Z1202 32),(R Z5128 u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2343 u110 110),(R Z6102 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3241 63),(R Z6924 u83 83),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4560 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,Z5292,Z1478,Z1478⟩,⟨(R u49 Z2550 49),(R Z6272 u83 83),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,Z7151,Z3464,Z3464⟩⟩,⟨⟨(R u46 Z689 46),Z4769,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1787,Z5638,Z1787,Z1787⟩,⟨(R u63 Z2821 63),Z6536,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3684,(R Z7376 u83 83),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z35,Z4042,Z7747,Z35⟩,⟨Z986,(R Z4988 u76 76),Z986,Z986⟩,⟨Z2135,(R Z5975 u88 88),Z2135,Z2135⟩,⟨(R Z3094 u44 44),(R Z6803 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u38 Z251 38),Z4246,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u90 Z1315 90),Z5175,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u46 (R u38 Z2363 38) 46),Z6138,(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨(R u63 Z3266 63),Z6974,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4644,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5308,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2634 113),Z6338,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3522,(R (R Z7206 u82 82) u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z732 15),Z4807,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1834,Z5707,Z1834,Z1834⟩,⟨(R (R Z2880 u40 40) u54 54),Z6591,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,⟨Z3760,Z7465,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4100 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u22 22),(R Z5050 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2176 108),Z6026,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 Z3114 108),Z6842,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z317 15),Z4356,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1341,Z5215,Z1341,Z1341⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6187 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3317,Z7035,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z555 79),Z4696,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1623 32),(R Z5468 u100 100),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2688,(R Z6379 u88 88),Z2688,Z2688⟩,⟨Z3595,(R Z7254 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z755 79),(R Z4867 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1920 u102 102),(R Z5786 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2940 113),Z6713,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3830,(R Z7523 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z155,Z4144,Z155,Z155⟩,⟨Z1135,Z5070,Z1135,Z1135⟩,⟨(R u108 Z2269 108),Z6055,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3166 127),Z6893,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z377 u40 40),Z4458,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u32 Z1401 32),Z5256,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2529 113),(R (R Z6238 u83 83) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,Z7108,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z634 15),(R Z4733 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,Z5503,Z1712,Z1712⟩,⟨(R u113 Z2738 113),Z6458,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,(R (R Z7317 u83 83) u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4903,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2010 104),Z5840,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2991 u26 26),Z6739,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3874,Z7611,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,Z7702,(R u65 Z22 65)⟩,⟨Z974,(R Z4936 u76 76),Z974,Z974⟩,⟨Z2109,(R Z5899 u88 88),Z2109,Z2109⟩,⟨(R u127 Z3049 127),(R Z6778 u83 83),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4202,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1256 u26 26),Z5136,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u46 (R u38 Z2350 38) 46),Z6110,(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨(R u127 Z3249 127),(R Z6947 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4572 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1493,Z5296,Z1493,Z1493⟩,⟨(R u113 Z2570 113),(R Z6291 u83 83),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3489,(R (R Z7176 u82 82) u83 83),Z3489,Z3489⟩⟩,⟨⟨Z702,Z4776,Z702,Z702⟩,⟨Z1808,Z5648,Z1808,Z1808⟩,⟨(R u127 Z2837 127),Z6546,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3699,(R Z7400 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4050 u76 76),Z7770,(R u1 Z39 1)⟩,⟨Z990,(R Z5001 u76 76),Z990,Z990⟩,⟨(R u46 Z2143 46),Z5986,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3099,Z6819,Z3099,Z3099⟩⟩,⟨⟨Z275,Z4320,Z275,Z275⟩,⟨(R u90 Z1321 90),Z5184,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u46 Z2367 46),Z6147,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u63 Z3270 63),Z6986,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4656,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u86 Z1535 86),Z5312,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2665,(R Z6354 u88 88),Z2665,Z2665⟩,⟨Z3553,(R Z7217 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z742 79),Z4812,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1873 38),(R Z5764 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2884 u40 40),Z6607,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3764,(R Z7498 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4110 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),(R Z5054 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2187 u110 110),Z6032,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3119,Z6850,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z334 79),Z4364,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1364 u31 31),Z5220,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2509 49),(R Z6196 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,(R Z7052 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z567,Z4708,Z567,Z567⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5472 u100 100),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2697 u100 100),(R Z6399 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3615,(R Z7266 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4886,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1931 38),Z5818,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2952 113),Z6721,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3843,(R Z7533 u88 88),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z160,Z4160,Z160,Z160⟩,⟨(R Z1154 u31 31),(R Z5092 u100 100),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6064,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u46 Z3196 46),(R (R Z6901 u82 82) u83 83),(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u104 Z383 104),Z4466,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u32 Z1413 32),(R Z5271 u100 100),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2533 113),(R Z6248 u83 83),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,Z7118,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4741 u76 76) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1736,Z5508,Z1736,Z1736⟩,⟨(R u113 Z2745 113),Z6482,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,(R Z7333 u83 83),Z3651,Z3651⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4911 u76 76) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2066 104),Z5847,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u90 Z2998 90),Z6747,(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3883,Z7640,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4022,Z7720,(R u65 Z26 65)⟩,⟨Z978,(R Z4959 u76 76),Z978,Z978⟩,⟨Z2115,Z5958,Z2115,Z2115⟩,⟨(R u127 Z3057 127),Z6790,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4216 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1262 90),(R Z5152 u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u46 Z2354 46),Z6119,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u127 Z3254 127),(R Z6953 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4580 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1497,Z5300,Z1497,Z1497⟩,⟨Z2594,Z6298,Z2594,Z2594⟩,⟨Z3496,(R (R Z7182 u82 82) u83 83),Z3496,Z3496⟩⟩,⟨⟨(R Z719 u110 110),Z4780,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1812 u100 100),(R Z5671 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2847 127),Z6560,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3716,Z7426,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4062 u76 76),Z7795,(R u1 Z43 1)⟩,⟨(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R Z5019 u76 76) u100 100),(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨(R u46 Z2153 46),Z5995,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3106,Z6826,Z3106,Z3106⟩⟩,⟨⟨(R u86 Z285 86),Z4340,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u90 Z1330 90),Z5189,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6170 u82 82) u83 83),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6993,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4668,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u90 Z1545 90),Z5439,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2669,(R Z6363 u88 88),Z2669,Z2669⟩,⟨Z3560,(R Z7229 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z746 79),(R Z4839 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1880 38),(R Z5771 u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u118 Z2896 118),Z6626,(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3774,(R Z7503 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4118 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1110 86),Z5060,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2214 u44 44),(R Z6039 u83 83),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3151 127),Z6862,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4432 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1388 u83 83),Z5243,(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨(R u49 Z2514 49),(R Z6203 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3335,Z7071,Z3335,Z3335⟩⟩,⟨⟨(R Z588 u44 44),Z4716,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5490,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2712 49),Z6411,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3619,(R Z7291 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z765 15),Z4891,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1996,Z5822,Z1996,Z1996⟩,⟨(R u113 Z2958 113),Z6728,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3854,(R Z7556 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z165,Z4168,Z165,Z165⟩,⟨(R (R Z1180 u83 83) u88 88),Z5099,(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6071,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u118 Z3214 118),(R Z6907 u82 82),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u104 Z394 104),Z4486,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1435 90),(R Z5275 u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2537 113),(R Z6255 u83 83),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,Z7128,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z659 79),Z4751,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1762 u100 100),(R Z5610 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6495,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3658,(R Z7350 u83 83),Z3658,Z3658⟩⟩,⟨⟨(R Z887 u22 22),(R Z4917 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5853,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u90 Z3006 90),(R Z6752 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3958,Z7649,Z3958,Z3958⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3980,Z7659,(R u1 Z6 1)⟩,⟨Z939,(R Z4925 u76 76),Z939,Z939⟩,⟨Z2095,Z5868,Z2095,Z2095⟩,⟨Z3018,(R Z6758 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z190 u100 100),Z4180,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1192,Z5123,Z1192,Z1192⟩,⟨Z2340,Z6091,Z2340,Z2340⟩,⟨(R u63 Z3234 63),(R (R Z6918 u83 83) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4508,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1468 u31 31),Z5288,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2544 49),(R Z6262 u83 83),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,Z7144,Z3456,Z3456⟩⟩,⟨⟨(R u46 Z681 46),Z4760,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1774,Z5635,Z1774,Z1774⟩,⟨(R u63 Z2814 63),Z6530,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R Z7367 u83 83),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4036,Z7740,(R u65 Z31 65)⟩,⟨Z983,(R (R Z4981 u76 76) u100 100),Z983,Z983⟩,⟨Z2131,(R Z5968 u83 83),Z2131,Z2131⟩,⟨Z3071,(R Z6797 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z239 65),Z4240,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1271 90),Z5169,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u46 Z2360 46),Z6132,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u127 Z3261 127),Z6971,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4632,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1510,Z5305,Z1510,Z1510⟩,⟨(R u113 Z2622 113),Z6314,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R (R Z7203 u82 82) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z727 15),Z4801,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1821,Z5704,Z1821,Z1821⟩,⟨Z2859,Z6572,Z2859,Z2859⟩,⟨Z3749,Z7452,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4092 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1037,(R Z5041 u76 76),Z1037,Z1037⟩,⟨(R u108 Z2165 108),Z6007,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3111 108),Z6838,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z308 15),Z4350,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5210,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6182 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),Z7015,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4688,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1617 32),Z5452,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2680,(R Z6371 u88 88),Z2680,Z2680⟩,⟨Z3585,(R Z7248 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z751 79),(R Z4864 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1912,(R Z5779 u100 100),Z1912,Z1912⟩,⟨(R u49 Z2921 49),Z6671,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3826,(R Z7514 u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4138,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1129,Z5067,Z1129,Z1129⟩,⟨(R u108 Z2224 108),(R Z6047 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3163 127),(R Z6887 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z365,Z4452,Z365,Z365⟩,⟨Z1394,Z5252,Z1394,Z1394⟩,⟨(R u113 Z2526 113),(R Z6230 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R Z7089 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z621 15),Z4728,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5496,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6450,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3639,(R (R Z7310 u83 83) u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z788 79),Z4898,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2006 104),Z5830,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2988 u26 26),Z6736,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3864,Z7596,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3992,Z7691,(R u65 Z19 65)⟩,⟨Z971,(R Z4933 u76 76),Z971,Z971⟩,⟨Z2105,Z5872,Z2105,Z2105⟩,⟨(R u63 Z3035 63),(R Z6767 u83 83),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z194,Z4188,Z194,Z194⟩,⟨(R Z1205 u22 22),Z5131,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2344 u110 110),(R Z6103 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3244 63),(R Z6926 u83 83),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4562 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1482,Z5293,Z1482,Z1482⟩,⟨(R u49 Z2551 49),(R Z6282 u83 83),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,Z7162,Z3465,Z3465⟩⟩,⟨⟨(R u46 Z690 46),Z4771,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1788,Z5640,Z1788,Z1788⟩,⟨(R u63 Z2824 63),Z6538,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3686,(R Z7385 u83 83),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4044,Z7756,(R u1 Z36 1)⟩,⟨Z987,(R Z4989 u76 76),Z987,Z987⟩,⟨Z2136,Z5979,Z2136,Z2136⟩,⟨(R Z3095 u44 44),(R Z6805 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u38 Z256 38),Z4247,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u90 Z1317 90),Z5176,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u46 Z2364 46),Z6139,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u63 Z3267 63),Z6976,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4646,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1532 90),Z5309,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2645 u83 83),Z6346,(R Z2645 u83 83),(R Z2645 u83 83)⟩,⟨Z3536,(R (R Z7207 u82 82) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z735 15),Z4809,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5761 u100 100),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2881 u54 54),Z6598,(R Z2881 u54 54),(R Z2881 u54 54)⟩,⟨Z3761,Z7467,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4104 u76 76),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1048 u22 22),(R Z5051 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2177 108),Z6027,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3115,Z6845,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z320 15),Z4358,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,Z5216,Z1343,Z1343⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6190 u82 82),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3318,(R (R Z7039 u82 82) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z556 79),Z4700,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1624 32),(R Z5469 u100 100),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨Z2691,(R Z6390 u88 88),Z2691,Z2691⟩,⟨Z3602,(R Z7256 u82 82),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z757 79),Z4882,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1922 u102 102),(R Z5787 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2943 113),(R Z6714 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3831,(R Z7525 u88 88),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z156,(R Z4150 u100 100),Z156,Z156⟩,⟨Z1141,Z5071,Z1141,Z1141⟩,⟨(R u108 Z2271 108),Z6058,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3175,Z6895,Z3175,Z3175⟩⟩,⟨⟨(R Z378 u40 40),Z4460,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1404,Z5257,Z1404,Z1404⟩,⟨(R u113 Z2530 113),(R Z6242 u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,Z7109,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z645 79),(R Z4734 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u38 Z1723 38),Z5504,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2739 113),Z6459,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3645,(R (R Z7319 u83 83) u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4904 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,Z5843,Z2029,Z2029⟩,⟨Z2992,Z6740,Z2992,Z2992⟩,⟨Z3875,Z7631,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,Z7704,(R u65 Z23 65)⟩,⟨Z975,(R Z4953 u76 76),Z975,Z975⟩,⟨Z2110,Z5943,Z2110,Z2110⟩,⟨(R u127 Z3050 127),Z6783,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4204,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1257 u26 26),(R Z5149 u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u46 Z2351 46),(R Z6114 u88 88),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u127 Z3250 127),(R Z6948 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4574 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1494,Z5297,Z1494,Z1494⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6292 u83 83),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3491,(R (R Z7177 u82 82) u83 83),Z3491,Z3491⟩⟩,⟨⟨Z708,Z4777,Z708,Z708⟩,⟨Z1809,Z5650,Z1809,Z1809⟩,⟨(R u127 Z2840 127),Z6547,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,Z7422,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4052 u76 76),Z7773,(R u1 Z40 1)⟩,⟨Z1016,(R (R Z5014 u76 76) u100 100),Z1016,Z1016⟩,⟨Z2144,Z5990,Z2144,Z2144⟩,⟨(R u108 Z3100 108),Z6820,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u86 Z276 86),Z4322,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1324 90),Z5186,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u46 (R u38 Z2368 38) 46),Z6158,(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6989,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z503,Z4660,Z503,Z503⟩,⟨Z1536,Z5431,Z1536,Z1536⟩,⟨Z2666,(R Z6358 u88 88),Z2666,Z2666⟩,⟨Z3555,(R Z7226 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z743 79),(R Z4828 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1874 38),(R Z5768 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2885 u40 40) u54 54),Z6618,(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩,⟨Z3765,(R Z7500 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4112 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1057 86),(R Z5055 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2189,(R Z6034 u82 82),Z2189,Z2189⟩,⟨Z3124,Z6855,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z335 79),Z4366,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1366 u31 31),Z5221,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2510 49),(R Z6198 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R (R Z7054 u83 83) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z579,Z4710,Z579,Z579⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5481,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R Z2698 u100 100),Z6402,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3616,(R Z7269 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z762 15),Z4888,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u46 (R u38 Z1933 38) 46),Z5819,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R u113 Z2953 113),Z6722,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3847,(R Z7536 u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z161,Z4162,Z161,Z161⟩,⟨(R (R Z1176 u83 83) u88 88),Z5095,(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6066,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R Z3199 u54 54),(R (R Z6903 u82 82) u88 88),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u104 Z386 104),Z4468,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1418 u26 26),(R Z5272 u100 100),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2534 113),(R Z6250 u83 83),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,Z7119,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z656 79),(R Z4743 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5591,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u118 Z2781 118),Z6483,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3652,(R Z7334 u83 83),Z3652,Z3652⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4913 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2076 104),Z5850,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u90 Z3001 90),(R (R Z6748 u82 82) u83 83),(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨Z3885,Z7643,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4024,Z7731,(R u65 Z27 65)⟩,⟨Z979,(R Z4962 u76 76),Z979,Z979⟩,⟨Z2122,Z5959,Z2122,Z2122⟩,⟨(R u127 Z3061 127),Z6792,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4224,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1264 90),(R Z5153 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u46 (R u38 Z2356 38) 46),Z6122,(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R u127 Z3256 127),(R Z6956 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4584 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1499,Z5301,Z1499,Z1499⟩,⟨(R u49 Z2597 49),Z6306,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R (R Z7185 u82 82) u83 83),Z3498,Z3498⟩⟩,⟨⟨(R Z720 u110 110),Z4781,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1813 u100 100),Z5684,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2849 127),Z6566,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,Z7444,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4064 u76 76),Z7805,(R u1 Z44 1)⟩,⟨(R (R Z1020 u82 82) u83 83),(R Z5033 u76 76),(R (R Z1020 u82 82) u83 83),(R (R Z1020 u82 82) u83 83)⟩,⟨(R u46 Z2154 46),Z5996,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u108 Z3107 108),Z6828,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u86 Z287 86),Z4342,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 Z1333 90),Z5190,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6172 u82 82) u83 83),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),Z6998,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z512,Z4672,Z512,Z512⟩,⟨(R u86 Z1546 86),Z5440,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2670,(R Z6364 u88 88),Z2670,Z2670⟩,⟨Z3561,(R Z7235 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z747 79),Z4846,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,(R Z5773 u100 100),Z1885,Z1885⟩,⟨(R u118 (R u104 Z2897 104) 118),Z6627,(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩,⟨Z3793,(R Z7506 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4120 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5061,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u108 Z2217 108),(R Z6040 u83 83),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3152 127),Z6871,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4440,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1389 u83 83),Z5244,(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨(R u49 Z2515 49),(R Z6210 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,Z7081,Z3352,Z3352⟩⟩,⟨⟨(R Z589 u44 44),Z4720,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5491,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2713 49),Z6414,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3620,(R (R Z7293 u83 83) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4893,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1998 u40 40),Z5823,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2961,Z6730,Z2961,Z2961⟩,⟨Z3858,(R Z7565 u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z173,Z4170,Z173,Z173⟩,⟨(R u32 Z1187 32),Z5100,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2295,Z6072,Z2295,Z2295⟩,⟨(R u118 Z3218 118),(R Z6909 u82 82),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u104 Z397 104),Z4488,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5276 u100 100),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6256 u83 83),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3436,Z7131,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z660 79),Z4753,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1763 u102 102),(R Z5611 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6498,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3660,(R Z7353 u83 83),Z3660,Z3660⟩⟩,⟨⟨(R Z888 u26 26),(R Z4918 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5857,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u90 Z3007 90),(R Z6753 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩,⟨Z3962,Z7651,Z3962,Z3962⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3982,Z7677,(R u1 Z9 1)⟩,⟨Z940,(R (R Z4927 u76 76) u100 100),Z940,Z940⟩,⟨Z2096,Z5869,Z2096,Z2096⟩,⟨(R u63 Z3024 63),(R Z6761 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4182,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u32 Z1199 32),Z5124,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2341,Z6098,Z2341,Z2341⟩,⟨(R u63 Z3235 63),(R Z6921 u83 83),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4510,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1470 u31 31),Z5290,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2545 49),(R Z6264 u83 83),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,Z7146,Z3460,Z3460⟩⟩,⟨⟨Z682,Z4762,Z682,Z682⟩,⟨Z1785,Z5636,Z1785,Z1785⟩,⟨(R u63 Z2815 63),Z6534,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3680,(R Z7371 u83 83),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4038,Z7742,(R u65 Z32 65)⟩,⟨Z984,(R Z4984 u76 76),Z984,Z984⟩,⟨Z2133,Z5970,Z2133,Z2133⟩,⟨Z3086,(R Z6798 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z244,Z4242,Z244,Z244⟩,⟨Z1280,Z5173,Z1280,Z1280⟩,⟨(R u46 Z2361 46),Z6134,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u127 Z3263 127),Z6972,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4636,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u32 Z1516 32),Z5306,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2623 113),Z6326,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3519,(R (R Z7204 u82 82) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z728 15),(R Z4803 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1822,Z5705,Z1822,Z1822⟩,⟨Z2866,Z6578,Z2866,Z2866⟩,⟨Z3756,Z7455,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4096 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u22 22),(R Z5046 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 Z2166 108),Z6018,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3112,Z6839,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z309 15),Z4352,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5212 u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6183 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),Z7024,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4690,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1620 32),(R Z5466 u100 100),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2682,(R Z6372 u88 88),Z2682,Z2682⟩,⟨Z3589,(R Z7249 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z752 79),(R Z4865 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1918 u102 102),(R Z5783 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2929 49),Z6706,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3828,(R Z7519 u88 88),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,⟨Z1130,Z5068,Z1130,Z1130⟩,⟨(R u108 Z2225 108),Z6050,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3164 127),Z6890,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4454,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u32 Z1399 32),Z5254,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2527 113),(R Z6231 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,(R Z7092 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z622 15),Z4730,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5498,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6454,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3641,(R (R Z7311 u83 83) u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z793 79),Z4901,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2007 104),Z5831,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2989 u26 26),Z6737,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3866,Z7604,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3998,Z7694,(R u65 Z20 65)⟩,⟨Z972,(R Z4934 u76 76),Z972,Z972⟩,⟨Z2107,Z5879,Z2107,Z2107⟩,⟨(R u63 Z3037 63),(R Z6768 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4194,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,Z5134,Z1235,Z1235⟩,⟨(R Z2345 u110 110),(R Z6106 u83 83),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6929 u83 83),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4564 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1490,Z5294,Z1490,Z1490⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6283 u83 83),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3467,Z7171,Z3467,Z3467⟩⟩,⟨⟨(R u46 Z691 46),Z4772,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1789,Z5643,Z1789,Z1789⟩,⟨(R u63 Z2826 63),Z6539,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3688,(R Z7387 u83 83),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4046,Z7758,(R u1 Z37 1)⟩,⟨Z988,(R Z4990 u76 76),Z988,Z988⟩,⟨(R u46 Z2141 46),Z5982,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R Z3096 u44 44),Z6817,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u38 Z262 38),Z4250,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u90 Z1318 90),Z5177,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u46 (R u38 Z2365 38) 46),Z6140,(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6979,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z492,Z4648,Z492,Z492⟩,⟨(R u90 Z1533 90),Z5310,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2647,Z6347,Z2647,Z2647⟩,⟨Z3539,(R (R Z7212 u82 82) u88 88),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z739 15),Z4810,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5762 u100 100),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R Z2882 u40 40) u54 54),Z6599,(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩,⟨Z3762,(R Z7490 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,(R Z4106 u76 76),Z88,Z88⟩,⟨(R u86 Z1051 86),(R Z5052 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2178 108),Z6030,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3116 108),Z6847,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z328 79),Z4360,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1355,Z5218,Z1355,Z1355⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6194 u82 82),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3319,(R Z7042 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z557 79),Z4704,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5470 u100 100),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R Z2694 u100 100),(R Z6391 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3613,(R Z7257 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z759 15),Z4883,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,(R Z5788 u100 100),Z1923,Z1923⟩,⟨(R u113 Z2946 113),(R Z6715 u83 83),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3832,(R Z7528 u88 88),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z158,(R Z4152 u100 100),Z158,Z158⟩,⟨Z1142,Z5072,Z1142,Z1142⟩,⟨(R u108 Z2274 108),Z6062,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3177,Z6898,Z3177,Z3177⟩⟩,⟨⟨(R Z379 u40 40),Z4462,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u32 Z1411 32),(R Z5269 u100 100),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2531 113),(R Z6244 u83 83),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,Z7112,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z646 79),(R Z4736 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u38 Z1724 38),Z5506,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2743 113),Z6462,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,(R Z7331 u83 83),Z3647,Z3647⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4906 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2064 104),Z5844,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u90 Z2995 90),Z6742,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3880,Z7633,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4012 u100 100),Z7709,(R u65 Z24 65)⟩,⟨Z976,(R (R Z4956 u76 76) u100 100),Z976,Z976⟩,⟨Z2112,Z5954,Z2112,Z2112⟩,⟨(R u127 Z3051 127),Z6784,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4206,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1259 u26 26),(R Z5150 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u46 Z2352 46),(R Z6115 u88 88),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u127 Z3252 127),(R Z6949 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4576 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1495,Z5298,Z1495,Z1495⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6294 u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3493,(R (R Z7178 u82 82) u83 83),Z3493,Z3493⟩⟩,⟨⟨Z714,Z4778,Z714,Z714⟩,⟨Z1810,Z5651,Z1810,Z1810⟩,⟨(R u127 Z2841 127),Z6558,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3704,Z7423,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4054 u76 76),Z7784,(R u1 Z41 1)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R Z5017 u76 76) u100 100),(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨Z2145,Z5991,Z2145,Z2145⟩,⟨Z3101,Z6821,Z3101,Z3101⟩⟩,⟨⟨(R u86 Z281 86),(R Z4330 u100 100),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1326 90),Z5187,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u46 Z2371 46),Z6159,(R u46 Z2371 46),(R u46 Z2371 46)⟩,⟨(R u63 Z3272 63),Z6991,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4662,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5433 u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2667,(R Z6359 u88 88),Z2667,Z2667⟩,⟨Z3557,(R Z7227 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z744 79),Z4831,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1875 38),(R Z5769 u100 100),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u118 Z2886 118),Z6619,(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3769,(R Z7501 u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4114 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u86 Z1058 86),(R Z5056 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2211 u44 44),(R Z6035 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3128 63),Z6857,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4368,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,Z5240,Z1370,Z1370⟩,⟨(R u49 Z2511 49),(R Z6199 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z7057 u83 83),Z3325,Z3325⟩⟩,⟨⟨Z586,Z4712,Z586,Z586⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5486,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R Z2699 u100 100),Z6406,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3617,(R Z7271 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z763 15),Z4889,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u46 (R u38 Z1942 38) 46),Z5820,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R u113 Z2955 113),Z6723,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3848,(R Z7538 u88 88),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z162,Z4164,Z162,Z162⟩,⟨(R (R Z1177 u83 83) u88 88),Z5096,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6067,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u118 Z3208 118),(R Z6905 u82 82),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z390,(R Z4476 u100 100),Z390,Z390⟩,⟨(R u90 Z1422 90),(R Z5273 u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2535 113),(R Z6252 u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,Z7120,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z657 79),(R Z4747 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5596,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6490,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3654,(R Z7340 u83 83),Z3654,Z3654⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4914 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z5851,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z3003,(R Z6749 u82 82),Z3003,Z3003⟩,⟨Z3927,Z7644,Z3927,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4026,Z7733,(R u65 Z28 65)⟩,⟨Z980,(R Z4963 u76 76),Z980,Z980⟩,⟨Z2125,(R Z5962 u82 82),Z2125,Z2125⟩,⟨(R u127 Z3062 127),(R Z6794 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4228,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1265 90),(R Z5154 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u46 (R u38 Z2357 38) 46),Z6126,(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R u127 Z3257 127),Z6961,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z455,(R Z4588 u100 100),Z455,Z455⟩,⟨Z1500,Z5302,Z1500,Z1500⟩,⟨(R u49 Z2598 49),Z6310,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R Z7192 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R Z721 u110 110),Z4782,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1814 u100 100),Z5692,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2850 127),Z6567,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3722,Z7445,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4072 u76 76),Z7816,(R u1 Z45 1)⟩,⟨(R (R Z1021 u83 83) u88 88),(R Z5035 u76 76),(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨(R u46 Z2155 46),Z5999,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨Z3108,Z6829,Z3108,Z3108⟩⟩,⟨⟨(R u86 Z290 86),Z4344,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5191,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6174 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),Z7001,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4676,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5444 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2671,(R Z6366 u88 88),Z2671,Z2671⟩,⟨Z3572,(R Z7238 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z748 79),(R Z4861 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1891,(R Z5774 u100 100),Z1891,Z1891⟩,⟨(R u118 (R u104 Z2899 104) 118),Z6662,(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,⟨Z3794,(R Z7509 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4122,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5063 u100 100),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u108 Z2218 108),Z6042,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3153 127),Z6873,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4444,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1390,Z5245,Z1390,Z1390⟩,⟨(R u49 Z2518 49),(R Z6211 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R Z7084 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z590 u44 44),Z4722,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5492,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2718 49),Z6426,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3632,(R (R Z7307 u83 83) u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z767 15),Z4894,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2001 u40 40),Z5824,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2965,(R Z6731 u82 82),Z2965,Z2965⟩,⟨Z3860,Z7589,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z179,Z4172,Z179,Z179⟩,⟨Z1188,Z5101,Z1188,Z1188⟩,⟨(R u46 Z2300 46),Z6078,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u118 Z3221 118),(R Z6911 u82 82),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R Z400 u88 88),Z4490,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1447,Z5285,Z1447,Z1447⟩,⟨(R u113 Z2540 113),(R Z6258 u83 83),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,Z7134,Z3437,Z3437⟩⟩,⟨⟨Z669,Z4755,Z669,Z669⟩,⟨Z1765,(R Z5613 u100 100),Z1765,Z1765⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6502,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3661,(R Z7354 u83 83),Z3661,Z3661⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z4920 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z5862,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z3008,(R Z6754 u82 82),Z3008,Z3008⟩,⟨(R Z3974 u76 76),Z7652,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29681 ok29681)
