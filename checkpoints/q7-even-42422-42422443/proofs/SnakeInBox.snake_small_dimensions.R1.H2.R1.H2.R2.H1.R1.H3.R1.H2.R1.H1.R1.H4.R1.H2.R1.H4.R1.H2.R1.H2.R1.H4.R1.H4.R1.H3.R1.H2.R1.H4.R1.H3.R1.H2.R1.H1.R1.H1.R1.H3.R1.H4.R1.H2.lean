import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s22664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877534855512118) (lf 57349) (lf 57349)) (node (lf 12550758539) (lf 1116992771199598646) (lf 12550758539) (lf 12550758539)) (node (lf 9224371956933029675210) (lf 9002677715489687502856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 114852675792889672658419804)) (node (node (lf 909820593553129611) (lf 702640711002193936) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 134152566751380) (lf 9298239994716249522262) (lf 134152566751380) (lf 134152566751380)) (node (lf 8929278100447367282850) (lf 1044946171204288524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178765)) (node (node (lf 450583) (lf 927827290380304412) (lf 450583) (lf 450583)) (node (lf 12027736546106405347334) (lf 860278798225293332) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15772246187) (lf 1044926379995103270) (lf 15772246187) (lf 15772246187)) (lf 3162451)) (node (node (lf 1564823) (lf 138546787123240) (lf 1564823) (lf 1564823)) (node (lf 16175079631) (lf 108858027065404) (lf 16175079631) (lf 16175079631)) (lf 13724936103172250566708) (lf 107212047908880))) (node (node (node (lf 1335443) (lf 109964249595968) (lf 1335443) (lf 1335443)) (node (lf 11745452175) (lf 963880277192015936) (lf 11745452175) (lf 11745452175)) (node (lf 12839492374438441861148) (lf 74772696760328) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1056891)) (node (node (lf 13892722831) (lf 900799095143661584) (lf 13892722831) (lf 13892722831)) (node (lf 450601) (lf 74773166522376) (lf 450601) (lf 450601)) (node (lf 7047274567) (lf 801722101559345172) (lf 7047274567) (lf 7047274567)) (lf 3522845)) (node (node (lf 1269787) (lf 9298140883638609985564) (lf 1269787) (lf 1269787)) (node (lf 5973286983) (lf 860278799299035172) (lf 5973286983) (lf 5973286983)) (node (lf 7584210991) (lf 129749620555836) (lf 7584210991) (lf 7584210991)) (lf 3375457)) (node (node (lf 15100813457) (lf 1117015860944044072) (lf 15100813457) (lf 15100813457)) (node (lf 1522279352254488594) (lf 1062958370959122502) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 2023543) (lf 900827138327379996))) (node (node (node (lf 1105927) (lf 981894683016511560) (lf 1105927) (lf 1105927)) (node (lf 100617462112403) (lf 1008926169741606976) (lf 100617462112403) (lf 100617462112403)) (node (lf 1843423) (lf 81367887151116) (lf 1843423) (lf 1843423)) (lf 2056383)) (node (node (lf 1812111379) (lf 783712100156768284) (lf 1812111379) (lf 1812111379)) (node (lf 138001260109995) (lf 122605478772748) (lf 138001260109995) (lf 138001260109995)) (node (lf 62129454227497) (lf 747687702123823140) (lf 62129454227497) (lf 62129454227497)) (lf 3506479)) (node (node (lf 51131384569869) (lf 819754091852234792) (lf 51131384569869) (lf 51131384569869)) (node (lf 6107553867) (lf 990882084351082532) (lf 6107553867) (lf 6107553867)) (node (lf 1657395039200706664) (lf 990902974870650954) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3375473)) (node (node (lf 15369412773) (lf 9150548926545760272430) (lf 15369412773) (lf 15369412773)) (node (lf 48934106587207) (lf 1044950569250971730) (lf 48934106587207) (lf 48934106587207)) (lf 66528306077785) (lf 10939269160))) (node (node (node (lf 2751602697) (lf 1117010368419266646) (lf 2751602697) (lf 2751602697)) (node (lf 64324987412501) (lf 8855419050058031251528) (lf 64324987412501) (lf 64324987412501)) (node (lf 942187) (lf 909818389160312844) (lf 942187) (lf 942187)) (lf 17249050873)) (node (node (lf 1220629) (lf 6862999529118679597084) (lf 1220629) (lf 1220629)) (node (lf 532543) (lf 122609103093772) (lf 532543) (lf 532543)) (node (lf 1117024664621465828) (lf 909817290588504100) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260741)) (node (node (lf 221199) (lf 1080963973643681832) (lf 221199) (lf 221199)) (node (lf 761869) (lf 990896932522786854) (lf 761869) (lf 761869)) (lf 16577896691) (lf 3391869)) (node (node (lf 57727112241189) (lf 1135006070465888308) (lf 57727112241189) (lf 57727112241189)) (node (lf 8120901719) (lf 1062977070374420584) (lf 8120901719) (lf 8120901719)) (lf 8255266907) (lf 900827139535339566)))) (node (node (node (node (lf 9518673074317735018500) (lf 1116999922186387510) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 129204361715851) (lf 900822184887844922) (lf 129204361715851) (lf 129204361715851)) (node (lf 9224371956382669815962) (lf 7453223270889304653832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 114852675792886373586534460)) (node (node (lf 1946296333) (lf 927820693310341136) (lf 1946296333) (lf 1946296333)) (node (lf 3691405351) (lf 9150666047623862812768) (lf 3691405351) (lf 3691405351)) (node (lf 893029) (lf 1098993765584617484) (lf 893029) (lf 893029)) (lf 3440913)) (node (node (lf 12282159251) (lf 1080949679992602652) (lf 12282159251) (lf 12282159251)) (node (lf 127007486189767) (lf 105013293056020) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389533805) (lf 8707908131370195288106) (lf 8389533805) (lf 8389533805)) (lf 3359063)) (node (node (lf 270365) (lf 1135017065582231592) (lf 270365) (lf 270365)) (node (lf 15101141137) (lf 120952655151164) (lf 15101141137) (lf 15101141137)) (lf 139104664576181) (lf 963877532305375248))) (node (node (node (lf 1409359877) (lf 117660831105088) (lf 1409359877) (lf 1409359877)) (node (lf 96218744414351) (lf 1117002666804314176) (lf 96218744414351) (lf 96218744414351)) (node (lf 16980353243) (lf 891787498916200456) (lf 16980353243) (lf 16980353243)) (lf 1007711)) (node (node (lf 13892706439) (lf 1008885487811166224) (lf 13892706439) (lf 13892706439)) (node (lf 434217) (lf 1004413776705437704) (lf 434217) (lf 434217)) (node (lf 16577798375) (lf 1062930883168141332) (lf 16577798375) (lf 16577798375)) (lf 3178789)) (node (node (lf 10537361555) (lf 9298239962830412316700) (lf 10537361555) (lf 10537361555)) (node (lf 57729259986953) (lf 105014366797860) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194319) (lf 1098999263142838332) (lf 16175194319) (lf 16175194319)) (lf 3490145)) (node (node (lf 352291) (lf 1135043453861691432) (lf 352291) (lf 352291)) (node (lf 16309248211) (lf 1099000917913403462) (lf 16309248211) (lf 16309248211)) (lf 7986667575) (lf 981891931620196380))) (node (node (node (lf 9597689991) (lf 1117002671837872200) (lf 9597689991) (lf 9597689991)) (node (lf 102816619585683) (lf 1080987063388209216) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843297) (lf 1062930883167813644) (lf 1843297) (lf 1843297)) (lf 1958111)) (node (node (lf 5570453523) (lf 85766202261532) (lf 5570453523) (lf 5570453523)) (node (lf 1126004372998078618) (lf 91265840758796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66527500509225) (lf 801730897652367396) (lf 66527500509225) (lf 66527500509225)) (lf 3359035)) (node (node (lf 85837127663781805736280076) (lf 927840484519739432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129206509461643) (lf 1098983323445657636) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974511) (lf 8560280153176907939914) (lf 1974511) (lf 1974511)) (lf 3482023)) (node (node (lf 30239724199943) (lf 9150404814656219037748) (lf 30239724199943) (lf 30239724199943)) (node (lf 118211661586583) (lf 127556167467096) (lf 118211661586583) (lf 118211661586583)) (lf 136905775554793) (lf 117658683621416))) (node (node (node (lf 79791760605864921497911300) (lf 1080983770423492698) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3557072917) (lf 9150666034429723279432) (lf 3557072917) (lf 3557072917)) (node (lf 1990885) (lf 111055640952844) (lf 1990885) (lf 1990885)) (lf 17249018081)) (node (node (lf 10182836931262867980292) (lf 8043591149838238384156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564859) (lf 14965997580) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 1044925280483475492) (lf 1925227) (lf 1925227)) (lf 3211591)) (node (node (lf 778255) (lf 900822184887795752) (lf 778255) (lf 778255)) (node (lf 12322848423038629232654) (lf 1098983323579875366) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 16577880275) (lf 3539325)) (node (node (lf 2751766537) (lf 7896134304032744914996) (lf 2751766537) (lf 2751766537)) (node (lf 8120901705) (lf 1099008066416705644) (lf 8120901705) (lf 8120901705)) (lf 16980599003) (lf 1008913530592428078)))) (node (node (node (node (lf 1335429) (lf 927843788759089210) (lf 1335429) (lf 1335429)) (node (lf 15906201765) (lf 1080966172667019322) (lf 15906201765) (lf 15906201765)) (node (lf 53332555816989) (lf 8707601867903835865096) (lf 53332555816989) (lf 53332555816989)) (lf 141304224653533)) (node (node (lf 1140973575) (lf 1116971880478474256) (lf 1140973575) (lf 1140973575)) (node (lf 1107989974220161190) (lf 122604673400840) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15906709733) (lf 1044956066809085964) (lf 15906709733) (lf 15906709733)) (lf 3424531)) (node (node (lf 14429905047) (lf 8265042150715703230492) (lf 14429905047) (lf 14429905047)) (node (lf 127008023109831) (lf 945837291984273428) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 990900775847247932) (lf 16175177957) (lf 16175177957)) (lf 3277145)) (node (node (lf 270353) (lf 1008923970718318632) (lf 270353) (lf 270353)) (node (lf 123159128375440) (lf 909835989198389318) (lf 123159128375440) (lf 123159128375440)) (lf 139104933028021) (lf 1080971122617221136))) (node (node (node (lf 106501) (lf 123158389325888) (lf 106501) (lf 106501)) (node (lf 16174669969) (lf 1080977167783411776) (lf 16174669969) (lf 16174669969)) (node (lf 15101304989) (lf 8707773004689676255240) (lf 15101304989) (lf 15101304989)) (lf 2105595)) (node (node (lf 1224988445433233416) (lf 8043681215233716191248) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 991297) (lf 1044940126038065160) (lf 991297) (lf 991297)) (node (lf 16040911015) (lf 7748542319452104507412) (lf 16040911015) (lf 16040911015)) (lf 3309861)) (node (node (lf 12550627475) (lf 837765192095219752) (lf 12550627475) (lf 12550627475)) (node (lf 57730333745161) (lf 1004411579561197604) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911023) (lf 9002920943954426413126) (lf 16040911023) (lf 16040911023)) (lf 3195235)) (node (node (lf 1400995) (lf 837765192497971246) (lf 1400995) (lf 1400995)) (node (lf 16443482323) (lf 1044946177043005514) (lf 16443482323) (lf 16443482323)) (lf 16712130743) (lf 1080971123422527516))) (node (node (node (lf 11208351879) (lf 1080977171206242382) (lf 11208351879) (lf 11208351879)) (node (lf 8929061900174174208146) (lf 1135039055815114816) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12987084341976450695200) (lf 891802890870751244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658067569)) (node (node (lf 12013707411) (lf 981870486713860124) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311931) (lf 97862910623756) (lf 68723839311931) (lf 68723839311931)) (node (lf 136905372803303) (lf 990882084149493796) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)) (node (node (lf 990879889489084564) (lf 1116991671687872552) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1053962173196812426) (lf 860285396503117862) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248952557) (lf 1044956066809086040) (lf 17248952557) (lf 17248952557)) (lf 3277173)) (node (node (lf 127005875298439) (lf 9297996781644673400884) (lf 127005875298439) (lf 127005875298439)) (node (lf 1108007568553951382) (lf 134148203995224) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140754200477940) (lf 123158389325864))) (node (node (node (lf 1812045835) (lf 1080987068958376032) (lf 1812045835) (lf 1812045835)) (node (lf 64325524299813) (lf 9150548944137946316878) (lf 64325524299813) (lf 64325524299813)) (node (lf 1990887) (lf 127550328635404) (lf 1990887) (lf 1990887)) (lf 3187075)) (node (node (lf 99516339626117) (lf 8264961085922410414108) (lf 99516339626117) (lf 99516339626117)) (node (lf 1630403) (lf 127558314950668) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 9003001990056021557284) (lf 16040960235) (lf 16040960235)) (lf 3162443)) (node (node (lf 1319055) (lf 1135009369000722472) (lf 1319055) (lf 1319055)) (node (lf 16040714443) (lf 1044928579018416170) (lf 16040714443) (lf 16040714443)) (lf 16309182643) (lf 3506559)) (node (node (lf 1400875) (lf 8855446060660679245876) (lf 1400875) (lf 1400875)) (node (lf 104575551798932480008470554) (lf 909801896485683208) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 16846250203) (lf 98966985769012)))) (node (node (node (node (lf 1335431) (lf 1008913531397734458) (lf 1335431) (lf 1335431)) (node (lf 11142112669538808283150) (lf 9298167921729048674362) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8389402717) (lf 8707610875103090622472) (lf 8389402717) (lf 8389402717)) (lf 1153060609606975708)) (node (node (lf 5301723143) (lf 8855247882485865283600) (lf 5301723143) (lf 5301723143)) (node (lf 4362526773) (lf 1004392885984198664) (lf 4362526773) (lf 4362526773)) (node (lf 15906676901) (lf 738671706776043540) (lf 15906676901) (lf 15906676901)) (lf 3391773)) (node (node (lf 5972860937) (lf 7896134290838605381660) (lf 5972860937) (lf 5972860937)) (node (lf 8486430125394151096454) (lf 1044940126843371540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 990902974870536252) (lf 1957999) (lf 1957999)) (lf 3490139)) (node (node (lf 6509830161) (lf 1080983764853276712) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 122608834773062) (lf 1728595) (lf 1728595)) (lf 139104664461493) (lf 819744752848519196))) (node (node (node (lf 10000343173) (lf 136352529055808) (lf 10000343173) (lf 10000343173)) (node (lf 32439284441139) (lf 1008923970718318656) (lf 32439284441139) (lf 32439284441139)) (node (lf 794719) (lf 1098953083654438920) (lf 794719) (lf 794719)) (lf 2105535)) (node (node (lf 1187983) (lf 8265069165716397735952) (lf 1187983) (lf 1187983)) (node (lf 33539064487979) (lf 1062972116733624328) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076870068535266164902) (lf 1098959680724205588) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162411)) (node (node (lf 14698373275) (lf 1008901980485435432) (lf 14698373275) (lf 14698373275)) (node (lf 128106595147913) (lf 1004418176631062564) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577380161132323242088) (lf 1098987168514900038) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211625)) (node (node (lf 10773348921001831055364) (lf 1135002771931004974) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16376365266) (lf 1062972121162809418) (lf 16376365266) (lf 16376365266)) (lf 16577781943) (lf 98966985670696))) (node (node (node (lf 13356032135) (lf 981902379597906006) (lf 13356032135) (lf 13356032135)) (node (lf 3557187621) (lf 8265105225299742343240) (lf 3557187621) (lf 3557187621)) (node (lf 1153045214564941984) (lf 990882084149297164) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8658034785)) (node (node (lf 12013756563) (lf 1134992876326158364) (lf 12013756563) (lf 12013756563)) (node (lf 35738221977629) (lf 108864469516300) (lf 35738221977629) (lf 35738221977629)) (node (lf 132506789388489) (lf 7453376408669798318116) (lf 132506789388489) (lf 132506789388489)) (lf 3522881)) (node (node (lf 120957017759892) (lf 900819985864507432) (lf 120957017759892) (lf 120957017759892)) (node (lf 614413) (lf 1004418176765280294) (lf 614413) (lf 614413)) (node (lf 1990771) (lf 9003056064037875679324) (lf 1990771) (lf 1990771)) (lf 3449251)) (node (node (lf 1035927981061849222) (lf 981883680853590068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 66526963769431) (lf 1062970465587028060) (lf 66526963769431) (lf 66526963769431)) (lf 2056315) (lf 819750800632234030))) (node (node (node (lf 13624270987) (lf 1135043458626453624) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 9150566962934502342742) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925315) (lf 1098987168514752524) (lf 1925315) (lf 1925315)) (lf 3293443)) (node (node (lf 810733704834072708) (lf 8855274910680699322396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1630279) (lf 134155384815628) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 801731997163995174) (lf 16040943819) (lf 16040943819)) (lf 3408207)) (node (node (lf 1269903) (lf 119852807749672) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 891817741525762098) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727597867109) (lf 878297594512916496)) (node (node (lf 90068884532267569981440010) (lf 900819985864589366) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 138003542139091) (lf 1062924286097981448) (lf 138003542139091) (lf 138003542139091)) (lf 2072701) (lf 837769597188259894))))) (node (node (node (node (node (lf 155653) (lf 1008913531129298998) (lf 155653) (lf 155653)) (node (lf 15772115115) (lf 1135007169977516086) (lf 15772115115) (lf 15772115115)) (node (lf 8191345281055680184474) (lf 6125057697579801018376) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 114852675792889672658419772)) (node (node (lf 15944059559947) (lf 9297861653864642740240) (lf 15944059559947) (lf 15944059559947)) (node (lf 1098977826827436180) (lf 8855446081551400173658) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7315726437) (lf 1062960569982205964) (lf 7315726437) (lf 7315726437)) (lf 3244301)) (node (node (lf 712727) (lf 963856087936139292) (lf 712727) (lf 712727)) (node (lf 12027736550504451858438) (lf 860280997248581652) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9224444023324234301610) (lf 8707908129171172032550) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195219)) (node (node (lf 1826967) (lf 1008916274136809512) (lf 1826967) (lf 1826967)) (node (lf 15101190289) (lf 122608834625596) (lf 15101190289) (lf 15101190289)) (lf 139104933028083) (lf 900827137522073616))) (node (node (node (lf 1597587) (lf 113260637044800) (lf 1597587) (lf 1597587)) (node (lf 11745419407) (lf 981894675969933376) (lf 11745419407) (lf 11745419407)) (node (lf 15101305051) (lf 990866690986704904) (lf 15101305051) (lf 15101305051)) (lf 1056879)) (node (node (lf 11745222795) (lf 927820693310537744) (lf 11745222795) (lf 11745222795)) (node (lf 991287) (lf 891817738707189768) (lf 991287) (lf 991287)) (node (lf 7047274535) (lf 909808493555843092) (lf 7047274535) (lf 7047274535)) (lf 3359007)) (node (node (lf 3959660571) (lf 9150593952646429409308) (lf 3959660571) (lf 3959660571)) (node (lf 7047028807) (lf 1004393987374891044) (lf 7047028807) (lf 7047028807)) (node (lf 7449731119) (lf 134148203937852) (lf 7449731119) (lf 7449731119)) (lf 3408225)) (node (node (lf 123156108116112) (lf 1135030259721961512) (lf 123156108116112) (lf 123156108116112)) (node (lf 14698602707) (lf 1062972120894373958) (lf 14698602707) (lf 14698602707)) (lf 8121147479) (lf 927831143905607708))) (node (node (node (lf 2617319431) (lf 1008916278633300040) (lf 2617319431) (lf 2617319431)) (node (lf 133602945179827) (lf 1080983764853276736) (lf 133602945179827) (lf 133602945179827)) (node (lf 1827035) (lf 891794094777597964) (lf 1827035) (lf 1827035)) (lf 2023663)) (node (node (lf 3422724115) (lf 810733698323644444) (lf 3422724115) (lf 3422724115)) (node (lf 138001260044443) (lf 90166329114636) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642313) (lf 747687704002871332) (lf 66528037642313) (lf 66528037642313)) (lf 3162419)) (node (node (lf 85835946946058649289785356) (lf 837768490630152232) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12175328519692063694858) (lf 1044940127917113380) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132507192107241) (lf 1044946171204403274) (lf 132507192107241) (lf 132507192107241)) (lf 3408241)) (node (node (lf 1026919682161262724) (lf 9150593962542034059310) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48934106587159) (lf 1062964968028889170) (lf 48934106587159) (lf 48934106587159)) (lf 8121131113) (lf 13086752808))) (node (node (node (lf 4899086345) (lf 1135024766928781398) (lf 4899086345) (lf 4899086345)) (node (lf 4094074917) (lf 9298140907827865796680) (lf 4094074917) (lf 4094074917)) (node (lf 13060808272824844976162) (lf 1044926379994693644) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 17249050865)) (node (node (lf 1946329107) (lf 810733699129049116) (lf 1946329107) (lf 1946329107)) (node (lf 516155) (lf 115455096930316) (lf 516155) (lf 516155)) (node (lf 1080992019110461640) (lf 8117477209723059650596) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3293509)) (node (node (lf 778267) (lf 1116992771199516712) (lf 778267) (lf 778267)) (node (lf 892941) (lf 1044940128051331110) (lf 892941) (lf 892941)) (lf 16846332147) (lf 3416479)) (node (node (lf 2751782921) (lf 7896107282434980642868) (lf 2751782921) (lf 2751782921)) (node (lf 66526963769417) (lf 1099005865245966440) (lf 66526963769417) (lf 66526963769417)) (lf 8255135803) (lf 927848737299611694)))) (node (node (node (node (lf 1106053) (lf 1135014320695902262) (lf 1106053) (lf 1106053)) (node (lf 8633913991695749628042) (lf 927843783054721082) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810525) (lf 738665111585325064) (lf 1810525) (lf 1810525)) (lf 139105067245805)) (node (node (lf 9887580933094851559428) (lf 981863889644093456) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 100617327796375) (lf 9298240000213807661152) (lf 100617327796375) (lf 100617327796375)) (node (lf 958565) (lf 120952453791756) (lf 958565) (lf 958565)) (lf 3457297)) (node (node (lf 14429642899) (lf 1116978477548437532) (lf 14429642899) (lf 14429642899)) (node (lf 113812943986823) (lf 122605479100436) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104396091627) (lf 1098976173398392882) (lf 139104396091627) (lf 139104396091627)) (lf 3424599)) (node (node (lf 2214830097) (lf 1008919572671741992) (lf 2214830097) (lf 2214830097)) (node (lf 16174882961) (lf 127556167467068) (lf 16174882961) (lf 16174882961)) (lf 16443662517) (lf 981891930814890000))) (node (node (node (lf 2483101701) (lf 119852807749667) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 1135017065582231616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832853149) (lf 8560181037701221892104) (lf 14832853149) (lf 14832853149)) (lf 974959)) (node (node (lf 13892968591) (lf 1080943082922835984) (lf 13892968591) (lf 13892968591)) (node (lf 991285) (lf 945830694914506760) (lf 991285) (lf 991285)) (node (lf 15638257863) (lf 1098959680723976212) (lf 15638257863) (lf 15638257863)) (lf 3195173)) (node (node (lf 10537361547) (lf 9298275991627431346204) (lf 10537361547) (lf 10537361547)) (node (lf 7047159881) (lf 122606552842276) (lf 7047159881) (lf 7047159881)) (node (lf 16040943823) (lf 1062977062656868412) (lf 16040943823) (lf 16040943823)) (lf 3514795)) (node (node (lf 417827) (lf 810743594733699118) (lf 417827) (lf 417827)) (node (lf 14698569875) (lf 111057050468426) (lf 14698569875) (lf 14698569875)) (lf 16712130803) (lf 1008895937198424092))) (node (node (node (lf 10134560903) (lf 1135017070347386952) (lf 10134560903) (lf 10134560903)) (node (lf 6863008549520194945170) (lf 1117015860944044096) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12987084341976450695256) (lf 1098959680723648524) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 1958079)) (node (node (lf 82814444134824463330082835) (lf 900805692213231644) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1126004372998013082) (lf 122606686879756) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 108807751488355205487820872) (lf 9002812838871671652388) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3391803)) (node (node (lf 121506572230805) (lf 981883680853491752) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053962173398212802) (lf 1098968476817285156) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177961) (lf 8707854105766852788298) (lf 16175177961) (lf 16175177961)) (lf 3506545)) (node (node (lf 88859811120682653817520134) (lf 837768491032854580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 135804116066455) (lf 127550328922200) (lf 135804116066455) (lf 135804116066455)) (lf 141303956283625) (lf 117660831105064))) (node (node (node (lf 79174032212100) (lf 1117012567442522202) (lf 79174032212100) (lf 79174032212100)) (node (lf 7852171301) (lf 9298239987019668127816) (lf 7852171301) (lf 7852171301)) (node (lf 1876163) (lf 115454224334860) (lf 1876163) (lf 1876163)) (lf 17248952545)) (node (node (lf 99516339626131) (lf 8264952078723155656732) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564855) (lf 120952655151116) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 1062939679261392932) (lf 7315742795) (lf 7315742795)) (lf 3260743)) (node (node (lf 86441664369572614215221262) (lf 1008908577555300392) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339945998) (lf 1098969576328912934) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16577880243) (lf 3359103)) (node (node (lf 7046766629) (lf 8043744285419708792884) (lf 7046766629) (lf 7046766629)) (node (lf 12691900407449987498056) (lf 738665108095467528) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 16980598971) (lf 1116988376039227438)))) (node (node (node (node (lf 1597573) (lf 963877535123947578) (lf 1597573) (lf 1597573)) (node (lf 1941669) (lf 1116994970222854202) (lf 1941669) (lf 1941669)) (node (lf 8389369947) (lf 747672308961034248) (lf 8389369947) (lf 8389369947)) (lf 139104664527069)) (node (node (lf 3154255887) (lf 1134986279256391696) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974220161174) (lf 1004384089891045384) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16443580645) (lf 1062970465587003404) (lf 16443580645) (lf 16443580645)) (lf 3277077)) (node (node (lf 963870385950048390) (lf 8855337961075482624028) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118211393151111) (lf 81370236518420) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980517101) (lf 1044943972181000252) (lf 16980517101) (lf 16980517101)) (lf 3359067)) (node (node (lf 532513) (lf 1080981565829988392) (lf 532513) (lf 532513)) (node (lf 131955221397648) (lf 1004413780866187334) (lf 131955221397648) (lf 131955221397648)) (lf 16712114405) (lf 1116999919636250640))) (node (node (node (lf 2483200005) (lf 131952334995520) (lf 2483200005) (lf 2483200005)) (node (lf 1974417) (lf 1117005965339246656) (lf 1974417) (lf 1974417)) (node (lf 139103322218653) (lf 990866690986934280) (lf 139103322218653) (lf 139103322218653)) (lf 2105591)) (node (node (lf 1224996691971784716) (lf 8265042144118633463824) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 991273) (lf 1044909887320743944) (lf 991273) (lf 991273)) (node (lf 16577781959) (lf 8707773011286746021908) (lf 16577781959) (lf 16577781959)) (lf 3326245)) (node (node (lf 14698111123) (lf 95661806960680) (lf 14698111123) (lf 14698111123)) (node (lf 12101532535098123534344) (lf 1004413778584485924) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040714415) (lf 990900775847395398) (lf 16040714415) (lf 16040714415)) (lf 3228003)) (node (node (lf 1466531) (lf 900815587818078254) (lf 1466531) (lf 1466531)) (node (lf 14832787605) (lf 1044946171204460618) (lf 14832787605) (lf 14832787605)) (lf 16577880279) (lf 1116982328255512604))) (node (node (node (lf 13355835527) (lf 1080977173353726030) (lf 13355835527) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 1135043453861691456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12987084341976450662432) (lf 909817289648668684) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 8658067553)) (node (node (lf 14161191059) (lf 1008892084880736284) (lf 14161191059) (lf 14161191059)) (node (lf 33539064504349) (lf 122607492284428) (lf 33539064504349) (lf 33539064504349)) (node (lf 132506789404873) (lf 1044925280483246116) (lf 132506789404873) (lf 132506789404873)) (lf 3408193)) (node (node (lf 990879889489084564) (lf 1135006070465789992) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8634058124478159274122) (lf 105014501015590) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974509) (lf 1062970465587003480) (lf 1974509) (lf 1974509)) (lf 3309941)) (node (node (lf 819750800901554310) (lf 900818886352961588) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1108007568553853078) (lf 134155384815704) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 136905708437736) (lf 131952334995496))) (node (node (node (lf 2885787659) (lf 1117015865977405536) (lf 2885787659) (lf 2885787659)) (node (lf 64324987297813) (lf 8265123242996786741326) (lf 64324987297813) (lf 64324987297813)) (node (lf 1892547) (lf 129749620326412) (lf 1892547) (lf 1892547)) (lf 3219847)) (node (node (lf 10537312389) (lf 9297978754052024352796) (lf 10537312389) (lf 10537312389)) (node (lf 1663171) (lf 129749620613132) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 8707908128071660404772) (lf 16846266603) (lf 16846266603)) (lf 3391821)) (node (node (lf 1564833) (lf 109955995140136) (lf 1564833) (lf 1564833)) (node (lf 13893197967) (lf 1062972119015325738) (lf 13893197967) (lf 13893197967)) (lf 9224480056519836713138) (lf 878287698908119056)) (node (node (lf 32438747488267) (lf 9298167918430513791028) (lf 32438747488267) (lf 32438747488267)) (node (lf 104576584825608357357961242) (lf 74772696367112) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846250171) (lf 107214463828020)))) (node (node (node (node (lf 1597575) (lf 1080966176089964602) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852366) (lf 9298239979323086733370) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510321693) (lf 8707628889501600137224) (lf 6510321693) (lf 6510321693)) (lf 1153060609606910172)) (node (node (lf 5301985295) (lf 9297969740255699828752) (lf 5301985295) (lf 5301985295)) (node (lf 450613) (lf 860278797419986952) (lf 450613) (lf 450613)) (node (lf 16443547813) (lf 738671708655091732) (lf 16443547813) (lf 16443547813)) (lf 3440925)) (node (node (lf 729109) (lf 8265069172313467502620) (lf 729109) (lf 729109)) (node (lf 8486466154191170060422) (lf 1062930883168428052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211051) (lf 1062960569982206012) (lf 7584211051) (lf 7584211051)) (lf 3539291)) (node (node (lf 6510092321) (lf 1117012562409111592) (lf 6510092321) (lf 6510092321)) (node (lf 1522279352254513235) (lf 990900776048754758) (lf 1522279352254513235) (lf 1522279352254513235)) (lf 16980549813) (lf 878301993364799516))) (node (node (node (lf 11074084997) (lf 138551552344128) (lf 11074084997) (lf 11074084997)) (node (lf 32439284424723) (lf 1080981565829988416) (lf 32439284424723) (lf 32439284424723)) (node (lf 778331) (lf 8560280116893024223240) (lf 778331) (lf 778331)) (lf 2056439)) (node (node (lf 1187977) (lf 8265105194513416765456) (lf 1187977) (lf 1187977)) (node (lf 94905178124558541550665754) (lf 1098953083654496264) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908841) (lf 8707908119275567382548) (lf 1908841) (lf 1908841)) (lf 3244331)) (node (node (lf 8043618171440365453450) (lf 1080959575597105192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15638012041) (lf 105014367027236) (lf 15638012041) (lf 15638012041)) (node (lf 1657386792662171752) (lf 8707854103567829532742) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3260777)) (node (node (lf 88255274414891845003001860) (lf 9150512897748741242926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14765670548) (lf 1098989367538212938) (lf 14765670548) (lf 14765670548)) (lf 16577650871) (lf 100066497314856))) (node (node (node (lf 7305658333200028598407) (lf 1008923977362178134) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3557187605) (lf 8855401035659521736776) (lf 3557187605) (lf 3557187605)) (node (lf 843877) (lf 1044925280483049484) (lf 843877) (lf 843877)) (lf 8657969249)) (node (node (lf 14161240211) (lf 6641611578635998052380) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311925) (lf 108858027065356) (lf 68723839311925) (lf 68723839311925)) (node (lf 136904835899593) (lf 891802892078989348) (lf 136904835899593) (lf 136904835899593)) (lf 3547567)) (node (node (lf 270351) (lf 927841584031383592) (lf 270351) (lf 270351)) (node (lf 6241738765) (lf 105014501244966) (lf 6241738765) (lf 6241738765)) (node (lf 7852679251) (lf 9003074078436385194076) (lf 7852679251) (lf 7852679251)) (lf 3187075)) (node (node (lf 8486322024707295297670) (lf 1008905279020466228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510288983) (lf 1062972122370768988) (lf 6510288983) (lf 6510288983)) (lf 8389615707) (lf 878301994572759086))) (node (node (node (lf 11476885643) (lf 702640709391581200) (lf 11476885643) (lf 11476885643)) (node (lf 134702322458773) (lf 8855446079352376918102) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925283) (lf 945866977925742604) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 1237015) (lf 9150422815860589019164) (lf 1237015) (lf 1237015)) (node (lf 47834058006599) (lf 860277698713649172) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943787) (lf 1044926379994873894) (lf 16040943787) (lf 16040943787)) (lf 3457359)) (node (node (lf 1564827) (lf 123151745286184) (lf 1564827) (lf 1564827)) (node (lf 15101190345) (lf 1044940128856637490) (lf 15101190345) (lf 15101190345)) (lf 68727329300533) (lf 878301992559493136)) (node (node (lf 12550791339) (lf 981884780365217846) (lf 12550791339) (lf 12550791339)) (node (lf 121510733439131) (lf 6051198663690790535176) (lf 121510733439131) (lf 121510733439131)) (lf 68727329366077) (lf 100066497396790))))) (node (node (node (node (node (lf 155655) (lf 1080963977066709046) (lf 155655) (lf 155655)) (node (lf 15771984011) (lf 8265105215404137693238) (lf 15771984011) (lf 15771984011)) (node (lf 9224371956933029675162) (lf 738665109706276872) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658288700)) (node (node (lf 1140957195) (lf 810727101253877776) (lf 1140957195) (lf 1140957195)) (node (lf 134152566636692) (lf 9150593986731289870426) (lf 134152566636692) (lf 134152566636692)) (node (lf 860261) (lf 1098989367538040844) (lf 860261) (lf 860261)) (lf 3375377)) (node (node (lf 3691175955) (lf 981870486714056732) (lf 3691175955) (lf 3691175955)) (node (lf 12027736550504854511622) (lf 860285395295158292) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1941613) (lf 801734196187250730) (lf 1941613) (lf 1941613)) (lf 3277139)) (node (node (lf 8191210140627507527822) (lf 1080973869248479272) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16174932113) (lf 111057050353724) (lf 16174932113) (lf 16174932113)) (lf 16712114419) (lf 927831143100301328))) (node (node (node (lf 7158066364012550996100) (lf 113262784528448) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 1008916274136809536) (lf 16040452263) (lf 16040452263)) (node (lf 139103322218715) (lf 1044909887320457224) (lf 139103322218715) (lf 139103322218715)) (lf 1056863)) (node (node (lf 13892706443) (lf 963849490866372624) (lf 13892706443) (lf 13892706443)) (node (lf 532533) (lf 891787499385962504) (lf 532533) (lf 532533)) (node (lf 6912794663) (lf 81369766526996) (lf 6912794663) (lf 6912794663)) (lf 3473695)) (node (node (lf 6107144219) (lf 9298167905236374257692) (lf 6107144219) (lf 6107144219)) (node (lf 4899528713) (lf 860285396368900132) (lf 4899528713) (lf 4899528713)) (node (lf 16175194347) (lf 1044956066809086012) (lf 16175194347) (lf 16175194347)) (lf 3440993)) (node (node (lf 303139) (lf 1117024657037197352) (lf 303139) (lf 303139)) (node (lf 16309215443) (lf 1098987173548294214) (lf 16309215443) (lf 16309215443)) (lf 8121147447) (lf 927848736091652124))) (node (node (node (lf 4764803079) (lf 1008916280780783688) (lf 4764803079) (lf 4764803079)) (node (lf 102816485367955) (lf 1117012562409111616) (lf 102816485367955) (lf 102816485367955)) (node (lf 1827031) (lf 909808493555515404) (lf 1827031) (lf 1827031)) (lf 2023647)) (node (node (lf 5570207763) (lf 819740897712603164) (lf 5570207763) (lf 5570207763)) (node (lf 855786745484361882) (lf 122606552645644) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66528037642281) (lf 8560036937906308562980) (lf 66528037642281) (lf 66528037642281)) (lf 3277107)) (node (node (lf 85837127537679366701088780) (lf 98960341893160) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129207314800843) (lf 1044925280483532836) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194349) (lf 1062960569982320714) (lf 16175194349) (lf 16175194349)) (lf 3441009)) (node (node (lf 1368103) (lf 6863008549512073887796) (lf 1368103) (lf 1368103)) (node (lf 103367511432038939215151126) (lf 1062972121699680338) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121131097) (lf 109964249595944))) (node (node (node (lf 40134926016521) (lf 1008926174237950042) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094074901) (lf 8855446071655795523656) (lf 4094074901) (lf 4094074901)) (node (lf 1892581) (lf 1062940778772611084) (lf 1892581) (lf 1892581)) (lf 17249050849)) (node (node (lf 1946329093) (lf 7379508363183486566428) (lf 1946329093) (lf 1946329093)) (node (lf 516151) (lf 122609640030220) (lf 516151) (lf 516151)) (node (lf 1117024664621465800) (lf 8707773020082839044132) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3342661)) (node (node (lf 188431) (lf 1135007169977434152) (lf 188431) (lf 188431)) (node (lf 1495254456089526284) (lf 1062954526560845862) (lf 1495254456089526284) (lf 1495254456089526284)) (lf 16443662547) (lf 3473789)) (node (node (lf 7046766631) (lf 8855337974269622157364) (lf 7046766631) (lf 7046766631)) (node (lf 6510288969) (lf 1099005860212703327) (lf 6510288969) (lf 6510288969)) (lf 16980599027) (lf 963877534318641198)))) (node (node (node (node (lf 1138821) (lf 102265520652346) (lf 1138821) (lf 1138821)) (node (lf 1400997) (lf 981886979388473402) (lf 1400997) (lf 1400997)) (node (lf 6510321755) (lf 8117306057544056471560) (lf 6510321755) (lf 6510321755)) (lf 139105067180253)) (node (node (lf 1171471) (lf 1008885487810969616) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 105012487356424) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564517) (lf 129749620555788) (lf 7852564517) (lf 7852564517)) (lf 3490065)) (node (node (lf 12282159239) (lf 1134992876326354972) (lf 12282159239) (lf 12282159239)) (node (lf 127008023060679) (lf 891794096455729172) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177963) (lf 8707908135768241799218) (lf 16175177963) (lf 16175177963)) (lf 3473751)) (node (node (lf 4362346525) (lf 1080977167783411752) (lf 4362346525) (lf 4362346525)) (node (lf 16175079569) (lf 127550328922172) (lf 16175079569) (lf 16175079569)) (lf 139104933028069) (lf 1008913528579162128))) (node (node (node (lf 73733) (lf 119859854393408) (lf 73733) (lf 73733)) (node (lf 1433745) (lf 981897974504865856) (lf 1433745) (lf 1433745)) (node (lf 139103053766813) (lf 8707754990291166740488) (lf 139103053766813) (lf 139103053766813)) (lf 909407)) (node (node (lf 7600842263877932630150) (lf 1116971880478670864) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 532521) (lf 74773166751752) (lf 532521) (lf 532521)) (node (lf 15638257831) (lf 7453376399873705295892) (lf 15638257831) (lf 15638257831)) (lf 3227941)) (node (node (lf 12550643867) (lf 810743593928343592) (lf 12550643867) (lf 12550643867)) (node (lf 5973286921) (lf 891817740586237988) (lf 5973286921) (lf 5973286921)) (node (lf 16040943791) (lf 1099005860212703292) (lf 16040943791) (lf 16040943791)) (lf 3539297)) (node (node (lf 1351843) (lf 9297969756748374245422) (lf 1351843) (lf 1351843)) (node (lf 133605092909203) (lf 990902975072010314) (lf 133605092909203) (lf 133605092909203)) (lf 16712130791) (lf 1008913529384468508))) (node (node (node (lf 11208302727) (lf 963883583041880142) (lf 11208302727) (lf 11208302727)) (node (lf 8929061901273753084066) (lf 1135030259721961536) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12986944728738600517664) (lf 747687700647411724) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 9445859000902036996286)) (node (node (lf 10134659219) (lf 927827290380107804) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026805) (lf 93464864047116) (lf 35738222026805) (lf 35738222026805)) (node (lf 108807456308923179341512744) (lf 909817289648865316) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506491)) (node (node (lf 121506840682645) (lf 1008905279020367912) (lf 121506840682645) (lf 121506840682645)) (node (lf 981897982089117834) (lf 1099000915631702052) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177961) (lf 8707908148962381332554) (lf 16175177961) (lf 16175177961)) (lf 3539313)) (node (node (lf 100617059360903) (lf 7379535397975390371892) (lf 100617059360903) (lf 100617059360903)) (node (lf 1108007568553951430) (lf 129749620613208) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153058410315284712) (lf 119857706909736))) (node (node (node (lf 109960827576454) (lf 1135026965952036954) (lf 109960827576454) (lf 109960827576454)) (node (lf 7852171285) (lf 8043744299713359953998) (lf 7852171285) (lf 7852171285)) (node (lf 1876131) (lf 5906071564) (lf 1876131) (lf 1876131)) (lf 1157563659344281824)) (node (node (lf 10537312403) (lf 9297969746852769595420) (lf 10537312403) (lf 10537312403)) (node (lf 1564847) (lf 122610311200780) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 8560280132286187012132) (lf 7315742763) (lf 7315742763)) (lf 3342663)) (node (node (lf 1319067) (lf 1080966172666970152) (lf 1319067) (lf 1319067)) (node (lf 12322920488879339913230) (lf 891817740988891178) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16846315731) (lf 3383707)) (node (node (lf 57727112224777) (lf 8265105214304626065460) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794139) (lf 747672307484426248) (lf 1794139) (lf 1794139)) (lf 16846315739) (lf 1116999921649516590)))) (node (node (node (node (lf 1138823) (lf 981886984287633466) (lf 1138823) (lf 1138823)) (node (lf 15839084708) (lf 1135009369000771642) (lf 15839084708) (lf 15839084708)) (node (lf 6241869853) (lf 747672310840082440) (lf 6241869853) (lf 6241869853)) (lf 9445872513900345131228)) (node (node (lf 5301739535) (lf 810727102059282448) (lf 5301739535) (lf 5301739535)) (node (lf 1107989974220062870) (lf 860277697908342792) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15638241445) (lf 1062977062656868364) (lf 15638241445) (lf 15638241445)) (lf 3424537)) (node (node (lf 188437) (lf 9150485866255372320796) (lf 188437) (lf 188437)) (node (lf 8486466157489772093634) (lf 122605479329812) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484325) (lf 945866977925742652) (lf 16980484325) (lf 16980484325)) (lf 3391835)) (node (node (lf 794657) (lf 1117010363385823272) (lf 794657) (lf 794657)) (node (lf 131956429406352) (lf 1004418178912763974) (lf 131956429406352) (lf 131956429406352)) (lf 16712114357) (lf 1135014318145765392))) (node (node (node (lf 172037) (lf 131954482479168) (lf 172037) (lf 172037)) (node (lf 16107552912) (lf 1135020364117164096) (lf 16107552912) (lf 16107552912)) (node (lf 16980353181) (lf 1044909887320686600) (lf 16980353181) (lf 16980353181)) (lf 2105583)) (node (node (lf 1224996691971784712) (lf 8855337954478412857360) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11511308769138041061416) (lf 1062954524547579912) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 16577781927) (lf 9002920916466635718676) (lf 16577781927) (lf 16577781927)) (lf 3162407)) (node (node (lf 12550627467) (lf 927837185984806952) (lf 12550627467) (lf 12550627467)) (node (lf 15638012103) (lf 945860936114782244) (lf 15638012103) (lf 15638012103)) (node (lf 8855513644349823500462) (lf 1044943972181147718) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309923)) (node (node (lf 1351717) (lf 1008901980485582894) (lf 1351717) (lf 1351717)) (node (lf 16443400341) (lf 1044957722653294666) (lf 16443400341) (lf 16443400341)) (lf 16577880247) (lf 1116999920441557020))) (node (node (node (lf 11208417415) (lf 1117005970372755534) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 8043708267617806041160) (lf 1482805) (lf 1482805)) (node (lf 17248821469) (lf 945846087204503564) (lf 17248821469) (lf 17248821469)) (lf 8658067521)) (node (node (lf 12013723795) (lf 1080949679992406044) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860085) (lf 6375833612) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904835915977) (lf 1062939679261163556) (lf 136904835915977) (lf 136904835915977)) (lf 3473729)) (node (node (lf 120957017759898) (lf 837769590141796392) (lf 120957017759898) (lf 120957017759898)) (node (lf 761931) (lf 891817740720455718) (lf 761931) (lf 761931)) (node (lf 1974505) (lf 1098999263142838360) (lf 1974505) (lf 1974505)) (lf 3342709)) (node (node (lf 1035927981531652258) (lf 927840484519837748) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9076798001593970114710) (lf 1044956072647655516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140754200477928) (lf 131954482479144))) (node (node (node (lf 5033517067) (lf 1135030264486920288) (lf 5033517067) (lf 5033517067)) (node (lf 99517816152213) (lf 8265123247394833252438) (lf 99517816152213) (lf 99517816152213)) (node (lf 1892515) (lf 909835981346619404) (lf 1892515) (lf 1892515)) (lf 3260675)) (node (node (lf 12147990677) (lf 837755296893321244) (lf 12147990677) (lf 12147990677)) (node (lf 1728707) (lf 129757338238988) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 9003056033251550101540) (lf 15906726091) (lf 15906726091)) (lf 3457357)) (node (node (lf 1826977) (lf 113254932676648) (lf 1826977) (lf 1826977)) (node (lf 16040714439) (lf 1098971775352168490) (lf 16040714439) (lf 16040714439)) (lf 2007157) (lf 89619861667856)) (node (node (lf 10994736874783047434250) (lf 837769590544482358) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 104576584825608357357895706) (lf 990866690986311688) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16846119099) (lf 963877534721294388)))) (node (node (node (node (lf 1204363) (lf 1116994973108994106) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594819598) (lf 9298276008120105762874) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725987057693) (lf 8707664918298619166728) (lf 68725987057693) (lf 68725987057693)) (lf 1139548161054703836)) (node (node (lf 9731956875) (lf 837748699823554576) (lf 9731956875) (lf 9731956875)) (node (lf 4362526761) (lf 1004393985495842824) (lf 4362526761) (lf 4362526761)) (node (lf 1099008067021611172) (lf 9002749779680795328532) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3473693)) (node (node (lf 729097) (lf 8265105201110486532124) (lf 729097) (lf 729097)) (node (lf 8486466157489704943750) (lf 1062972117538930708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211047) (lf 120952453791804) (lf 7584211047) (lf 7584211047)) (lf 3342685)) (node (node (lf 10805813393) (lf 1135026961187029032) (lf 10805813393) (lf 10805813393)) (node (lf 1522266157846519826) (lf 1044943978019749958) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 16443547829) (lf 89620667170844))) (node (node (node (lf 11074183301) (lf 927851487487967304) (lf 11074183301) (lf 11074183301)) (node (lf 92487031301390908245950482) (lf 1117010363385823296) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778327) (lf 8707854069482969071624) (lf 778327) (lf 778327)) (lf 2056431)) (node (node (lf 1319057) (lf 9150548910053085855760) (lf 1319057) (lf 1319057)) (node (lf 94905178124558541550600218) (lf 1099000913752653832) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66528037642343) (lf 9003056024455457079316) (lf 66528037642343) (lf 66528037642343)) (lf 3309867)) (node (node (lf 1286173) (lf 1116988373152940072) (lf 1286173) (lf 1286173)) (node (lf 127556839325832) (lf 90166329540644) (lf 127556839325832) (lf 127556839325832)) (node (lf 1657395039200723052) (lf 8707809069770579001418) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3342697)) (node (node (lf 10773348927598900822020) (lf 9298086850338686091310) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16376283284) (lf 115455096979538) (lf 16376283284) (lf 16376283284)) (lf 9150697582724241866934) (lf 102265520603176))) (node (node (node (lf 1122313) (lf 1080981571400237142) (lf 1122313) (lf 1122313)) (node (lf 7852171315) (lf 9150548940839411433544) (lf 7852171315) (lf 7852171315)) (node (lf 942181) (lf 1062939679260966924) (lf 942181) (lf 942181)) (lf 8657969217)) (node (node (lf 14161436819) (lf 783712101364776988) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311901) (lf 122608834625548) (lf 68723839311901) (lf 68723839311901)) (node (lf 136905372803273) (lf 8560181053094384680996) (lf 136905372803273) (lf 136905372803273)) (lf 3178821)) (node (node (lf 778273) (lf 981884780365135912) (lf 778273) (lf 778273)) (node (lf 7315480589) (lf 91265841168422) (lf 7315480589) (lf 7315480589)) (lf 7852679219) (lf 3219847)) (node (node (lf 2751782949) (lf 1080962874132135988) (lf 2751782949) (lf 2751782949)) (node (lf 66526426882121) (lf 1062977068226936936) (lf 66526426882121) (lf 66526426882121)) (lf 8389615675) (lf 95668450885678))) (node (node (node (lf 13624369291) (lf 6641530507245635469328) (lf 13624369291) (lf 13624369291)) (node (lf 99517749035156) (lf 9150593984532266614870) (lf 99517749035156) (lf 99517749035156)) (node (lf 1990851) (lf 111056580591628) (lf 1990851) (lf 1990851)) (lf 3326211)) (node (node (lf 188435) (lf 9297996768450533867548) (lf 188435) (lf 188435)) (node (lf 12027736550504854519879) (lf 738671709124853780) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16846250187) (lf 1062940778772791334) (lf 16846250187) (lf 16846250187)) (lf 3490127)) (node (node (lf 1826971) (lf 131948912050216) (lf 1826971) (lf 1826971)) (node (lf 16174932169) (lf 1062972119552196658) (lf 16174932169) (lf 16174932169)) (lf 13724936103172250681396) (lf 837759150552727568)) (node (node (lf 11745452171) (lf 1008906378532094006) (lf 11745452171) (lf 11745452171)) (node (lf 138003542139083) (lf 666607515668217864) (lf 138003542139083) (lf 138003542139083)) (lf 68727329235005) (lf 107214598045750))))) (node (node (node (node (node (lf 155659) (lf 1080971125167358006) (lf 155659) (lf 155659)) (node (lf 102816082649227) (lf 8265123229802647207990) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956933029609626) (lf 7305649318299359805448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 114852675792889672121417788)) (node (node (lf 1140957189) (lf 79169132494864) (lf 1140957189) (lf 1140957189)) (node (lf 1499191) (lf 9298167939321234718810) (lf 1499191) (lf 1499191)) (node (lf 7047258149) (lf 1062964968028782604) (lf 7047258149) (lf 7047258149)) (lf 3408145)) (node (node (lf 5838921751) (lf 1008892084880932892) (lf 5838921751) (lf 5838921751)) (node (lf 118211393167559) (lf 1004400583371014164) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930661) (lf 1062942977796276266) (lf 68727060930661) (lf 68727060930661)) (lf 3342675)) (node (node (lf 1318945) (lf 1117002666804314152) (lf 1318945) (lf 1318945)) (node (lf 16175079625) (lf 6376063036) (lf 16175079625) (lf 16175079625)) (lf 16980549875) (lf 927848735286345744))) (node (node (node (lf 872488965) (lf 117653516058659) (lf 872488965) (lf 872488965)) (node (lf 16040452239) (lf 1080973869248479296) (lf 16040452239) (lf 16040452239)) (node (lf 123709890977949) (lf 1062924286098374664) (lf 123709890977949) (lf 123709890977949)) (lf 1007727)) (node (node (lf 11745222791) (lf 981863889644290064) (lf 11745222791) (lf 11745222791)) (node (lf 8120705077) (lf 1004411577682149384) (lf 8120705077) (lf 8120705077)) (node (lf 16040927463) (lf 1044916484390223892) (lf 16040927463) (lf 16040927463)) (lf 3522847)) (node (node (lf 6107389979) (lf 9150666010240467468316) (lf 6107389979) (lf 6107389979)) (node (lf 57730333745223) (lf 1004400584444756004) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194343) (lf 1062970465587003452) (lf 16175194343) (lf 16175194343)) (lf 3473761)) (node (node (lf 319523) (lf 1135039055815114792) (lf 319523) (lf 319523)) (node (lf 14430134419) (lf 1098987168514957382) (lf 14430134419) (lf 14430134419)) (lf 7986896951) (lf 963877533110681628))) (node (node (node (lf 4765048839) (lf 1080973874818842696) (lf 4765048839) (lf 4765048839)) (node (lf 133603213615283) (lf 1135026961187029056) (lf 133603213615283) (lf 133603213615283)) (node (lf 1827023) (lf 945837291111350284) (lf 1827023) (lf 1827023)) (lf 2023615)) (node (node (lf 5570256915) (lf 837755296490520604) (lf 5570256915) (lf 5570256915)) (node (lf 1126004372998078634) (lf 105014500835340) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 62129453998121) (lf 8707610890496253411364) (lf 62129453998121) (lf 62129453998121)) (lf 3277113)) (node (node (lf 85837127663781805736280084) (lf 900818886352863272) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 120410416439435) (lf 1062972118612672548) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194349) (lf 1098989367538155594) (lf 16175194349) (lf 16175194349)) (lf 3457393)) (node (node (lf 30239724216359) (lf 819754092523339828) (lf 30239724216359) (lf 30239724216359)) (node (lf 103367511432038939215052822) (lf 120952655151192) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8121032793) (lf 113262784528424))) (node (node (node (lf 4899282953) (lf 1008926176385433690) (lf 4899282953) (lf 4899282953)) (node (lf 7852236853) (lf 9150593976835685220424) (lf 7852236853) (lf 7852236853)) (node (lf 1925349) (lf 108856349261836) (lf 1925349) (lf 1925349)) (lf 17249018097)) (node (node (lf 3557007381) (lf 7896017197248293535772) (lf 3557007381) (lf 3557007381)) (node (lf 516143) (lf 6376062988) (lf 516143) (lf 516143)) (node (lf 1117024664621449416) (lf 990882084149723172) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3162439)) (node (node (lf 778263) (lf 102258876825640) (lf 778263) (lf 778263)) (node (lf 1695823) (lf 1062972118746890278) (lf 1695823) (lf 1695823)) (lf 16443662515) (lf 3506557)) (node (node (lf 57727112241161) (lf 9298059832039456702516) (lf 57727112241161) (lf 57727112241161)) (node (lf 8120967257) (lf 1099008059235991647) (lf 8120967257) (lf 8120967257)) (lf 16980599019) (lf 981891932828155950)))) (node (node (node (node (lf 1204357) (lf 107214866481210) (lf 1204357) (lf 1204357)) (node (lf 1941675) (lf 1008908577555349562) (lf 1941675) (lf 1941675)) (node (lf 68725987057755) (lf 8560027915313891016712) (lf 68725987057755) (lf 68725987057755)) (lf 141304224719085)) (node (node (lf 1140973579) (lf 1080943082922639376) (lf 1140973579) (lf 1140973579)) (node (lf 855784546461073558) (lf 74773166129160) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 827429) (lf 134148203937804) (lf 827429) (lf 827429)) (lf 3522833)) (node (node (lf 14429642887) (lf 8043681221830785957916) (lf 14429642887) (lf 14429642887)) (node (lf 118210990497927) (lf 909808494965243924) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484331) (lf 909835981346619452) (lf 16980484331) (lf 16980484331)) (lf 3178841)) (node (node (lf 6509830173) (lf 1117005965339246632) (lf 6509830173) (lf 6509830173)) (node (lf 131956429406408) (lf 134155384815676) (lf 131956429406408) (lf 131956429406408)) (lf 16980582645) (lf 1080953530431176720))) (node (node (node (lf 2483134469) (lf 123156241842240) (lf 2483134469) (lf 2483134469)) (node (lf 1974447) (lf 1008919572671742016) (lf 1974447) (lf 1974447)) (node (lf 16980386013) (lf 909801897425715208) (lf 16980386013) (lf 16980386013)) (lf 115457138689183988937637950)) (node (node (lf 1187857) (lf 1134986279256588304) (lf 1187857) (lf 1187857)) (node (lf 8120705065) (lf 122604674023432) (lf 8120705065) (lf 8120705065)) (node (lf 16040911047) (lf 9002902902068126203924) (lf 16040911047) (lf 16040911047)) (lf 3260709)) (node (node (lf 14698127515) (lf 819750793317302312) (lf 14698127515) (lf 14698127515)) (node (lf 7047028745) (lf 891802892548751396) (lf 7047028745) (lf 7047028745)) (node (lf 16040911055) (lf 8707773038774536716358) (lf 16040911055) (lf 16040911055)) (lf 3162467)) (node (node (lf 1368227) (lf 819750793988456494) (lf 1368227) (lf 1368227)) (node (lf 8929206034056095482002) (lf 1004423676739420234) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712130775) (lf 1080953531236483100))) (node (node (node (lf 13355786375) (lf 1008919579315667022) (lf 13355786375) (lf 13355786375)) (node (lf 8929043885775664726162) (lf 1117024657037197376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 106390194929471084095537184) (lf 90163980304396) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 2105473)) (node (node (lf 10403094675) (lf 963856087935942684) (lf 10403094675) (lf 10403094675)) (node (lf 35738222026781) (lf 122606955347980) (lf 35738222026781) (lf 35738222026781)) (node (lf 108807751456828358694338600) (lf 90165859549220) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522875)) (node (node (lf 87971467575444) (lf 1080962874132037672) (lf 87971467575444) (lf 87971467575444)) (node (lf 1053955576127045770) (lf 860280998456541222) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952557) (lf 9003074068540780544074) (lf 17248952557) (lf 17248952557)) (lf 3178869)) (node (node (lf 127005875364007) (lf 8264979113515059462196) (lf 127005875364007) (lf 127005875364007)) (node (lf 999917328870719638) (lf 129757338239064) (lf 999917328870719638) (lf 999917328870719638)) (lf 1153058410315284712) (lf 123151745089571))) (node (node (node (lf 109960827576452) (lf 1080987066810892384) (lf 109960827576452) (lf 109960827576452)) (node (lf 33538661720085) (lf 8265105228598277226574) (lf 33538661720085) (lf 33538661720085)) (node (lf 1925351) (lf 120952453562380) (lf 1925351) (lf 1925351)) (lf 3162371)) (node (node (lf 12147925139) (lf 6863008536317934354460) (lf 12147925139) (lf 12147925139)) (node (lf 11806492703664705601568) (lf 127550328922124) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 8707854084876131860516) (lf 7181262891) (lf 7181262891)) (lf 3424585)) (node (node (lf 1319063) (lf 1116994970222805032) (lf 1319063) (lf 1319063)) (node (lf 13893198023) (lf 1044940128319766570) (lf 13893198023) (lf 13893198023)) (lf 16846315699) (lf 3408255)) (node (node (lf 7046766601) (lf 8855401024664405458996) (lf 7046766601) (lf 7046766601)) (node (lf 104576584825608357357961290) (lf 74770817318920) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 16846315707) (lf 819754099167117364)))) (node (node (node (node (lf 1204359) (lf 1008908582051905594) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 9298140900131284402234) (lf 1433647) (lf 1433647)) (node (lf 68725718605853) (lf 8560036922513145774088) (lf 68725718605853) (lf 68725718605853)) (lf 1153060609606975724)) (node (node (lf 5301723147) (lf 8264952072126085890064) (lf 5301723147) (lf 5301723147)) (node (lf 9076653868811560468630) (lf 738665112055087112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443613413) (lf 1099008059235991564) (lf 16443613413) (lf 16443613413)) (lf 3375389)) (node (node (lf 172041) (lf 9298059818845317169180) (lf 172041) (lf 172041)) (node (lf 7896134315035445444742) (lf 990873288258060308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135039063399416036) (lf 111056580591676) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473755)) (node (node (lf 4362346513) (lf 1008926169741606952) (lf 4362346513) (lf 4362346513)) (node (lf 131956429357200) (lf 108858027212870) (lf 131956429357200) (lf 131956429357200)) (lf 16980549861) (lf 89620666974236))) (node (node (node (lf 303109) (lf 136350381572160) (lf 303109) (lf 303109)) (node (lf 1466419) (lf 981902372551442496) (lf 1466419) (lf 1466419)) (node (lf 1135030266232520860) (lf 1062924286098604040) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2105567)) (node (node (lf 1224996691971768328) (lf 7896134284241535614992) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1531963) (lf 1062924286098661384) (lf 1531963) (lf 1531963)) (node (lf 15503777959) (lf 1062930883168370708) (lf 15503777959) (lf 15503777959)) (lf 3227943)) (node (node (lf 14698111115) (lf 963865983540641832) (lf 14698111115) (lf 14698111115)) (node (lf 13490512009) (lf 945846088077295652) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 1062958370959065158) (lf 1974385) (lf 1974385)) (lf 3178857)) (node (node (lf 10773348927599102173218) (lf 1116988373153087534) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 16443482261) (lf 1062960569982378058) (lf 16443482261) (lf 16443482261)) (lf 16577781975) (lf 1135014318951071772))) (node (node (node (lf 13355901063) (lf 1135020368882270286) (lf 13355901063) (lf 13355901063)) (node (lf 4094074931) (lf 8043744296414825070664) (lf 4094074931) (lf 4094074931)) (node (lf 15101304993) (lf 90165859352588) (lf 15101304993) (lf 15101304993)) (lf 8658034801)) (node (node (lf 14161207443) (lf 1116978477548240924) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860061) (lf 14965768204) (lf 68723570860061) (lf 68723570860061)) (node (lf 136905372803301) (lf 1098968476816998436) (lf 136905372803301) (lf 136905372803301)) (lf 3506497)) (node (node (lf 120956816408724) (lf 100059853537320) (lf 120956816408724) (lf 120956816408724)) (node (lf 893003) (lf 1004411579695415334) (lf 893003) (lf 893003)) (node (lf 2105585) (lf 1062977062656868440) (lf 2105585) (lf 2105585)) (lf 3252619)) (node (node (lf 1035923583015338118) (lf 963869282075672628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53332287348809) (lf 1044956066809110620) (lf 53332287348809) (lf 53332287348809)) (lf 140754200461544) (lf 136350381572136))) (node (node (node (lf 11476787339) (lf 1117024662070427760) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 8855419057754612645974) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990891) (lf 1062958370958917644) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 12147925125) (lf 8264979100320919928860) (lf 12147925125) (lf 12147925125)) (node (lf 178127595175940) (lf 134148203995148) (lf 178127595175940) (lf 178127595175940)) (node (lf 15906726059) (lf 765703200144965670) (lf 15906726059) (lf 15906726059)) (lf 3359055)) (node (node (lf 1269911) (lf 117653516058664) (lf 1269911) (lf 1269911)) (node (lf 13893165199) (lf 122607492366386) (lf 13893165199) (lf 13893165199)) (lf 68727329415221) (lf 107212047712272)) (node (node (lf 10994736881380117200906) (lf 9297996782744185028662) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510733439179) (lf 1044909887320064008) (lf 121510733439179) (lf 121510733439179)) (lf 9298289549712696230074) (lf 1008913530995081268)))) (node (node (node (node (lf 1335435) (lf 1116999922454822970) (lf 1335435) (lf 1335435)) (node (lf 11745452199) (lf 927851479636181056) (lf 11745452199) (lf 11745452199)) (node (lf 8389369885) (lf 891787497708158984) (lf 8389369885) (lf 8389369885)) (lf 1153060609204256988)) (node (node (lf 9731956871) (lf 9297996761853464100880) (lf 9731956871) (lf 9731956871)) (node (lf 532535) (lf 860285394489851912) (lf 532535) (lf 532535)) (node (lf 1892455) (lf 9002758786880050085908) (lf 1892455) (lf 1892455)) (lf 3490077)) (node (node (lf 10330573015638220111880) (lf 8265123215508996046876) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 1646665) (lf 1099000914557960212) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 127550328864828) (lf 7584211023) (lf 7584211023)) (lf 3318163)) (node (node (lf 15100813469) (lf 1080987063388209192) (lf 15100813469) (lf 15100813469)) (node (lf 1522279351986053138) (lf 1044943972181205062) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 9298276040563618513076) (lf 107212853215260))) (node (node (node (lf 90169886703749) (lf 963880284506996808) (lf 90169886703749) (lf 90169886703749)) (node (lf 102816619602099) (lf 1135024762163740736) (lf 102816619602099) (lf 102816619602099)) (node (lf 778319) (lf 8707908112678497615880) (lf 778319) (lf 778319)) (lf 2056415)) (node (node (lf 1204243) (lf 8265123208911926280208) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 81370235961356) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642341) (lf 9003074038853966594068) (lf 66528037642341) (lf 66528037642341)) (lf 3359023)) (node (node (lf 33537050976269) (lf 1135002771930857512) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663051) (lf 122606553071652) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723048) (lf 9002956974950468698186) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3285391)) (node (node (lf 12148056197) (lf 8265105211006091182126) (lf 12148056197) (lf 12148056197)) (node (lf 16376365204) (lf 1044950575089516626) (lf 16376365204) (lf 16376365204)) (lf 2039929) (lf 4295295011))) (node (node (node (lf 22541129293831) (lf 1117010363385823267) (lf 22541129293831) (lf 22541129293831)) (node (lf 64324987412517) (lf 8265123239698251857992) (lf 64324987412517) (lf 64324987412517)) (node (lf 876647) (lf 91263491948556) (lf 876647) (lf 876647)) (lf 8657838145)) (node (node (lf 7748434236364146507923) (lf 7600842270470639566876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570810909) (lf 111057050353676) (lf 68723570810909) (lf 68723570810909)) (node (lf 9150666052579048063176) (lf 7748542328248197529636) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195205)) (node (node (lf 221207) (lf 1008906378532012072) (lf 221207) (lf 221207)) (node (lf 893021) (lf 122606687289382) (lf 893021) (lf 893021)) (lf 7718199347) (lf 3375485)) (node (node (lf 22542605918217) (lf 1116991671687970868) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973401673) (lf 1062977062656868447) (lf 5973401673) (lf 5973401673)) (lf 8255332443) (lf 107214061174830))) (node (node (node (lf 13624500363) (lf 6862891436130552741904) (lf 13624500363) (lf 13624500363)) (node (lf 134152566751396) (lf 9150666042126304673878) (lf 134152566751396) (lf 134152566751396)) (node (lf 1990819) (lf 990902974870536204) (lf 1990819) (lf 1990819)) (lf 3211529)) (node (node (lf 188423) (lf 900805692213428252) (lf 188423) (lf 188423)) (node (lf 12027664488512367419398) (lf 1004392886789505044) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16846250155) (lf 1098969576328626214) (lf 16846250155) (lf 16846250155)) (lf 3539279)) (node (node (lf 1237135) (lf 136347495432232) (lf 1237135) (lf 1237135)) (node (lf 13893181585) (lf 108864469516348) (lf 13893181585) (lf 13893181585)) (lf 13724918087124272316468) (lf 89619861864464)) (node (node (lf 15772016811) (lf 1080963973643763766) (lf 15772016811) (lf 15772016811)) (node (lf 121510733373595) (lf 8707529810309797806088) (lf 121510733373595) (lf 121510733373595)) (lf 68726792364093) (lf 900827140072210486))))))
set_option maxRecDepth 524288 in
private def p22664 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bba39ac7630ec11c563b187148de71d8c37946cb8ec61b2a353c76d0d4d19f63b6867c8e271db438947098eda1c2237bc76d0ded1b263b686c88e631cfc3a847118e7e1c42363c73f0d8d1a0e3ab86828d4b1d6c352466f8eb619ba380c75b0e0118be3b7862e8e5f1dc431746a78ed618ba231c73108c51a9639784628d471cd4231416b8d4a05aa348c6a702d519f6351816a81971a4406540098cfa002233cc679001119d633a80088cdf19bc00442bb85c60aea15ec2e305790fce21d83f2878b10f41e243c7887a0f1a1b4c43f06d10db621f836c889f10e4227444b8872112a226c439089938062218e008a4f0ba4293406f888601ba6efc1b11bbd37461748dd09c2306646e146bb89de1aea6dac2f31b6936e62b88db89b33067c6cc4d8b8366362a1d4c4430751033e17480ce9aeb10b46ba422b85da08aa0e1c1ad03850de622383788803110c200435385e60d4a1a6c2f306990d2e179834a85230bac148429585d60a5214bc2eb052d0b1e17482c6858b0ba416241d9835e07620eac1af03a9076e0d781da849706cc125424f8366093a1d7c2f5075d074e0d781d286370bc418d43d5888a0f521e9c44507a50f4622283d0851f0bac147429385d60a4a129c1b304a509360d9824c84a306cc128420b8362082a18ec2f106390c661788318862b0bc418a431785e20c5a1a7c2f3069d0d461798350879b11141e643cf888a0f3a22cc44108b110262218408880b110c20244038886100a203c443080d359e1798d669bfb0bc46fe4dbd893636f2349c4450d2505660d981589b1f0bac6c74e0f8072376407c4e0d8e4a1a563ac86949c1700d417b4e0983f60b12703c12d029d38160e981d5001611940e147538afe0bdc35b87529c0712d425685ce9c0304dc0374dff809a016419e4dfd80b212dc18e4dfb836617ac2f28252814f029c0518024803711cc00d81d69abf10bc22c49f9826a357a4acc9f9055a0a7c4ac4df98bd210b430c49f993f20a844b94df78246051a6fac18f0e5a051c350c6db0d4137860cd8de08a4f17ac16344538872114a292c5270a4a12026f9c2b3056237c615189569bdf12b42704ded809a00e40354c8586ae0d8c6424deb8c6618ec30a4de985ea0ef26f3c12b029d379633185130c2d378e22285b7061a0f4a6f0c4390cbe113c6cd82ee9bbf0bcc280848085930ba41644ddd807601340354a0194020ab414f8962940325fc1508a009bb7004c00d806a9bb3005c035420784a600941038dd7826a0b2a6eac4b5096219326e9c1fb058d08f60d5823c9ba317ac16447c78f8e0ab441246f1835e12b40ea46bf8de21afa6e7c09304390b2e17482ca9b9b0ba42f582ca9b9704b40aa4dc9890a133a298c5310a5a12020fbc1a900e607da69ac32f064a34d2649c3e914b1299e1f083db07be299a63fcc7f1b920d5c6494dc986aa31fa641c32f090a0bda63fcc8306be31fa4e4cd6d1b92271c15889c89b930a7c15189de9b8f00f407c4d718c7618c42ea47338ca21812371c2e90ac6159c16346bb835201d40fb46b78e3e1b8a345c49b0b3d17de159857e8b4f11bc23885f6820b12dc6b840278332196c21c852105ce024c15b87210e4e1db43a486a30d7e1dac34587471b8a087405980b50a7a14fc0f884a3008601cc01384ed090607dc35e86bb0e3e1d5c33c87330d6e002423181cb020a169c0b5862f024217641654dc58a420b9c049821a9b8710e432d84509b7b06b413d8dbc9b8336a4330864c9b7f0bc4223844506391b0e3ad86c29b7b00f40e14dbb8902160c28b4db981ba0eba6dbc2f100a602ac18e4db5825e04ac1a64db38eda1afa6d8c43908a205146d7c7230d331d8c34c4dad8a7e36ae37886f69b53179c2f2848083af06bc0eb4d71835e35c26d3c4fd069e0d2c00f85ed09013696249858f09c1368e0b080b29b4304941fa4d9f8a4214fa6cec521038e08721d4c5ed075210126cdc6d70e531cac3944d99888210c422c4d9789aa17323aec58f0c3105662b880dd049d055e0ab816d02b119fe665806980d21aac3ae867e8cf71ac433d86e305ed175e36e82f68ba7175c31985d29b2b07b46654d938ce21b720dbc1a5036d36460d2802f037936360d2827103791ae66c686b89b1f16ec08882929b1b1d6c36e41b9806206a424781b89b1715bc2fa82508d2716ec08883d081d303a4357873f0d2536262e485cb0c9901be2f4840480db01bc005806c9b0f0bcc280807f069d033e2f982c6819b033c06681848c3f111c29983788c3b1874318861e9ad706cc13c8d6a8de31db43a046e78eb61bc2338c6710dcd3616373875b0e6d1bd63a486f48e0b1d6c35c46778cee1c1239cc4a1060119ce33987388d8b19dc36246e98ce61ba26c1c55509c51ad63ad86b49b03065421c806108a235fe05b8d7d8e4e35ee3a4868a9af3042c08780249aef043408480249aeb17a409784049ae7024c05a4d7180b20762177c2e105dd35be1ae853c9adb0aac152829b140135ae0688567049d35a60b7817702a9359e095812f06a1359631b863505e20bcc1bc4d6385e60d641b18d1a9ac305c40bc81549a4f358463983611a4d35861b1835f18dd30a6191832f065630a2665c1a5037133266658cc919ae09646854d5f8c7218c410082ca9997099c12b82631995332612e826b1991357602880550309) (ReplayFast.packedGroup 6 0xab44a0426184c22c8412c8f1716a60bac17489c505722d3c1078b6506c62b1a130cf1705d20bac7928b5104c23c544e2820d16a60ae45a742619e4a2d447918f1705d62da47668b011e4209844e3855d047a1b0c3a782b10afd3c9617482eb049a092c2348f1b801e070a130c27304c22d42766cb6905d20bac7668f1b04ba2d42791cf230912084c5b24f23891e2c82790c2e905d602fc061824b16a13c7e246855d0eab15fc3aa86b303793c5e78b8f1d85420a7c4a24f1b96d200f40e1849516c63c642e189509e3318e432385cc9e2f09cc5a88f1716423c5412e8b689e2f09cc12c8b509e2b09cc5a88dbd04b62c02789c03b1e23126c0e1427385d20bac126824b1d9a11a42b3800f1602070c5b4827316413c3e17582ed1e1b01340e94f0b8a4214f21e2c3e1078938e632e81971c7139ae7358cca9e130eb41ea456b8ade15aa783c5dd0c0d3c16044818b02913c0e2c385970a6113de27b85169d17026c7454ed38332025476984529e030cac6e44eff827217d42024efd8cc2163c2e84e098ca6382277dc6690ba1027604e809f00493be62188ef78cd2389215dc1230bba0aea77ac653081e1142779c65f1de3066422943c58206168c1e24e57883e395a777c48f05ed395e16b8e56848335dc01282410525324e28f853c94cf299c6498a7c9dd30f947744e23898a388a776c11107a93bae2ed8e509dd30f6c1f38a5c9a9704a40a740db98fe0d641b18d4a81af036c06b81849dcf35141ac8c8c9243106420d840d12413b961d183cc9dc703d40a74e9786761392740c12d059539f612a8ecd19911b2e36586d29c6f066c71b4e558bc639523b8c41f0a1219440c78e7d0ee239426d1c18b0ca2022474044e78d4e3a5a272c4e508ca139a34fc18b0d1a1a7c6d14ee19afa02ca76fc12d01fd3b760fd82ca8deb1bd438b4e9f9d3e02ca76dc3a307a13b6624b859e8087010c0e54ed7831e39f276ac5db0c0d3b0676081469da70dac768c6fb0e4d3b3e1ed8a3c9d9b03441254ecb82220f4a704c44f1c121812728c6531ca13b2617a82f308053b1e00b80f89d8b1a4437f4e1d9c3a02d2761c6a102913b0634f86cc9caf048c2ee8e5702911dc639386270ee13afe33984629d7b0e8c34946bd8cf21af275dc6730dbd3ae62f9820305953a261748e889d6f01240354eb59c12113a759c39907793ac66138cfd03be3352757c12f084e0552714c6651c5119d610086749d5b1c543914eab83223aa603080b49d4f0bbc0a4869f0dad3a9604a80b29d03142474046c5807a070a33ac249004903fe0fd8dcc81fb03fc07e823d0d8a19d215ec12305793a8e094812b00490af616b82bc9d43155c6cc4e9f9af605aa74ec1c505293a6e38a86f89d331bdc74bc7410a793a560968dcc9d2718cc31d861a9d2319942f5861a9d1f16cc3264e8d86823a2e291836a9d1317bc164856b8ad61932743c52304353a162f982ca93bf17a4212861a92a3277c15689509d0710bc30d475d8cca1d72740c0930a423682726c2dd1c9939fe04980b29cfb107432984509cf71c9c39f8d7b0e4236cc04985211b3e1d640f380b4857b177415e4e798caa39de17786070e6a1b4a73ac063016939ce0cd8dce9ce3389c29e4e598cba3962737c6950d1139b60b08e389cd71acc3724e6980c60f9405b8e679afa114a732cdb30d09398e2f18e6186820fd272fc1ff0a0539766bb82949cb7026c1b645a98bea1022288c5110901041e2d48107078d38c628f8e309c730bbc71c80b29cb338fc716853c8c471424328841f024a176c1a086070c460fd272bc6070d431a843b44e55824e0fd2729c04d03ad394670984509b47368c0a44e4f895a075a726c65505dd392e09784069c93147c1b54e47896e0c6a722c125082e390e2ed83f48c471b443b34541827217d4203453b8a82188c29d4e41831e114271fc18d1c7b19741774e3b8c0e189c29e4e398d1a1b5a6bac445074635d271bc65f05dd38d601d81c29c671ca43604dcf8cbe373a718c09506d538be39f853e9b5f05246d784509c5b1b643a64e2b83421162714c1a10eb9389e70f84529c4b067c22c433385f60cca711c51f0a7d38862288e1f8e521d2a70ec6f70d09386e05d806c9c3302d46cb853e8d3b052405b8d7b0d39385e33b86e09c2b176c1f94e138c0e382639a87229be738446e9cd7d0169373e17786d70e5211426ddc03d1b6312540e140498092012c0c24da7892213826bfcd7f1c213686059853d1b2f1a3c3a64d8d802a01aa6b9c48b0ea5357e18383d29907176c3a44a01812a02d23b8c73f0a791b3e367872c8edf03742b88250804f0ba401342078366081a3b6c48b0bad1dae24b8dba8ec7063c6d8476185d238223aec4411abd1d6e0168c828eb30b9c6e7475785da374a3a8cdf314011d2621d8da08e8f12346c6472b85e6369a38fc5ad1b2d1c66330875c84370b9c10d41f9835207e20fac1a903e91b6e0cb8d7288a310e422841cb834e072a10ec2e7043908661738218837706940dd41bd834a06f21f8c43b07e10fd621d83f486d710fc1b543ef88760fba348c6db0d211b6636d86d88d9f1b6c367468f8db61a3a34fc72b0d3d1bf639586fc8da31cac38c468d8e561a32004c6d100111ace36886b28cf31c7c33c473f8e921d1a37dc7490df5032e3ac80ca8e171d6438546ef8eb2)) (q (ReplayFast.packedGroup 6 0x9425dac35917712db670b83a095e32bc41ac8af1176a2d3c5b64bc98c2610da180c047094a0c02538c3e714e12efe0278dbe976311142218447069a0d2c00e8ba588ee0eba280c443088e01fc2808352973b159c1284b91888a110c5ad4b8b888a110c2238315062e11bc00a835296ff166c30c4b7b81363a1a5bcc18f16df2cec2284b6d86c62f8259dce1f0a7d1ce671786d489331ce424c8b4f16760edc5764b69809a00e42bfc0bb00d5126639c8ae915e22a4424286370c8a2be42e685c1093209545aa8753006e15fc5624b55888a110c2ac855b15ca1cee06983ae8aff0954242827515a62d542ae84cf0afe1cc439d449992a22b5c1388ac509321b1239ccac115e200d4548848505ee1b943598ad704262b14137873896c70f844f64b6185261d425adc2f51b712d560f5821315892d4656e8dfd15952d3e2218447169313d41a54a91888a111c18f832f06462a4456e8b43809e0c5a267c485088a111c7778add1bfa2b2c25184cf063e0cbc18b804f15212cee1aa8b3586c22b82304c6530c112cb633284331c492c9620f80890316194416e8e6d1d4d2c862fa81390595116e22d82f6963319542ed8e76961301647234b058cce1752581c32b090a171c0f284ce873f12ac18c4303873e00141814afb8bd2100256cc47103b103a6137813f01d206f255ac4f5069d031e280835080e3031c038866e8087128c0214ab189420ca42674aa387060c6254fc63b0c66166430b4a8d8b763bb250bc015069d2736100813505891d3e2478739806e06f235dc18d1d4d0e86064855f0741127e50b8a19082223f2231c33509bd060611984e282e714246d0404182e619040b98041030108ee39c82118ce2175a020c2111e1e23bc0d7863905d6191c17681d303aa38145b18041002a11bc24f823b153e045c3a886bb160908ee17482ed0416118c3a781ef139a07bc01681ab05d218e4175864705da045c151829f0ea2372449989670b9e1cdc11d827b0cde07cc58149cd85d218e4175864712aa255c3a885cf0b22045c13d896505a22c223a7ca8d04260d8c55a46bb9b7a173a231c323065e2a8a12cc5c31ddd0846108821317b90846108820d16de06a44778b9d1e1e2ac4192804505d60bb427681d303aa2d8c00a846f093e2dec1ab8bb1069e0d441b383010dd2118c2af835f177e0fdc5ea4211890a12245ee825904222dba12cc48509162f8c4778b9d1e1e2ac419286bb16c22dec12c8b8a8d772ac413d81171631096612b89cc83030604242848f168506060b9825903021d3c78788ef173a2ac41928045006e0bac17681d303aa2d8c00a846f093e2dec17482ed04162dbc0de8b8b0d520ae438286710d760c045d88367069d2a5623785168e1b1bec386474f82e62d6c0b9818104b200dc3a7427381a2094a0c0c18104b209cc4e8c2eb0ea109ce4778b2d16860c8c2df8f0f152a2d8c0168b250b2a0bdc5a486e10aba09ca0c0c18104b227447878b35152a2bec08c8b3a92833c744a049d196862d2478c89510b822cea0c0c1811e320bac4e441bb806e2de40dd4181830200cc12c88ef13a22e7456c81ed03761ac435b875a95b323bc5aa49d193a22d445b449d1969e04645e4418184b223bc5d2805d13a20c945a78b190302191c1e9833d1792278c1e083b5177d274602e857513a209644778b9d065e2b645b688ef16fe273617482b9067a273256ccb2115b20d645c84ba591de2da45a88b5496d33c3c5584b5183d62da2594c4770b3d096612a8b6104b22ca45924b35967623bc5968f0f152a01140168b43064612845a886dd076a19c459a83c106052ca612b8b2884b30954135825913a12d4647782f7065a34d24e8cb6111de27445bd8b5103da3c3c54f4b51806e2d425bcc6ab0ce63bba5a7c037064607b45a782f696cb00dc5b24b6385d20bac1768b6303a52da601b832316cb19ec0dd4b63802e094c23881d496c30ba417582ed049a092c238801703b5274617482eb16f227445d24b5b91de0c8c1978b5496a30c8c5a84b559e1e2a8a5a9c03716a319ec6654b4f805639aa590c2e905da2c06280807f04152b1e75f84ce93ef13b435248ef85d60bb425b805903b5190617582ed0de1098626e85cc82e705cc5b08361158d05ce0b98b2104c209542478037037a1ac435b864116aa05cc5908037091e2d6c19082f68c8319044778b6309560cd44fb4a9b8aaa0e3a4fbc1731642098412a81810c8e2d6c1e889f70636013c54d49f78056123c196874e91e70dbc6c348ef82e62c84130825516b6121c01b832b0e9f19ec0de46418c820ecc58046c389420bf2320c11b16b517de06e857104a508f627a85168187157406182a1047a1b0c3a785f682e727dc5808ac702e605ec109820d16a6053c5a7813f11de2d4c5b282610c820ba431c88f505722d4413b8b690c2e17ec48648ef96a6098432082e90c7223bc14e88c705720b445a88f2111b123be5a982610c820ba431c82eb11de0ae41688b5111e63c8613b861693ef098432082e90c720bac13d827516d22d445a98213041a2d9430b8b4f0bf60ae44fb8971053a28524e8c56704991ab616789d08d071a0c3564f17865a0bda470c8e311c20b444764f158652128402283029ddf0c8c2508dc89d9b00dc77749c58abe03241cf42738e6215fa130c2eb1e2e09845a88273138e) (q (ReplayFast.packedGroup 6 0x3082792c4fb04153c8e25783149e1f11947874f2194a2242416b8a109dd324342088a4694cf3ba45334e699cee39a278ec2a50562254247ec2cd05b20b6c47e4f178312241a775c5671dd53c3e2338534935b0b6416d892a91b7236c16e89ac9e13159c3454a7f801600340564a5b94b629fc1eb8a6894b70f8c1ec8a5a9e0308fc6e88eef82ee0a4a776c2f507713bae73683bc9aab170c6aa4ed59d4e1fea768c2a30ff93b2e2cd86169d8b0a8c3bd4ec3886a1c62760c47108ee14d2317c43f024e178c3174ebf85260a4408681d69d770e941e84eb5860e0f32757c23f05913a9e0d781b3052118be38a862e9d1b129c2704e8785760b5c0918ec08a5714bc2954e7f8aea0ef2706c2470591346e706811e96cf2d9c68d4e7785ea0bc41e64e6d83660bd42b884809cd7090c1494cdd864a3372734cd7907a5399e1d286929cc7194c20c844a9cc33b445a84e4d824e1a8674d8b50828f1a840a34609883206543044e47885a392a717c23f1b1d382e08882969c0b039c16f8ed7083a1c9439186950d32047c0af85008c133ad43044df59bea11426eec6591349373e1ed89949b7f05b42024da1824a39826cec42f077d36562d183c69b23196c2294d7f8cb6112a194c4c3065134d6212840697ab34d45ea432987c60ca26a7c3e507ce28a2194c65b1726114a182c0d903090c0e252830480d300ac1818329008a01a268cc1110529325664a832318ed34361f28ef099df35341ac8c948da71c543694ce5824a3b0c76a4c2d99ca30dc1908c2c99cb0c941968d3699b72a241ed8a7e992f01540ec4c7392fa0a7c4b04c5d98ba0d646724c29934a0f844c94bb1976233941aa8cee97d301640eb4bd5985230d25e7c659032a0f9c2294bc5978a0cb41908c06978b302c1928cda977f0bec1e34bb581a2093a5d8c35706be338a5d1c339009e0e7a5cac33b00d92e4e393873f0a712e2e1ac8d4c97070ae46864b7d86ae31a25b9c36306ae314a5b3c35918e52d8e6a78359192d2d7e0ce814e96b3013c18c40c384da030a5abc1911cd12b4e2d98ad296ab103c77541bb890a06ea53ec4a714f9217e0cc885e89d712142754b0389462c0a5a8c09b1d19049e0938e62968f065c73f4b318332373a591c2e71b39010e0f38042963b16cc78442bb85ae0aea57cc18d1c992ba60cf8eae89db01cc27681f495c3122c78b4ad787ee0d42569c47f08fa35e4012830f07a52b3e2dd8eca9597129c254864c957310ac55c4ac183f62c8255cc3a3155304bc2024a9d88e611ac26f4a9180ae0c5a1a9c4f906a529f6278849109012976029818486d302541b449f78ad6094245ec35f06ae3462295c52b0901217e0498ee11c211d4e04a851f06d91cee03e83ff06a11b9633085cc8d4b1034708455f8b2a174a280c18f028d13ae1918e0a890712ec2418033064605d415b8ae9090a1284562803703d6171c5da8f00899715941d7448380660c8c242803505ee1b7c33984830942132c15984cc890714dc2758441088e120a275c11b022e2aba267c5670b3d120e05d8394806700cc24184bb099e13ac0ba811916bd13ae22284471645133e019848301d300ac3ad80e90dc90c0e0158d9481d31acc6ca403383522e0c0d480e9166200cc18140e983522d5c05fc0bb1bb900ce27584710976121c2af80bf006603a205fc445088602fc06283af099d06a619b81a889d72efc181835906c62e4c5a78ba2894312ec25184a109d61402340cdfd0679140615b830289d7128c250811b16bd133e222844716b237f45ca4499893609dc71a4483888a111c5538dfd15390c0e222844716a106a622284471685069e1f38b6282eb05d415b8ac115e2126457a848306062b2c0d384a303ca0edc57c85c316aa133c39b86a5035213ac567850115c10c0e1d98ae508162bc431b8441088a19142238dfd15ba36f42e78af90b860c0c5748a910782297453e8995067a07bc05d88bd093f06646bf43039b7a2be45aa8af10b86111c2228dfd15ba126457a848309420ecc572844515d22a441e084cb10be1cdc338870106061a920d4c1a9090627da0bac63f0c6e084c30d8213056e05d45768af50bfe2b5a0bac327056e00f431f844102ea05f4221820d15da0b2c567815515ae127c15c8ad309d3034413a825108d2070a193cac1056f2aa45a7836315e212145788aa9163a157c5a3873b178a14045b983270d02110c223834b09d200c42eb81a9056d1cee01e83270e760ed45e7855908d212140188be90b821d4c12a81c28abf2aa45788da11b7e0d8c58e86810abe2ec45e24681888a111c25184a11b21157e2af8487034a110c22382b709d20d2a2afc073005e121c22184470d021aa46658bd51b2a078412a8ab916ce00e46f680af011604f41a6801d01f10ade38286a503ee157c2ad82b716fa2ee45f44327863e2e2c5d18327179d36fe5548da10a020d8c5b94da1969e2aa25dacebb05ed2aa65548363176936562438d949b232e8c6fe8b6695532bc41098d91090e00bc6d086b10d6e2bc4220844706b20bdc554831f1b7302ec1c84da1805e121c0f58cca9b230d645994b23964637f45984aa98eb62aa222fcec506d50c0e230845f06052f8e04a81991cce02d25afc445088e2d7c6fe8b988e771114221873a97c303441284bdd9c3e14f25eac4871b212ee62b380d104f2) (ReplayFast.packedGroup 6 0x5527f2c4ab06291da6212806e826704dc09946038ed2180a7f1c2b1054627ea7f0c3e909862f2a7efc4970a2d3f762f68481068a101a7ebc1390bea0b223b4c7690db20bba6afc5af1abd3eee17984971fad04ce09980248be33eec24045a9827216a22f6c5ed0be2120270bc48b1c2d3f6e1168be89fb313cc27a84009faf13d4240474784262b0a277c02f0e8d01d621f843b00ea13bc1a14fd5887e10ec21e843914ea0c1c5394fd38cd23f127e8c3b315c53f3e1d98bbc9c2f0bdc70b8fcd8ab610ec21e839a8d8710fc21e86c29f97084c5f340c5887610f4062839c9abb095433d4cdd8b0616342954c0f85d616c432645118a1a1442063c07f018d135e02c8c0e89a3135c268848083b735740ed4c07980e0cbc66e4c0f896e0c62603cc0f0646301a3aac5b707a515b624687548ad315b42b4864c8ac3158c2b0864c9f93124426f4fc78b5a16ac2404f458a1e3d127e2c5af0b99389e26e8b049b2b040c1f08d949b3f389c6cf4fbf89aa3efa7e1c65b1de13f061a383789f7f136c6d44fbd8cc218527ddc01f06a13ee62d783d29f6f0c547918fb58966193235fc09b0d7d3ece56584de9a7334e461c4fb18cd211627d7c4c3129d3eb60d7822a9f57065c70044cb877e132c1dd405380a60c5a7d4c19705dd1afe290853d0d7e08727d3c51f1c013e960b8817916be3ce4078809c9f4713f41a54fa18c6218ec2e84f9f8b1e136621a861c89a7134c26c8da89677195c59d4f9d8b3618727cdc4d709a236a2360cb7b1d161bf43604f8d89062bc219cc4ab0672138a5bcc65b16f13e2e1a0851f0ca2142420985db0a721d2c36886fd07ea0dae0b0836a9f0f0b444634f839202282c16b8a349e5f23244c082d712cd24a6168892891ef23dc7974f818cb6194c5284dd7898e14ea100c2011bad122624784889e9b06447a64ebb8b663aea784c2771e1134d62f48d349cd716d47354e5b8a46396a570c02d15c1391e2f48e469a3316ec68c4be9896e2fa258ec10b1639117e21f845e81fb040407e4ecb8a863e1a68dc1951a3535fe27c834a932301ec15f80d9027514d64d083e11321129e2538534999b0c1c567401b8176006a60bc17708092f766668c4e89633e047c1401b84663d3c00d43758cb62f746bf401b8c7a18d47658c1706ea3e1c1c785330962006c7c644b18a2a3e342998643035e3e2c258852b00aa39aa7ccc1951c413e5e1098284982f305c31e86351d952c8e04d8b22896312c40ea4f9587b628ea7c9c2a113f93df615089fe9eeb3dd45254e218cb6388429e4f6992663a2c4ba43758c7a18d41ba8eca9e4f25cc158898686eb305c7c38f690a0a14641ba8f271f022f526e7c3e71b9d305e2788f7d0a2a3a341168c169f2308fc2934b938cb62e4c2284d73806235ca7c7c4a717ef12542714bed97ee07945f64c199f1e30fc0f28c189f1f07bc0f18d0298233e447c78c109f233e3c0ee8c189f1f07a40f18cc686eb0dd41c74f8d8426300a7aac4af06ea14d2793c983130a3e0c7384e2d9e563c9a700ce3d1c5a3dca666c359199933d67008ab48cf71d3c24780370cf533162458cf4982f0cf41bf8f549807331460b8c0f03ca300a60bc1eb03ba305a662c1ef03c607a46624489891212146794f8b8962075a0ddc5c303753e267c48c25180a07846094f899f12334c0f38cc09f13077c0f68cfa9f0f129c7c2c49109c53cde1678f3696df196c5b74f83930e0f9c4c14f8187ca0fa44d04f7f8b221b927bec6350c863d9a7bdc11719353de601a8d729eef166424e4f1783263c5a39cc65d0e7238fa79bc1230d7539c632d81951ce13c5e0ca8f16967736442618b3a9da33b4479b462f9006213c3d6881910ce169420a862e9eeb0f8451c4ed185623b427b9c65d0a793dc66bf8e1f9c3e14ea7b7c193023d3db607a82849ed7196c7384e3787ce0fa45124d9b8336197c2298d9b1c6d3da631a86430b22173a7b3c5910ba13d967168e3c91ef3d9416882dd11ed3d9650c82cf12493d8e06e83bc943b07ec74041478bba048c0a346cf8bb6049420b83f2828f051c30342bd9dae1b3c15e492b859a28721d5c133075523ee49582d105ba23ea495c92b059e28727b0c497099d3d7e20c84509b5f21fc457464b89f20dc41a546498c96192427d820b1e4a01dc0c24d4788521852647c1991b5d31fe647835d1a8d036e63f836101b536be044841b1b5d3d761f48bd4839722bc16f8894808f011c0e54f5b81ea055a43fc87f11020b5c44e4f598a123c1a7abc42f0c313d5625785349ea70b4c16a890c9c97109c7254f5185b60b54509487f85a20b7443f4f4f8c7a18d42178b7e9e9b064c0c488809e9713c428b4f49881e24127a3c19b08a53d1628a84809e871cd43004f419e820a9415588ac9e83254415888949ddf08fc77782c88607011c1814f3f9e7e0b6c16e887c9e7f220c16c889a86270c4c02d4d39864a34e24e0c3db138126fe1f383e1137d3cf606983b89e771dbc5dc83ba9e7303ac0a74f3790720a7c4044f3586aa0d846404f3385a6284a4e6c23f13993cc63b783bc9e4b01ec79243298a120ca2797c907141e0b5c5264d1798da0d6468b4cdb99b60f9c1f08a7a96ab14245aa43ab87561022796c5091ca119fe2b3824e813f027c02d402b808a00ac33f4f2b86560cb46124f2985be294a793cd1f065e)))) (q (q (ReplayFast.packedGroup 6 0x1b023f9c7490c42407a3c0c6a10c0e38a441d46a1880208d4303883b08021f7c3c080930d42102c3f98831033231b4412837d10420f9422687271af610d43cf8c7f811202ca636c7810fe620c40cc86a10816181c41d866308021f7c2898c6d105a2d4472686f7101e1c842f584510c2e19642c7883898db181c82747f38d42181c217883a8d43154c82f46078d421e7c3f9842b0c0e31b46b18825070a31fa6b1c60718fe20b42008e610fbd31b64168e7f20a220c432984010fbe1e040cc84510e421bdc6368b51104931b6636860718ff142441a4c6d8c0e39fc63f85fb0a0a4144418837d10420f946b18c6c9cff414441886a10f3e102c207904c98ff181c350879f08021f7c3f9842b105a142441a8c7f0f020e144128e619cc23e6263fc6070d421e7c3f98509106a10ac41690511062194c20087df05e6066422887210dee2d44412904302f205c41be882107ca053c1db8c7e8fe7181c282905e8c0f414441884191d9220d432986a10f3e41247cc87231cfe1cd407a86070c02099c3f94f99a0a220c420c86531cc611441f2819910420e2c3c04e7fa0a220c420c865320920bd439187351cfe1802770c1991dc21142764d05110623b2420584010fbe14847cc4ec9a0a220c40ca905110621a843cf8ec9105a103c20087df20c3148471050518d421e7c21886a10f3e17e4414c82908f2417a824c2f305ea177482446a18bf21a8469dc55308f11a86350905120c234ec1c28834a0c320c40c78653083e10043ef82f305ea209422887210e461bdc34c873516a23a2c41685a9101e05241ae8eeca0a31a84418818f0ca6107c09e85f905e60bd43c080db08a210dc39185a90d321ff44074d3b8d4220c40c78653083e04f42fc84010fbe0bc417982f50a42368c2848dc30f022e4c391837f0e6a2084776880f0b5210dc1918d3a8d4310043ef82f305ea414416b880f0b521a844128381106a368c1c187808d4320b420f84010fbe0d043508c82a0a3418441a8381104a0bcc1c687810112036c8288341084620b2830c4010fbe368c3c0906107062092830c4010fbe368c3c085090a42194420f82f305ea188c41685a9101e3d643b387650dfa1cfc72d853907120c8c4104401845a100282fc2f301b5386632b8e18a0bb35ec39384509c33025428f84c51c31416e0cc8e20a0b34164439865b10ed416632b865910e1167e23e846b05ea0eec2cf83b8a0af008c00982f507760ee42ca80f8a0ab0bcc17a8afaa0a7147c7b54e9b9c923a6c3a4505185e20bcc63a838710420c8463e48298cd638923fec0890291169617882f50b4a168c3fe8a8d1051413e214883a880308bc200504d9d9220b259dc23f04fd167e07a859e8f8702541ac83631c9236ac64943e390720f8c59d440188021f0a822c5af1ced100682388250f02376c2009045106a20ec32882f308f214246188c9306b21d2c34680b09ddb0b5c7834401a08e0bcc17a8eed105a17a4200842507293bb63c09045106a411c412851f012a3bb441886650682392437f868f016a062c6cc879e9ddb066432d80b51af61a34393874b1c2214fc20584c51072163c776504b8112127a823c533208d412640785db0b5220b2823c2f105e602ac1bc50458f0201843e1504385e20bcc29483789d9304bc764461f8156187a820c23f1fd9380e2d882911c063afa81fc5091c4131765b98c5c91fb0b7447046ad91c223f4356503d8c221834326503b86de2ad281cc41d031e394281bc0370062314a81ac9331cb625d214dc2a50536255a278c4f109e61932819c2ab12892d4e2478b529e4325fc4b782d11351286e2d88efc925319842ea48f99e4224a447c82dd143524a616789289653119c5944f959f2a292203cc07700f2140a818c6430c6a17522c6c5830b1a12026e7c2df142914d66e78534a05f042c1e8502d886e0fdc1de43ab875610da815c2f1061a399c2405029807601aa1d6c2f1061a042c1e883ad0901409e088831c96cb123c5b250258c2608f2811c6131fbd40862d783d091eb049447a501f831e1044228501d883638826cfc4c70cb60f946cf4e0b8b76382a80dc2771b1d3fc67f88dfca03308341154391872208cc1c7501786de135a80ac07906e60d32809c3fd1f4540462aa84e49d5b0b3c71f414982460b5c0a44ce5882e339247ac18f0822370c75683f280d307b403448e191c223f47a988f4a01f12442a585169d1f1114747500d8ad6094a805c65102e52b5e234851682b70efc56b83bc816f0f2c18e40b18162056c05b410185ca040434845798af2141c300500982ee0b2235dc655024a105c35d5007812a38e270ec40d06820fd23a9c0951c3a1d4a1fac4511d5a0fd2706c5ef1c193d663288f589c3f387c70850059b562d42801c5910ba540062d885d49fff0f942294ffd88de11dc1288ebe9e1f3c3c7a543d58c760f52662c1b1035a0852341c4851989022e01781bd0d06022a7fdc4911fee145a7fcc2ad149d3fde237846709c13fd623a846d09c13fce23d846d0a2d11e623c846b0a2d3eb60d88fac9fe31a4c0824fef959e2fa468c430585d604241828fed8b620a4a5edcea3029d2e8e1b78ba2975f3d1430b4aed9fda2ebc5ed8aec9fdb0d645764bdb969e0d8c5ed4e09883a063c7044153825e067c21381529fd716bc1e64fe98b2616142404fe7833a) (q (ReplayFast.packedGroup 6 0x25e37c82f105ea0f3c04b8387071a09bc3e3877b05ca03ec8228a8d08160624064809904630bc417a83cf02ee0bcc73b863b0812411443583e9108102661798341206e0262064c2f11cee190c17982f5079e05fc1bc9045107a0fa442a4099824a10ec004871b0d2202547628792812f09bc37c87c705e239dc32182f305ea0f3c0bf837902ee18ec204877b05ca03ec822840b0312025c439886b10aa0d0481b80090e2e1c4c37d87211d1611443f6865f0801025e07d82f307ce219c4278341206e049421d818905ca002438b871b0df61a4474580950fd208c43c64009824a06ac3a483f10c4e03244e2845f0e0e025c04c80088f8f1f6c093c2f105ea0f3c0bb8e770c761dec11b812707ce1eb43e387f704720b2440c47c782de05dc771412785e239dc32182f305ea0f3c0bf837902ee18ec2049045081621cc3da886b10aa1f1c3908713024e0b2440f47dba08a0e1c3c483e90f4310c43da478988621e8237cc6f90f12218a37cc80b08021f943ed886110061e9c1f483e7107e216c1c383890df1202e3ed8807856221823c4c7db10c210bc3c447db84de0e1411b87db054a1fd23edc59504fd09be3ea826f0fb61e9c401c43110b6200c1f38860900720243ffc7f5054a0e123edc26f0ffe1f6c401880707c20f6c439887510121fdc16d8384901303d42ca8de8900f09bc3ff843510070f6c3d643c385e20bcc17a83c28fff0bc417982f5086210bc21187a90f6e0f7c3d0838706f61ec423c87a50a120d041e1cd3d078234ba137c26f07c209bc3ea83c30f130f9c42d43c3878610bc43143c38b7e0bc417985f907861e241c6885d08f214241c4883f153a130c5c58c9487870f0c42e8da3164a10043f243c387ae02241788c67070e0c8441f426f8faa0bcc13783c3085e108c431885907ae1f7c42683410c4631a442e8089071a1e223efd04707060e043f286f98f12368c42e43d785ba0e121e1c7db04de10bc1c282dd05b20f7c4258803071202243ca426f8faa102c17982f5078609bc42d8859031e16a4214881310c6177415d865305ae3a1c36480e10ebe37a42ba860484df0f0c17882f50ffe0f5c37c87df1006201c1e08c5104e209bc63c83b71885201e62a827104de32241db8c4690070bd440183c10cf63152401c2f10cf6314237cc3d70df204fc1ac88030cf60bc417982f519b20f0466f480385e60bd440183c119be32c413883b71a7d200e17882f319b232b413883b71a611be61ac86f88fff0bcc17a88670b5210a440c887505ae1f6e37c83590fbd0f0e3ea843b024a0f0c3ed885b109e1fce82387e905ce040c1ef8189108a0dfc3c680930cfa1a1463f47db87861f54205818f0fb60f6c430884d208e1f9473982dd059e218c409858f0cc217ac6f2861710ba141483047df85e20bd463383c118d51f6e20583db08021f9442683e5107e0dfc3c4837d10ba1d8e044885e878704941f6813d0faa102c21b876310e6216c2c7871508021fa40c483c28e2b0d0437c812505c2063416788190bd6379408188710a3e0f0c22f87e9012a08b43c646f985e20bcc17a8d0f078234521e1c34105ce2d44291809b0df2117c38a83c307e11d8e17a83db10c2163c1de80e1070a0d040c781250cbe11443b1872101121bdc3c48e8b045a1f923eac2f105ea1f4654690451da11f1e0ca84351dea21e23cdc34119051dee17882f51cee18cc8228a8d10120fa41f387ff10060e1c1c48d99085e201c3bd879b10162c946d184010fb51f162d88efa8f8707a45b246cb8d960aea3cfc3210cf51e060be864c8ef316c41484777825a0b12356c5530a2d129647e86ac88d711ac7734473876e3f9a235c35708d5113623980bb089911ce6ed844c88d70d8c63e444d889a11ac23982f1094a360c5ea46c1847e0a44147863b20111a9e0f18d00894b129422686a70f8a11ac23981e903de360c67446a78f8a084c35382f303de350c1ab8d568d4f11ac239818100c21e0a350c023002603e22d2c6611ecd11361c282f1067a169432e844d07120dec25d87c70a3e14fc3a5868d055a1ddc0cb80950f8602ca303cce106b2315a2d2c44d07120bc419e85550f22129403087d4894b0bcc617835917e511361c282f1067a155422682ad0fa911362268385055a1f42226c65b089a3d1c1c2444d8cb60bc419e84bb0aaa1c9c6bd873f0a7e14ec28c85210a3e11341bf822d0fc5113617882f3072a411c1bc8779011a06641b180b2808f129402343e38c76185a1c2c781106216943cf818f0d820f9420087df0836113439086f70d4e20b45a888250c0e0bc435080a105e60de428c8385106a1e0441885a50f3e063c1f186c08c0f181c41d86a105e21e0441886c107ca16943cf818f0836113439086f708021f7c353882d16a2209405082f306f20e1441a863d0a3235942c786170a0a0dd2353c6070fe620ea2d2c4010fbe0b9c17886a118da20941c288350a421e04418865b05e6181c41d8e47105a103436083e508961c8421c80a106f2208440785e30d4e169441c863d1d8531b6303883b0d4231b44078821886a2082636c4010fbe0bcc303883b1c8e20b43c08831081a3932410c12d1fcd1b06350882106fe181c41d86c1105a1fce21490548d831e0441288310c0e20ec20087df081a0d045a88e4d0df21bdc40787150e421fcc3cf8e9503e2) (ReplayFast.packedGroup 6 0xa1c3e08299011a02ca144c74d036606bc0d88cf7051234121a7c5a309cd007e0d981b10d5a149c00f877d0e9a00440d682150a0a144c40d85211f56203200fc011036606c435685270466206c406874d055e007c23d8775102e10cc1c1834f1022391c45e847910291dd600881b303621ab429382331036203429082af033a1d3423d819b1ce63804205850502aa359c06d474d8eea17c6156874c885b002435682af08fe11b423d84751ace17c42168fe68eeb1ab40d681b1042a06cc29387bd0f820b343dc808d855e1ab40d981ad035e09fc309808d1ad20a3a3a6c1b3035e0a8415987fb0ef220da157c011042e1d343568e29055d1d66008821704691c5633289de855f0abc3ba882e855f0a7c3c181b303621ab429382af0eb21c54289879d101a0b4c3f886ad036606b476a827d04fe0edc7494759855e20ba38ac2af036206b438a42af836606bc3ac87990f2e0abc3bc87b28eb306c435687830366149c16787f90eb21ef23c1c7830f0a1dd63568cc50a0a144c3ba47838f0a06b40d882150d5a141428987090f051e163d586ad002206b40d882150a0a144c43785211cb220ba38ac7150ee91e0e0cd80110f5e1dfe2908e008eeb00443ce8833031e1dd212fc25f1e3d1dd6290901c8eb306cc0d782af0ef220723a6c6a104691ab60d881ad042a11b423d86ac8e2b141410a438d8dfa396a008c715045a004214ec1e3198502ce3dc829d0fdd02360d981ad04fe16443a8401180221c543ac8395045e1c52035c123191d00660cd8e2080231c54117822d0eb206cc236847b035e06c466285050a2e149c5968011003201ac3ce8797055e0a743d987790f3101ae044878f0efe1df428f82cf1cb100663c280890f4500460d981b108da11ec28b85270a0a1d64008878510a21e8c411808d1021004628281b3036211b423d85170a4e1dd4236847b0a2e06cc0d885270a0a0064008806b036606b423681af08ea300c25d84e10ef202cc419829d100902ce29d874b0e9a1a3436c838d0efe1e7404a818b01650e3614e838c8eeb1f4c3ba87c10f2e1ef4046c2cf01191dee0bf822a8a33065c7d3408d832e38e40468e010a323eb23b9c2d11f511d6605585331f591cbe1a08e9a8e37177473c47178bd2186238ac7dd036606bc158829f0fd61de43ec4709883639ca366c1b30362149a1c6c7f91d5a1e621b6c52d045506260c482bb083a1b34743872902360e3217dc2fb0dee1c241b6862b177d10062008ef28e0f10d47ad46fb8012163c31d8fbf0dc915162a2854f0ac11be616b89e08d77063c0c6818b11511a860d681b10c5f154c10a459f8922145a26ec3250646309223ec48b05ed0986333826088f314848028f7288bf1b6c7328758889b18f430c44019afa1b6a1ebc50906e90f0e2d88294871b194c227438b838a1b021c2c63b0c310dae6428b6285eb361455842f385520acc4a842f18332374a172c23f04f9049e37e86d106820dac72140f985ae37da064cf430e45002622682f105ea1f4400480c901f2216c0938b2d1051049e00480c901f20e1482b880681f3002407c905701f2002417a838b024e0ee41dd859b0d41049e1c283e107be212443c87b5070e0e2443b8b250f2503e600480f907162cb42cf40f9870a3be440482a50fed03261ed800905ea0ee41f388610b2a1ffa04cc2dd0d75002600483db0131028616e8e7281331f543e582ad0709008e1c78397002702841bc40098026008c42d800904260322011c013208a1dec151887280270264211842f0862002423e802300260bcc09380f91bd21a2c82287a710c621643fa87df07ae039c42683411945049e04c82e5070a049c82286690ba216c414f880085cb1654093c38501320bc417a8807151a3b42004c38d0012049c172838b87c221ca172c3c3071a0024093840b05ca10d421488670f5a049421e87f3109e1c541c242e585ca002406482f108f2137419e838b1bb50f0e00480c90c2634ec06442e5871a002409382e4871b0f6c00442e587be2112137c2fb1cb508c632e853e8193032417882f507860d6464383c118ed049e04c800881930d8c1ab80c881330f7c04c838708460e341c088410f1220f43c183410112032204cc099085e108c23c83df1082212c42387890a120f0c1a0883d208e0e0c3f08da30f0502661c4837b086210bc211847901321e94429845f10ad026604c878b0f221e541a085090785026604c83410786032404487b10a121eda064c2f105e60bd463a83c118f502663d4886d080221a204bc51f1725002617886f91cee190c17982f5079e05fc1bc81770c7610243bd82e501f64114546826f0816025c04c9059024e0624064887310d6215480f83410e4240dc3898008819304f417982f5081208dc1f3884f10e2147c164862e8133025c37c8099085e39dc31982f105ea0f3c32182f302fe0de40bb863b08121dec17285a1208a1e841f48789071236643d487a50f621edc3b9843b0682194428f85db012a1cbc37e8e48813310bc37c826f012e39dc17882f5079e05dc179863b081203ec3bd90450816032404c886d046221a41c4878b0803368c59284010fcd03261788e770c860bcc17a83cf02fe0de4429885701920e2422fc7871b462c9420087e28133062417282f3068240dc00487170df63a2c15188790fda21dc31182dd0801))) (q (ReplayFast.packedGroup 6 0x1e140ba42bf857e08523f2c331049d18e631c86470ba11f764da8a2f164627f23e0c5ed080d0b0e161820a8f6f15045ad47a1826a04c609880248dbf124411e43398a96124419c464d8c661162322c531014f029c115405580aa01440be46379952045c61345f180f605f22e6c5dd05ae38222b5c5af0ba915a62b4811d02362fea2b4cf7b181500ce01987a08ac300cc75b447b806611ea257c033095d1516019854489e300cc278455b806640f2250c03320190c160198304890b00cc4fb448380663eca223c0330ad111160198560888700cc7db41db8066076a220c033181d0f060198aca866300cc2b540d78066035a193c0331d1101260198048856f00cc6ea41a9806617c20c2c0331b11033601980cc830700cc326417d806606120bac74d0ba1011e01987a1063100ce0198047063e111c222818316862e6419181a8808f00cc0c1817d066e0cec5cc8af1094205d427586dd0dbe1ad43398f8d03ca3724151804682eb05d43ee8b3e84c3038475941a98fa62bc20bece1b030500ce0c187d3006609841e087b715da05f419382b707662b920bec033064209841e0864503522bc40be8331169a17042ad433180660c843ee41a995e21edc57683b11f1a110459c403380662b740d4818280670cc4019444182fa07845b2403395e200cc195848500620bdc36f867316050cc62238183067611046dc42618b9a098422084450c6e0cc457884430a6a191459981e10905191608d81748887111c221834d002a00342bf81828663111422086370662299a31bc321030605f431b84450c8a17442ea833b0b2a278a2e6c17d0c6e1114322844713d21f2c3e042618642111422183570682295c3f28a79088a110c2208a7502fa27ac3db86370c8a06542ca85cd04c212ec04b8a768fcb1114221844107ce29d23e0c441088a111c3e08a6e8fbf11c423484e28f831114223878c86630cec0c1c1830f822aba0c1c3310fbe060c0f4817d16c90cc60c181e902fa0cc45b2418383062a6408e8b3e8ab7156c7bc47db865e1f6a3efcaaf0fbe0cbc57847df863e1f7a3e0c7e506421f023f2c1830fba2a6210fc21f04291f8e23484e08fc30f6c51047df8882111c54d43318882111c18f833115362bc23eec17d0cf51f6e0f68b648f770c7c33d41838c8a18dc3dd85d103061f6c14a87508fb71eec3ed87dd092a191431b85d10aaa37ba3eec11702e91f6e3dd81830c6e19142e88aaf16c205f43dd8abd0b8a254413a811b15251eee3db8aed076e1eec3ed8a928f771edc57683b7023a1eea3edc11b155d1f665ad83bc8f830c7c1958af10f820cb455347d583da2d4a35cc6b905ed18fe78d8b9c84af002c763417d8faa1f6c6de817d04b6095c585417d84aa1f543ec84950386003c3ed863f02fa08341658b9d1b7a2ddc1328b068fb71f5412a87d90fb609b41338dbb16151f6e3ea87d904aa36ec58f8265171d1f667c686450306071414a86370baa35b23eac2a90faa1f6c3ec87db0fba1f7c5a6826716551f7e1358b53063e0c843e08ba88fbb1f6c3ee826b04c62e3a3eec0e1056e2b123edc7b7076e2bb23eccbd304d62cfa3ebcdff03b11f563ea826904c62c2a3eacaff04ca2caa3e9c0bb17291f46119806c8f9b153427247cb8b2a17423e4c2a9054a25ca3e3c4ad09c51f0622284471fc9156e2ad855d16722e4459347bd8986131c46b47bb955e045c58a47b786aa2cd45a7835f06c22bd23dac00d1b191e361ed8a7085eb3c540f782f482171e3408583ce8f67195479b47b18a4216323d7c4191ce51eb632885091e151ea62d785d08f4f196c29f47a58316107c3fe476388361d8a3d1c3a3079d1e8602b8a5c8f3b136c26a84808f37196c720469f81121a7a3ccc1390bea3aba3cbc4191b851e5637d87188f271e1c1018a9f09011e46092818f07e91e3e0cc8df28f1b0f3456785b3049d1e2e23a84ad0956016c01241278826147c0934789884611640b78eda8b1b106481f447b895a06bc23d44af895e3ed2004c0090b191e1e0048f448f0b00247f4478380122eba3c0c0091fb917b600485ec82670024099477d80122f6a3bac0091d451dce0048fa48ed700247df475980123e6a3a6c0091f8d1ab60048e5c8d43002466e44d38012134a268c00909a1144600485108ceb002433a452b801214aa341c00914f918260048f02813b002404e424180120902298c0090a6114960048524840f002410345f1801237022f1c0090ed5168e0048da88a4f00246bb44e7801235e2012c009004912060048480890f104c28f85090ca2176c09387670c01069e0d3895088f700246c484ff1fd105ee0bd8780838f11a40e344798caa1dca219c4130f3508c62908230885b06547ff434f832a367a157c5e91a8d0a5e32f8f46816f12cc05b4289891e1a0a11cc65f1f01029e00482170022029a0a3c2d7028d07ce0c78df4838f11c477541ad831e38120d5c6530c1103f60d580fc81670b347a9408d82523ce200fc6a10eb2007c15786ad00220b9c0d981ad035e06c4046842d042a391c28285f10f821f4c3dd87cd0a42197470580b30876178c3e4834f0fad02ce15786ad036606bc2d88297086a35a2046c01f00220a240f98759015e1d34157813d0d5a06cc0d681af08ea02340e38cf91982317c11c808b090e123467d8da519fd02360d681b1042a) (q (ReplayFast.packedGroup 6 0x31466248b0885570bcc1554c498d2604141e683cf096a325a623cfef03a62fa40ea810f0ea931162908f6a85570aac4c34c438956138a14ec29d181530c606c82ca985f0354128484f9a9e213a5edc97111f22f6c2628bae984b0ef41fb83be983f273c16889f2982717bc1634baf975e284c16b8a528263273409882c497f72fec51582df11fd303e18f8c0e960f154c54a8b070469303e33d8c5c980b361c10a4bff945213145134969931225cc168896897f70b6c16c891697e729442078a4297e3283c16a8a4c97b725c447c84c511f520d6298822b03fe204c41a4bd389e2167a5dfca33136e29147268a1291bf148428f88de975f23ec4854ba98c1e182c4174ba59fbe2e7633684f097331674240479182ee1e425a1c16f1dc50fee1df83fb07792bfe2ca83be906f190c41b4a0384a23b0424240d581aa280a4f8c6692001205e0978816928f2bfc5a1481788560542155c2ab128d0a6e154829a902b20541b1881693df27c41ed89ee972b13e41a54b91877a0efc0ad83f7174913264a884c9128e13144f244c989923eba1fdc3fb075d2e3e5008d9719252e2e811861316512df601d8db11c6a126c2e944fd8b1e3f7a27cc4f909f92dee5948fde9527067470347c995261f2415689d296ef0bcc78e903312fd2096220882496c703447b14b6185d616c42784a9588ca2a525a7c4311eb5173e28a85ce969b2c9c2cf4aff89922bfc5274b4395fe25f259fc6271cf12ce63308618905f0bac4174b358cd20e52599c50f1026006c2ad482d905a21d2595cb2b16072c0c4be4b2b85663fe2593c46f08ce138a591c2ad14a52c7e09683ac963b031c7eb8b008fc711c43f14b1592b60a7c4ba4b0b85a225aa583c01f1f762c1630f839493bf19844ef49278a4239c23dec7bd124e132446a4b0385622692431c8631e4d2bfe26384c312fd2bd640986ac95af11dc56b4af1801e3762303c67b0c0d2bb633d8ce895cb2b941aa835918b12b96629836119c52b7611f82c68f2305bc0a7477d88221e42274c01f0ef9071e23b81c6816f00f4274405780ae02da569c01f090101060e280408033147c00c4acb8cae388a2bcc6570af12b1620d8b788ceb06cc33a42419d4e090255ec9eb0836106415688d8956b0acc4564ab196422d6a292c01f0a4929f61de83bf08560eba53bca7714fa0b6c16e88ea955f0aa44ed4aa7953e276c154897a953f0a94156894c95370a4c753852695332a6c54c484d909a06bc14745d78cde175a54ecf2912152a6e15682b314952a664bd82b113412a4e3e4894694fb276c16f890694ef249452682d913e529c621b83fb0779297614782950366204a356cea70d59295e12b83bc94431fd40048638940703640be49fd924221c204ec01f013925c64fe8f2f05ba0b3c4b849fd91b23e1c46449cb87be28e2424cf3312a11be637c89ca816702cc6e744e789ce0f42034cd5119ce34cc0348c328a4b149442449e9883227a24fbc9e717e20d5c5fc49e786c60d6461843ad80f6082a010c0210759132e1dd80d70995239647289d305ba279a4f5c419083624324f4c6531c26398a064c653019211424f1c23705752086410818293bf1d342e7860b030501f603e834c938b01540eb49c397d2300a4b2c0eb01e200924afc95f03d2078c660495f980a077460949499292334c0f48c24929307ac0f78c0491fb23f466081e519a523f60f581dd19f523460f481dd18290ade0e281d50083010415b41ed99a2308c0f68d24917b05dc040852690f3103420d88d090ef36544bb486f883221ba43ac9810542280a439c97b053e257a422c84512f521c64cb841511a521be20f88d290db16dc25c481d890216dc40e486b96f62522434c58f1f79219e15982ad1215218e15982ad145121862ca8e0290bf0d8c5be485d9346366c4c0485b8ff63f1422148599b6a2d7a42bccfd184e079c69548559fde299a429cce903de302a428c05b0ee9044e2d78112909f38dc525484d90260a4a425c89100c6261a424c5030901211e56983ad163921161ed89768bdf17cc2f7879c908326fc4e1483f86aa351241ec6430c6a174241dc0ef004920de31d8836907310747a448378a06204a41ac4b9090120ce2228ed8906300cc18d4151833a05420edc2b703b520be4098182905b0a7c4b2482993020ac44d44825856e0762085c1590215207e40f8a4c904713cc2f7848090433a3c2db8480903f0f6c51f481d861a12e240dc5c305e9206617684af1b6d201e4038bff023630da40bc35919652056624835718890c662578318902716e42da8480826717b4099840689fb13f40c148119a3610b23f0c7e114491ff600f85a30ff920164028801823a2002056c0770159203e4078d2d0b8a347a407c5c30b8e348a3fbc36f1b69173e3a685ce89bb13743fb480d8ffa18ec7bf480b80fa2ad2404cd8708d5201e08e8117196d20165fe880382363082400c11719491ffe0e2804106620a3427884808ffb164430bc6610c2d1fee31d86310b9d0f664bf83d912ed1fe61228024840f15c406e82068fef344c1978c1e837709ac0dd47f58e9a06a23f9c60f08891fc61368cd68fdf2c142e984970e991fb6068802489bf2e74126810909bd18562d186148fd7006c0d447e9810200923f3c2030a051ede3db85f689bf0f0c14a84a909bd1c4638883ea8f0b) (ReplayFast.packedGroup 6 0x3262680c26704ca3272323c6330c8d33fe0cc88949387270c19e4cd990ce336267ec39519f70cd41bc4039842600e267cc2ad136d33de49e82b1126500e601c8ced850a2dda407c41b209500e65bb82350fc200e454c8b2b1e2e09fc3a8823f04860344282801f01ee33b47fd8abd20b6387c3138bdb1ca2203c5988a5299db14543c38531039e083c0534cab847a31e24dfc823059526f6134826304d632aa099ca95047a04ca01ccb7700723e5a18ec2eb063a16ec4de403996ee26fc1078213046a09fc0688751047e33b43da80391bda1ab432180a699db3fec18f8ce71292203c64d8c4e863b0cf41bd831c99cf325c4b849c18d4e0a3a4dfcb770a2a199400f820f04260a1413f80d1046a27047a78f5701ee33b46fd489f883e26fa441c30d079921fe6d7887f113e0b3c44146818d0225425cecce7173a243267ac12b010133b60e780a699d325c431188d5119214644664ce7882a107c52349f993f200925cec41312092ad65ce8516938319942d18f568c9319241bc42e985d2092a445c60f15690ebe1dc888b075d26fe20a8a86908321044df89c08907182c307848291173cf41df4889801636c2311c87b1112224c44786231115338e0bb840899bf189c7104cdd9352268420e88d699b319ec6064ccf801a070a64dc8d701122242069c3bf0772034c6e34a9d8cf6333a4dec45509e2145a463cb5319350b3616688c686ef10d40ab430b86160dda4d6c17902e2053a470ca2714d60b7448948df8a3e14847c188df05ba26f237cc2dd12890e361c6874a8d0326b454e44a586f61a02059c6f911c2129405946f9894a1be44704cd796a62b920accd6b02b20eea3bac105205637f21bbc0f301da1dd41bb4cd39ed614844994cc5803e3f9c0798774889b18d42264cc38cf62b92558cab10edd035606a84a090e321e44384c4f96a6313a1c2c63307090e3e1c98e2b071d330667a8b4890db0c4443649358a42147c49a4cb580821e1a1b9c73b06e532ce32383d098871244621414d829a052c0be4cb1807e13a2599c2eb0a2a2cca02dc33500b51fa611a8c7b07290dde185837706de1fa2651c3c11b4d328600f85150b4618622b7c56f1d01325663d8234983f029c11a41ed83da2d4c6684bf193ea08d250ccc1f17e20b6c1668a1898ef18cc63b4c1f983e276a585c9a3161625ea648c4c50a75323e64883591a911916122864498f308d44fa839498ef18ec3218820982b055c6e58be097f7066473d4bed811202c25a1c51f20152bb6620835919452b761ac8cb4956b161c30584af0f0d285e27a873a8c8f18ec3218647104127d663d81050c3d272e1ac83631a9923962f98adc917b0ab41598a3290cf07a40f78cec90ab250c46182cf128910262f6840884db10a4063425d91920224443425b84b609b412e8ca084b732ac12d8d0a864f0c9c64a885480ef00cc0be80770049041e08389768be301dc2f84855864e31da3fcc5670ef11fbe18a831708de285a3f0cab518f10dce1b9817c8fb725ec16d89a28c071954301473d855a0a844fa40a9821e02a2189c36f01b502a6054831283973cfc0e588808e6f2fec47246b588320322021c55300851a9e0bf88bc8b9b25144b382d5130114de2a6850d0fdd13363f084a387ca272a100c2010ff20b1a15bc201058e0914165802502ee05e402d40438946010c2aa822f17d20adc2668bd510c513362aa8043045e0adc5f48c470946218c7ae83df147a0ab44ca42b78cce40c46b88441056d128e0218555067a08bc5f444898b0e165c240428784a617dc81740438086199c2aa90311ae2110402bc9410ba5010e2aa8043070e1d44431805717aa0e0425940578ea208cc2aa8043070e19ac6cc805710c62ddc3608f2b12e206de2178f9c80af2fb455a808910cd010e2aa822f0086015c3a8886309622f54259836f08d5015e35388550ea1010e1178555067a0df40218b770ea23fbc0db853508d61224143827500ad12263a88b770d82173413b8db516860a3a143c3bd050230945ad41b78d4e2a643a88fef191d010e2aa831f045e14dc2448c0316ee1d4412a82871fde14d45768043099a128c60a87db1985010e39b873d0d6a1acc0db8cc30086302a2e6cb77153215d42cd8971157a378441488c90b9a259a197c32f16a508162408205042932b63bc829a956b0ab455a4c97856621d264ac203090109ce13f82730509323e15682b31d9d322602c86ac9283165414dcaaf053625025d7c0f5051a09f247dc8f707ce21d647d8bae8277005c09d482d90ea0ab441644d783b208aa259c4d70965321e217861c990b166c5bb4c838a3e163263fc30f00b520c625588308413082411548199bfa20641b64c7d87821202548c813052912ce68c8315152212cc14a40578522015c14746a798fa1a9c60a4c7b8a6631ea63ec1e503c630d2353c1ef0d4d31661ab8d4090a7214c0f58c5898f702ac1154c7991220ac44434c779d0a12025f6cbed03de078c63147ff839e1ffa09dc0150276015263ac813052131b675f86f098d7124c2704c698f3a13ec27f818498a72b3c6294c6782f208aa388c061032238622c0c6e10b821c422bec58108ba15f241dc0f7107531660f48c34955f0aa415682a1138d234654f8aae853b234414e4ac58a422b1262bc0551c9d315672780171ff9314e0828c971f71))))) (q (q (q (ReplayFast.packedGroup 6 0xe1477e475986ee10d47ad8dbb01da03cc6b48d6109a613942708039042a08d40fe8e970f15198e01c846c8c37083460f44d3886a144c331801f0c361d642699010825305e4094878a928701b402149258fea187a428c155025620fa3f9c01f10a1134626887fa8a87147c29089ba81e303c401f450b8cc6124c305850b0a861fcc63e49218e2228b214bc3e5052d044e2208112922f0cb44fb4915868238c247ec6510a12324a17dc09514020bec34248ed91da196c6ee48ed933e195c4d048eb866a0e7a468cea70522159c240476b8ed6185a44fccad16ed220e41e8e8c8c73165431c4097812e2402365c9a312d6234c3658af890cf3d94118485f8b360aba199c3df06651e2621183a30f12116431d8dbe90b70c441e943d5865a216a1bcc0eb122d076e30f837902f205c40bf83d503b514be29785ec90b70c846154857831602240a24107820e255a41fc01f004903ae20f8413121d02760ce815501d603c404e45cf87122a8a2adc2331f2913fe23589f702322052236c4e5164e11b42488ecb169a1d342ad409d813a0532161cf35191d05ee30985ce80f701ec0bd84ff058511d63de88cb122a1314489446d88ea11b42714839803e26fa3edc01f0b462ce2114c2290fb520ce675835719c120961af883e8c47188c73988c912662b144be43ff87fe01f240cc6fb0c2d1fd6584822b18f63c8a3f4c85f16cd1f962e38d548fb723b420d89f28c47234c49c897b0c46267a3c2c94717fd1ce600f8e0d1b9a3ae454a84808e37261428489888c47148439c43dd94ca29ec1ee8a888c13064c0c888a88c0f267c28489a28adf2514739894c8ad710ac0ab4551914e22a420788ae8a8f20e477445378a6e0d8c42b45378a6e31c2273c255181d0e9e00e83a709cd042e567810a89af106426b42e985d21f9229bcbef03ce317a120c439087a10fc53741d183a2090226bc40d148d132e3ed894c863b33fc4ed418790de061c46c42ed90b624844928413123d08a620c841f11d5061e20d89a2815b08a4056413380c221fa077c42b1eb500e62a98133030e083c10980ef00721d441bd8b4f0b363fec24b8517047a08d412a8505063e007c47282ed04fa330c21184550ade0c7464b88fc863b25c46748c4f0112188a176c01f01ee09e44e08d8f1bda12920c3c20f042604cc0778039092e166c00f82350b1614c47fd82ed156a132c28b823d063e1fa40c38c7911ca0c7466b894911f6214a265c23501ea26b413e8cab051a08aa185c50f0fe903be09982130b2a0a1410780f7107a03bc2af854d046a029c6f6801f09b613541858255063e181c33d811d17d60d64604430b89ea288411e4269855a3e4a124c867187607ac60642238e9a175426a8784830f0cdc583413389ae04cc0c385510a26151c4e88832830f04cc26b820f003e2e2c5bd82350c1e061c22c8171112e182411541878266135c5bd820f003e225c3f44133803e14dc26b858f09ae3f7c4128669030e04cc26b8497047a2b5c1098b07066e09a20c3c4d7092e3d2c11a82ed1fbe13cc0c2823d041e0edc0c3856b16c22fc463c88191dee383c19e418789ae125c7a5823505da3f7c2798185076e04cc11e8ad7042619a45838337113e220c4a4413389ae125c7a5823505da3f7c27981850616061c09989f1053504ce0ab81a315ae2a5411a82ed092e084c107801f160e0e543f4833700b20c1c6db803f0266132a0c3c4d71fbe209411a84d71fbe125c7a582ed09e6061418586690c66193c26b83b10816125c11e8ad7046a0bb42ba8213041e141400f87e9160e31e41118c491bfe0cdc01f8d0f049230bc38d818708a21cb436c88d110a627bc710862701920ab44f048d1929e25144778e3c8617135c7ef830b104b2d8414d430b89ae0edc7ef83b51fb2125c7a5823505da13cc0c2823d15ae084c107831f003e19a45838395066e227c18588d11242336226bc55309ad1ffe4de826704c633c226bcb77003e135c28785150cc205d226bc7ff077e2ddc00f8ad70ba61e7441e87ff152a08d410788250cd23bdc22c8b6104ae05c426b482596ee174c26d823d046a0cd458247ff95ae2a545bb820f003e174c7d084db0f3a1b7c412894316421dec06784370f8a1ffa4a1c29b0ba620f42d88efb1e62250c7f648258ba61b7c00f8ad70f3a136c7d0883d152a08d417689f916421dec16580cf086e095c0bb87ff0cd220941e149f997c20a6c41e85d30b623fb477d894382fe33f2477c94312a60b444a24249849227e218ec33d11de37fc54a8497076e0c7413e828d1749273e35383c2913f0c7c66b4269913e2f741348aec913f098c2b448978b0e182c3078cb49107098c57245cf8a1e18442e7471b912e06444f989db139e286438d486d9cfa1fc242dc41b113d16de2db88828a5f14bc43642098cd215aa051c0a304111fb60d987ec89bf159c26f484788d2211a408cf1910b51e4e1f288108d9b1b343c94783803e1e0a411c5c3131d20761d2881c90271a9c548477b90463a02322c24310260a54298877a848f091c322402581e603b401247ff849e30c4126456f844a1ffa068c0d1176a15bc1254d0f8d4e0a4a685c3cb02f934163328f568e2f1994212871690a335846b4885102a9340623885b51d7d00e66808b7701ea00e2680cf9716ed26f6668826b1a511fc64de8d010fe2) (q (ReplayFast.packedGroup 6 0xbcc2d8822d09b201fc0ce80b9060a043425680f2821b067411989c51d7e05dc0968ffd0be22e2c56b821481e701fc26c822d01720674119846f152a085458f817d01020a2c58e407b89b201fc119807b050603d45a7828504fa19b47ef828d09e101ee0ce822d00fe08cc10a807b0c8204b41d682831fed01ee10a801f0ee601fc7b680f3175e01ea079c19d1dc501ee0ce822d17d205dc0968f2500f619241498bb902ae11544e18390810327dc0f7860880ff007c0ce823309b22fac57a8bef07861de40bf810d00fe11a4248808117162a4c10a80f30ce90206119819d003e2fac57a84d905062fba03fc4d917d608cc0ce801f15ea2fbc1e1810d02fe05dc3bc807f041e2a5456b823d107202045e98b8a80ff08cc0ce801f17d62bd460884d917de0f0c0868791042a2dcc03f802496e72dcc0f489f697df08cc7fd8b2318212bd624a8bef16ee3fdc54881bf04ea379c57a4beb89b2300c1098c1916460f0c5f7817f17d52c8e1198b2b0a120acc5914bef87861de43c882750d892fae106819d08d2070424d889f05e61fec7408b8a94570ab45154be184660ab47be46098c1233ba5eacbd507ab0cac1ea431780660c5a5eec5751fa52f4e4b28b5e9753060c2f48a7e905f194472b4483803e120a174c82f05d12e962a98393041e32522eac5d5174a0d8c67981e5198d2e9662d81e5189917560ee81eb18c60d8c68142eb85d61752297c2eb0a5d29be1758a6e93bf0bac4ef448385d6120a331c2eb0cc5142e175850a879b0bac1e6409d85d602720edc2eb03b511b6175846c938b0bac4e2430b85d60c2a5cac2eb1945222e175888a829b0bac0a640d585d603521b9c2eb06e501de175807697170bac617483185d620c209dc2eb0275280e1758a028fd70bac3f544f985d613e253fc2eb17292086175882086330bac18c405585d60152023c2eb008d00ce17580328ac30bac2b0447b85d611ea257c2eb095d1516175854489e30bac27844a185d61282242c2eb0909111e1758446888b0bac222444385d6110a1e0c2eb07810cc6175833081af0bac06b404985d601220d4c2eb035106161758184819b0bac066418385d6060a0bec2eb02f908861108a7e96cf3b6c1d18c1683630bac0d88c688be30bac2f8820a96c3064473a4b019b462c9449944b59ce6156a0e8c4b503a1274608682728f0b1e144a38972937b08cc01c49259d622d4c66a45998b12166424048db9b320e523afc43102ad06be434858f0bd217941d74041892e06bc2b38f610902182c30780408e5f236c4d546499602192231ec54d058f0bac3098493058d00ae192802a8c7303a44928ca8894f08cc548875086a70bac2a5846c81d30d4c65382131932129c0748bfc894f02ec01c806c86a71f4c5fe811d19490b1e8118ffb1e9626f2141c5951ed9080e15684c8828f3c1c0a3875f01c21b244f18282838f1054397413585d602cc1018b210c7a0b2c09a8353058e18d4321801f17a6085406d84951b763e3c21b8389046a071c298405b8676016a101c1fb0406129a175c2eb053618e44e846418c82315a558c4ad18d917561e085d48217042c5584b59895630b22ebc045064a175a584c36317dd17ee6108c390bf630da583d0190469272e01d804f0afd249e1908d72924b0d8c62048978b1e206237dc01f086e1bec2c78a210c2d211e49a8f6a8c8b0f94493460986ae320428289ca88ef11dc42343a781562492007c00f074d14b60d78896865f0cdc19740a5814a3f02056c1950c11014602880ac814714b405142b7803e0ada0d9c1b30c8920d600f8834960b315437844df8926137a123c1b3048d1dd60d7877480ef06c403b4327803e0c9a100c01f0401211e23f884695db328430e4ae5803e304a56ec49717510fbe2ed840f07dd2b2e1c48038958b17ac7614ab58e4236cc39682e70d22087407d8e9c8f03294420e890889931be44c0895305b22362247c59309b6174a180c30115690cbe1b78b588603084c18080bb1802047465c4301989613246008c9d03d2123c01b832f0922332c354867100722b141c987c706ce1e0464f8caf064a0c02197c4c9180232740f4832f1979132601c87f1050a13223c0c36f15b913263e98cbd158a13221d4c3a90f012b162a98ab5997e0d8c62541e783ce0cba3fac3111fd514be297882080a72c2463d80530fe92a8e086828e89c314b42704a919bde3fdc63a4a89817600e2241c4970a16120a53dc40d0826268a068c12d01a20b12537cd0b030527e64fc8d9b153127e611989f89443184428a801f0a1e088c5bb801f16661d423cac01f0f29277e81889de94330ab41598a1293f325f44bd8975032a414a4f9c2431a0127be1a08e311b562b2a21ac039086927061f48c34901b08b401c44358b2210d440649bf8b6216921e6cc77079920de3538837052926f627981849377010c27249ad80723e12264c5d3099122262d886e48fb72224727478b8956360a37cc78b05be1be23c5c8c305b623223b5c5dd05ae40e23acc31f072d1c1e1b7833c89c3179c72f44d98e0e03b426c858f16ed134e62c8d5286ef38cc6e240ed86ee03d4076850f0a2a007c5bb874d12510f8e31983e2886b007c3b540ed81da124424984d881db134c21a83771ac235a407980ed0eb202ec66280150f1613846d287da8eb310d43ac896b8b1e) (ReplayFast.packedGroup 6 0x27b450282991471076e24b860f0a9e145a0ebc00306c60d845ec41c9887610e4542891f011222fc1198fe1150506f604488be8377124c27a810d047a172c2f1860b07810696256854b1f0906063188b6682d30dbc027818082bb246404488b682b310fc21d8423121e29541c180891161011e249878a800f00044de90248007057455f80010876000c56d81a515c6011c003827b04f22b0c5688b6d1d99001e0018adb02d2011c0d28ae302ba2afc000843f087610f40dd8ac31d9a1b74373870107420e6c1ce8ad108c2001c5dc815906863bfc3498adf06de29b2001c1bd0ce21b74375867715ce0c840ae8abf000210ec21e83b515c60e6c1ce845d00060bda0dec15d157e058c0228ac916d22a3a0ddc15d157e36f4000404795ce0cac1968aef008e2a3a0d2c15d157e0ed4000416982ba2afc0b3c3b70001057608d8ae6821b13d4241900e808f2e8c56f835706722bca01ac323005f00bc275401389e60612000c00102ba004c579835f15d500ae18f832d06422acc552836f09560ffc023400182ba04340008abf006a2b9c0158aef02321f4c547400182ba3f440ae810d073200047e686770dc22b9c5708e1b151d05761b1815c82c710fc21e830282bb0574009810d00622f34015835917be2edc0b38ba11746058c55b8bc3065a385a0b3c013021a0c8423e86dd0ce2011470d8ab682c710fc21d8ba309560dbc55b8315065a0e8c52a415d80260d8c018815d17422f3418f8013021a00ac23e8bdf0dba0cec3388045156d0576009833502ba0d8c5ef415d821a00c4009802b029f0d8c5e64001863e10fc21e8ae31c2e3f34000802d0e062a3c374833705fe2b6a065c3a3048100ae21e8439005502de5e383211735022e3238ee480eb0cac5e34037904214bc1fe85ed07f212dc05b40138426004a017cd930d8500ae195858108f9004e0098039021a083c0178acd0e8e2b542a9827100560e4c57386a90dce19ec03a832115be0dbc56d402f821a004c01b81bb005e2e1c135867b065a0cac190835915422e345c08ba3170900be0868013006e00e40dd802f0116154c1c98397050a032c1ac811b161d032e22a845704e213d439d836f029e032c3cf8b0c819710ec21e813f11ce1e24474408b821a00dc01c81bb06b209c421d8553072e2c4c5d58c2508620a1409f88e8805f13bc3548701005e3f347e7402f81c2083c27786a90e023f3435786c70e621ac435b8271005e123433d8ae106560fa412f856d0afa1184045803906a62dc2045c705005e0694316816302ba059c0b4807303ea07dc16b82d1011602d43448685019636cc337821d0392077415a41bb807210f421c8b3d0b8a046c57e81bb07d60cb470d8a9683771c3c3808fcd07662cda01bc10d037a075c01b81bb02820d5456f41d795d60d645d641bd807204342a9839306de06f45a087ff173619ec1908bc6837b00dc0dd81410e8e2b6c138867b06422b9a01bc03703770d8456a4037887610e42fe84210e3a1acc0158361158500ae138874e8027075c015810d042608cc28280bb006e06f41c881db03763b2c621801283b710e45538a99046618b40ae8873133e25ec59d8e01137e2c2a0dec43f070606847d8823309ca22f441182c2806f08cc21c846d0ba62a644318751070612cc5ea402b8426075c01b80bb09ea08cc21d8439005606ec2cf84e51d960e143308b39175217a41c182ad148106ee0f58a9703de2d12015c0af021a076c0de802b156606ec54b41db89ea08cc21d84390b3e139476583850cc22ce45d485e90706265a015c10d087a0a240de881b00562d120dec43f03b62e6c1b08ada806f08cc086843f087a00dc24580bb03ae2a5c2368b450b8607bc17a81db165d00de08681d7017600dc119846d091a09ac0de86a90d621aac33886b70ce6079c0f5c1eb03d22aca0f3c23308da10fc0ed81e7008a1d6c5cf41e79566096455241db86de12cc58a41d7887e10e41c4837f145e0ab44c541b98cd21ea2086c10d15ed06061c8901308aa0c62086c10d03022d2a086c1b916ea04341078be683730d645dd81db1576075c5d380450dda1acc0f481b883af076c55d81d7021a2f9c80b903b06de2dac00a839f03ce2f920edce1b03af04345f381d715122aea0ebc1d717ca06045a5831f0fa9075e19d8abb023a2f420c0c10d1f95011621f843d008a0c9417f410d86c62bda079c37f007102de54681da811b018c5b08e6f023d01fe14d8fed16ed01ee3e9801900f601fc3a88b7713e61b042ea87511a322bc48148aa3093202dc53e407f803201b471385b10abe2aba03dc235003302ec00c822d00f61bc4557855f0ea101ee00c8aaf0ea21364416807b050612ec5f085090a761d2c3948213092a01fc1c48269032a1e5a03fcbe10a1225645ac818080f700645f084d9105a300c1098509183100660ce807f045a01ec10980190fb6020404681c308ca119c6b389c4811b08b40ce800b007a075c0ab879110b211bc1b9401980f601fc1168be9033a08cc04689f3038200643208def159e05dc7f6827504ee0fea00cc19d003e1dcc03d820d042601fc11684d90abe2c8c079828b047e09d40be8157025e102c00c8c3f022e32ea00cc23316561314263886306fe0e2445e8bbf00322a62079c777143203cc0f78c27183a0ae460d40f39a562e0c684407b80f6))) (q (ReplayFast.packedGroup 6 0x220c18587e282970f04257833c809f23dc47c88df172612ec2e98bda806700cc01c84d9152a3fcc56b822d033a083c10980b9009e3e842e98e81066a1b7c67a814b0f22352c7dc8a7c8297052c0a689c503d607be5c5889e83d727444b2404f807202e401984d9152a3fcc56b837f041e125c163877b076e067405d87910762157c810833d171637f444f4033807202ec116819d06fe102c5658505006618f41db8213007e270c19e84e9009e2cac54c8535126a0dd2019c03909b22a541098da719da052c019875083cf2af447b413b827607620eec1ff0469000e001858715ad004e2e484f90025075e1588980839309a443941bd833a21440ab41bb8206064403182fa834b07c410c418f8a9a00e40014181a0a623320b5c6350c861f2a0b4c29f12a9059e48b846a82c7005464441598832265a054c233128501661dc8447075d013e02c804f061e02a20a8c693050d053e20f8c32828325340a7894b02a205644a9841902810566330858f1bf105460a7894b129a253c49687b91186106c3cd87210e4e36cc39f815112a617a433089450ade0434118829b09761104590888903e21a844354151929e253449685211186063c2c6414f929a253c32d840d08961c9c39f892d0a4205044a9858f06ea1e9c28284bb07c61b920a0c94f125a14841eb410d90aa043446482d312cd043616c82cc815302a41c841018cca3a0a019c0bb067a02f405c837f0066409c0be40cb89260f0427140c5842e004429840b78c16183c2858b9481173dd41ed83e7147900060008ab480eb0004080406f80023a7a02ac00102d50116000867c806f000434840358fda2a6a018c05503b100be3fd8b38805720942694013892611142404007892612ac23140058906182c0c24003803e1a0c001846f09522a540ed860b0305000e34184931f92004c2404001800601bc003802b0002001458980c5006a1c0c5e586e9008a058c1b18aad16ba2f3419d81a4800b0004003802b000600c421f843b087a0c84017839d0736001422e821105fd00be003802b0642000c018843f087a1c0c33b86e90dc2116c17e4001800e00ac0008037076201bc5888bbd023200d41908aab17820cec0454007800e00bc1b780372026115422b83ff00660c6425785cf0072000c0a78007005e0dbc01b901308aa115c1ff8033063212bc2e7803900de000c03a8007005e0dbc01b901308aa115c1ff8033063212bc2e78039065e000c08c8363156d00ae5cb802b000e000c045838900720d8c5d0408b800e00dc22a80031b320562015c02f063e00dc0038457065600ac0b48b9f000600041b1863d174101d61b18b1a806f000c037803706c22c5a01bc037000e0e240ee4037805e001c000803703ae13d40ed807517ae00d45cd836f0fde1e245a4407586c2000a01bc02f0002075c2a6801f037500be0c08003005e0d641b18bb7000e000456584310c7a07d40ac402f80060d645d54007887610e4003808b14be000c1b08075006e00ba045c43b08720544003891f087e29cc001837f037901d621d8439087e001c539836f087a29d40a8800300020c7c05b83b11fd6072408681ee806f001c0a8800117920602017c43b087210fc00381ef14e5001e065807502a2000c000843d08720d641b18089000e08cc00f814111760df401b81eb1165001e00180cb01120d8c0a8806f000210f421c8007003e050445d8397063e00e4183816716362e841a2802f17be124c04540078006032c1b1807500de079c1c880bb043a001c58d8ab702322f32003c001092e001a0f3c00301960d8c21e843906fe079c10e81f714b10876001835900de2c3c09f8b8483ef10e4421807500de00041fb834506de408c5d08b1b079a00bc2498bde83cf000c1b18075000207dc1a2836f2046079a0fbc00306c60d640008bb70c7a2eac0fac32b1765032e03a8151000210fc21e8439123a246c3d583b11d7a23c415189230b263fac81087f506de338a01bc529092e153c2a5850d006d01d60a880030872032c119814106fa07dc0fa8075122107de0018151046605041be8439116601d61b081d700ea152c5eb41f58112000a0a0c43f0872246c04488b881970544000843d087207d4065837f028224743d5818103ae0d141b881bb092e076c7ef852d0a5d05060a0800306c22e220fac39703bb00e40eb414180de000c09f8141162d032e03780cb07750546037815702a20774079800103ba184c24b85050816054400185750c5a18a421d8625087210ac52f8a8706b20ec430087650e7e07d4541823d0a720cac5d541f5887210ec21e8a7510ca000424b85450a1a144418883cc83bb05440ee842b03df000c21d843914be0d641b181eb976e0dbc0f3cba106422f320eec42b1faa10e421d843d14ea00041d886931fd6281c1518a8482a310fc21d843914e610ac1c8843f087210ec539812f00de075c0a889bd072901be0378001076e0606001835906c22eb20b3c00306b20d8c01c8bb680df059c03781d682bb1e24319818080df059c000849709ea076c1da806f137a153400f815d19660f340b7836f08b20e420aec003087a10e40ae8a5906c201d45eb415d8466000c21f843d070238940ae406f800213d40ed8497087610f47ef84fd0c16330400f837115ba20840378fe314f101be000859b087a10e4037816d0eba) (q (ReplayFast.packedGroup 6 0x33425888ed09862684778872d0db2064403189471c7a100478e84d90ea233dc0d58f20819b12c447684c313423bc439686d90e4e35ec39286950322018c23a89471c7a03345b0813f02ca3dba0f3c88f00c626120edc12f08163f9a024c0490afd06ae096823f0ec105a6119838700d90576284882e82b3080c4ee4027804e38420a5c5a70295055639e816912cd054605981fb042905363338b34826f16c411f86c11dde08b45588d7080af015c3a841159dba07ec63341018b4a19842c8863b09521e0a03ec41d00f903ce60184b081d72c2461340e98a76365c5f640df84860a0204bca21003e1844306861301be025c599860d0c22288406f801f02f61d4206fc23307823e1206ac3c3053501f60af81150a0101e62848b930b8606aa03bc6330c76190c740848480df099c1328300805f163c0174025812a040c03740218aa600ca007c37b01d20c3c00788eb0411003e0078021004a0ed431c4051876e18e2012c6930ea1008607480cf06f603840108fa300fa35fc80a8a6f02fa11541e483ba804303a4187837b11d60cdc0108acb063e046c4298b531065003e074837b0712007c010830d1596003c0888e670d2634641da83b108b218c431a875f004a05f40288214804b033c1bd8acb063e01f406f8bb105e62d4a007c0e9003e0084187800f08623664319815502ee04ac09683d1004a17dc01fc27d1391003e00f802101d20c3418780d31596003c1db83b51ad61164319863107a205dc16480b30b3a162c102883a801f03a400f8021061a033c1bd8acb001e15941d883c908b218c431a89c90b3a09f473685f700f2037c75c400f81d20cdc187801f0042034c1dd8455001e190c03b817901aa00fc3d040df8b3a09f424089910a05035606a80ea80ef03a400783cb0c8618ec1dd8455066e0c3c1bd88eb07120084069807701be03cc1228105180625c203bc077094203ae13e80b280ef05f4165822100ed003e1dd845501d2007c010830d01a60f4400780eb02ee04042b185f309021674079410183060b2416585670cfe13ec5cc40eb8166162c0a8827c8043034c24d80e901d604043458b291d760e942d9802102ee03cc1dd81551b8d04060758f13019e0dec5658fb10cd216bc1db8a7f09fd03ce1d88693139101e6395807d069a35fc03c817c81d7406c2ca875081d30e1c1c480eb021e03cc2db8feb020240a4074410181e60e1c067837b02020d342db8feb071231ac3da833c8203040456584e6820303cc7f58acf139103ce1d88fb103e503ae1e783d307621932074cc6b0679034e07580d3159606da069c75d02de378c00f8b2d1596095c074875d02de378c00f842f0cca2cb41bd8acb0c2a37ac1e980d311d61272075c75d02de378c00f8acb1b3a03a62cb85a30201033e211815c819b197c5ab409796ee222414d407f94f605644ce404f809e10541bc404f81d6298a019c213019e01fc14182130072033c03f8255012e2a547f98ad7041e02ec079803315960c7c282880d017a02e4787814d019a03a42d88fef1d7e08dc13c823f0ba6174424883350c9e08f407b89cf0d4e0ebc0e28641026e048402781e7153a2af40ed86cb1089076e1568a2f1492051e35f89b4809f174c25d8fa1009d03a60a680970426033c03f8a951fe62b5c07b814701d10536067807f00662bfa0a3c039041e02ec2af8595045a0cd42f78b3b03aa0ada074c59504e501fe10980cf0072025c54a8ff315ae083c05d803315960c7c07481470ba6125c7ef8fbb029a0bb47ec8b210f821dbc0bb807e829b092426481ec828f00cc04b803915ae033c0748ff3041e02ec56583350b3e1a0c279822d030a051c08583b8828f12ec5728cc9016608a46118cd103d2188a074c039033a30546b4807e819f2ddc04b8ffb0426025c01c820f017600cc56580cf0492214c4a48f5b11f62c8417640cf807202e440680bb1596025c3368a9515ae083c0798033063e20a407484971fbe13cc2788f5b10de07b44b880cf11ca1ce413c81d50b7a05dc01f8c7f040103a6282828501ea1d4459d8fef12e214d44fc409781d2007c28780390066025c1df40e9803e00e456580ed1e2e02ec07980330a0a084c074833503b620341da8385029a3bf4256814703d607ce5678750828f0a740a341eb81160ab429a41db8a1e00e41dc8097812e1222074c213003e00e456580ed1e2e143c28a80f30a0a277c0ed80e9045a051e5958847153103a60ed80390176145428789df067a03cc0198acb01d214d40a383a5018a3d520edc039017620344e141478a6a1dd440e40e991160ee204bc0bb03b6182c0a540338072288401c80bb01d22b2c01983b3041e10dc54a83b71fe6084c0f584910dbe102419a81770f4604dc09085a90bda0eac56b868309760dfc205831f0a0a369c027c2111e2e03840fa81f704aa09cc41d8441039a193c0278a9d012e0ab440f8a0f028e241a04bc1f31ce6025c484421192e207d40fb82731076073431141f784a201fa0fac09f078620ec14d41eb8ba602ec19e837f1fe2300c18f8b770ea20954590869312e214d454e40e9806600e41bf820f159607ac3098437164218f41d8821301760cf47f88c0312e2200440180e883d700e45658033041e084c40680bd01720a140f5843715ae2a545908b8b14e2271444f41eb944200e20a6c7870a2a) (ReplayFast.packedGroup 6 0x1b446a8af912f901b64be806d054a253c0eb80d31331075e07a842b15fd01b6012806c81a70fb44be8265111e00944cf8199035e269c0f987210dee0a944a780f50f22075c6af80d31f71075e2ca821c835f009413281af16561e541cb41af804a2cac2c78265003e06bc40c8396835f198c0bd40d385f2075c4c6406d84ca0e5a012c07f035e09a4132806d03ce25f4170888f0322099c044823101a60dec4cc8993131a04940124269886210bc138406d84de01b40d7c26911a901b6132806d1596223c133808901a6322c0d78c2884e3099c46a426f84ca223c13488d501122fd2134cef91655099e4d3826904ce2662134c265111e02244be8099134d099e132897d111e099c4b68ac10469099e04487b284cb25f415880cd04ca0e241334265933e0a94639894f0b62169413289a684cf099c4a782a512f9099e4be8267133e088c639426784ca157c4d387df0201099603f8e7305a20b6c639894f026e25b212fc5ab08fe11a423886e503521fac3fe84351d95096e1a48394839b16ac2b94163801600540e686ac81f7147c32d8ed280eb08cc0198c43045a0be407d897d1276064c0b18383034212cc4c689610136396c37f807502420c5c104824482c708cc11680fb12fa2fa44cf83e50cbe10b4392870b18e608cc0198c4305f234644c98103078e36542d080cd02c624a454a831a81f708b428280fb1266096c322897a84b700cc1c1825b0966255a07dc505006608b41198c4301f5096e119803318860e0c15180cd041219a418a88110886182c54a40fb85f22fa407d838300af12cc02b40fb81f6064c49c85210efe2a6454f825b0b623dfc3608b0a81f7064c1f28297056231147b58725019a0a7c315870b125e0f0c68c80fb078e24da12dcf73071a14847b9874b0e521974216829f03920e0c4ad425989220ea212bc385012e0f8a120c41f0d3d076e82e8bec83af0d041b441978b3634120c3c5af1d6901be037825a82bb062c044815c80ff00e426c803900fe102c7ad407f83ae01fc20c84cb081600e40c3819712f619544468fa90dae1a3437e822f12722d1c36d835b1d16262c031837d1305065e4bd8655111a065c3e78607133e3d6c4a684cb1f52380436a86270a36147439f82a70c0614ec2bb857b0eb22b1a0ebc07f082600e477c8b7701ea0334158815312f101fe01c807f1df220a203fc03900fe260415280ef12a5061e0c3807f03b600e20c3c0391df203340eb80390816104c77c80cd030e0ac44bc4187825e3f9a0c0c0f502a500e601c81870302232412282a5053e230c11188c4830300e420f818112a60a944c041818072107c0c38981105a0ac411180cc8073102c01c818110e217a438c8a98830306042058415048217a438c8b770b361c5a122c2b1019909064bc82b1019a0a7c50d895c84632b2c38a41818302102c4b540398816106c43c85e9007221a40c0c0cd0562232201cc5130a0a06542f488d5007206041f28d910e321c9c39f8230830317a44658181119e0e8c2028afb06fe202a0c0c8cb11aa14140ca83db06fe060201cc2410072232a120c4490eb108c63de853b11a908a657c86d31c89088e2d885951df5035606a8b76844325447a889511256294a10ec7d90501086626e8263180d066e0cd8199115908462f987e6806708cc01941bb87be06ea102c5ad05d504a60bb81288403007c44b41f78b6611da0b1c00b02c507d628784e082633fd454841138226060a095c23f026104a60958128813b02745af41ed94b60f720dbc48f044506ae5bb8751047e0a3a0acc72f188a0562066c1f703da22444bf81a5134207d40db89a5135214240668519035507de0fa81b7019a25fc0d289a1134a26a4284865d1e420b6c4a8837b131e324c3a8874b0f32049c4cd41ed834a26841c480cc836f03340d289a1071206944d08b2d11ae07b44bf80cd00720b640db895083db25fc0d289a1165a03340fa89a503ee224464d900703570dec4c740cd819a08040d289a1019a2cb446b866512fe0b64167895112de17ac5bf81ab019b07d40d289a103da03347908431034a26840cf8dca84072cfc700420192fe07d44d281a513422cb446b8e3f0dae1a340fb889110962fb20fbc1a51c522682066c98712fe07d44d2865d034a26844d481ed03260bbc36a873f0a12380429d851f019a263c1c1889083eb25fc0d289a103ea235c59689a9045e24f4119889103ee0b6c4a88f21070e0e04425898f0a461d441c5845e83ef08cc4488093034a268459689a90caa065c17786d70d1a0e1c5b0898683eb06944d0838712fe07d44c78233112204f464d81a5134219ac4c3822f127a2d1c34286f704de2d444ca8789133507d60d28381134106ae0d2842f134106960d28449035633744d488d7014225fa0d5c1ab16ee1d447808f910b7216d436641ab92de25fc0d288d7059e1c220d2c97f034a0a944a841a5834a07d411a897f09b226a43d78f2103561d420fac97f033606944d284d9135208b43d8893c838b106479641a5846622440cc84d9135207cc3908db312fe08bc3d7893d1e420b6c04989510ea21b0411f81c5034a1dda0f9c6531ebd07b64d289a912fe235c0f5c2dd031a07a620f8509167e3962066c4c3019a251c19580af00da018c14f89631e3a07a436081ab038a24f4290845e83d32cb47908c20819b)))) (q (q (ReplayFast.packedGroup 6 0x3c5c1bf89750a3e10cc03c89790f3225c204dc001015e0ac40d2407d8e1202ba028c051000308b400040738a12294a000c05b015e01cc00082ad008e3c5c1598cf90f62294a000c2ad00b6011c78b8073015e01f429080c30b1a14840238f170cb620b44868a150b620d3c0918a2b06fe28d44f5809b00021142061c07d00e602bc02d80470176030c41685b10f32273411f86c1069e151c54d8ab1145606fc37d82488187011c78b87b080fb016c0238f1700e602bc46e89b9054226bc03e8137136101f676b87230e6a1a6420e82d70ed617740c480f90e66141c0614073815e08cc078823900b6011c78b8073028e055422887230d322f841568a511212044c1f2815700fa1e4c0708595050208dc11f814a82af16c411988f91dde08fc318886082ab08cc156878080e702bc02d8073055a27aa039c07300b6011c0788f17015e08cc5f087791a3208dc11f88f9096a052a039c0f101763f6c19e805b008e3c5c057823309aa1bc462985b11d7e04dc11b88f9029601cc3d7855a829723e411c84531b361c84528890914221b2415d414784660ab451340f184662caa057c05b008e02ec11980f1028e052c4bd8a4d015e0dfc28481c902aa2d342af4155944a019c5268907083e30f421b8ebd099a30da057c0f1008e052c526865100b6241c4bd8a2f0a3e02bc2828033144a131c03385390e8a1d043778db30d920ccc51c8155045a1f720aace2f1b1e278c50740af808e052c0788a4d0ca225ec05d822d0a1228bc4da809b015e078c0f28bf906b208c20a5c04702960ab44d1414b808e016c15688d3028e03c41198af90daa1cfc303853b0976157a0a3c047153103c60238233149208cc156802480b7006402d814701ea055c2058a93008e08cc01284d9161608e40ca84510e4e1cfc07885050066084c29d8969050604c2078cb5f017613fc42c87f706fe2f544b440d3905a0b440aa409d85f240d202dc0f516be04bc05d80f1033a13a46f387911526007c05c822d0006034c04e8281066a016c10e81d5051a39a20a3c0f516be055c05d80470466051c0198097169a084c7cb8a17129216542588d16828f03d45af8157017608cc3f488590e761fdc1bf8b2709b2137431b80190e3504a642e85091a4102761198b27017603c40ce822d013a17c40948bf71f0a0852078c1bf01e1044e1198067144d02be0a38a2e80e708cc54083db151501a615982b11ed100e6057806910a600e202bc4230029011e0a5829b04660e2402b87df01760e0c2728047022606847d8810108da20b461680730a122f820a5c2330712015c08d84e48263130c26380cc80af044c1c483830176015c5ea411382260e244ac811b93e216c40018efa82270e244314015a0260ffc1a6864b202a05f400a801d0225027e2848202808f3f9402381b880e700942848c2c80a308cc012403f80e61af42764011910e018c4b9400b8a12201a001c493000615546f7813100a2046c18f8d5d0022000c0058f1d0115002e01f800b08aa108c217811b003e1f4c24980030aaa37bc0b386c1029631aa01fc11b0016000c1db842f007e124c26782550f76014201fc051036a000c01f400b82360dec02881b50042301406d400780a206d4008811b0fa6000c2aa8007092637bc25d822d017a0e240d48cdb034e06c4005809f0fe60edc3c841b1837a0edc65841a79082022c78b886704c61d440d386c10b3623ea0d4c0030aaa124c6f781319a321d42028c1a90aaa08d40288dbd0236008410a81fb177204c20d4c0511b7a046c010837f042a361c62e40d382522d7a028c7d301a615a2008c7d30022034c02883b70ad1014608d831f0fa6004406980510352098c3e141a99816098c33d405180a23082069c00301a62dda028c11700a1004608d8021002234841af8d1c8023000c642801081a709dc09840118926000c00882690261004624980030aaa37bc069801f02ce0044360875081a7000c78481308023124c001801f0aaa37bc0b3811b00420c7c3e9829d1eb621d446382b1100e034c00885ff1219059e2678b2904c904d60108b4c82631554001849302621d42053c1fd014d046e001901082130054006857e819722f44ba40038aaa000a008c11b022e30ca001c941002217242e58ea70006135475f856703621e7427884f90b2a08d405d838906fe04242f782111d022c8437d858f026a0bb4065410994062c1408482948197099c61140038b2a172424987c7052a04243bc8e1b164e172c065801109be362c2f582c1046a000c6de821303862a4c00683510fd2059c39b400380060852008c5c9092625040d480110f8e1de414a817f045607ec13741a9818a08943fc4013815633ea008c94109aa004c0d48021042e0044249856703621e740628215042209dc31f41a98042135400984930b92085c00881a905223fb4112847b0d4e2b9410a81bf007a1e4405987e88027085c00885c90b96124c00984f9044a2342137c59509bd09a613c84ce84cf047468e41a98b0603140d4426598ea2722118c51f1b5a39220f3c1270e96324a0bdc41b1dc100be31086270a7d0016330802f1f0a3b2c2d680050ba100be00f817b005d03b60768f9e83af07ec63d41af87be047a001c54d0005034e2b480e716c901b60bc81710ac1009658181af134e09944478025133e06640f9872d0db2) (q (ReplayFast.packedGroup 6 0x159c3ae8ed880a306c402881bd82361f320dcc1cf01ed06d63ff81b512a106de1788fc2836b1f946ac85c51aa106c62a9802100b506ae2a9805a806f092c126801715b100461738093006d000600080108353000412d406d800201b20cdc0010335007e00f8598829b00040a64175803e05d20d3c00103b9063e000818e834b00045d241a3803e0ba20d0c0011e99067600088da832b0004583418d803e277a0c4c01f106d061600f84d082ff000430d417d800226b2056c001015905b6000855082670004099416780020c720acc01f036d055e00f8c7482ab000412e414b8002072a0a3c0010fc10506000887e8257007c095413780022bc2098c01f0bdd04b600f879c8253000435d411d803e1e1a08cc01f0e99044e0008f408223007c2954101803e149a07bc001046903ce00081a281e3000444d40eb8002225206bc00111090356000887a8187000444340bd8002227205dc001114502e600088a0816f000445540b380022262057c00110f9029e000889281430004440409d8002229204dc0011151026600088ac812f00041ca4081800222ba03ec001114d01ee1838ee480d301a40dc4075842603aa034c00304110136026805b80020e5a026c86300b6298477c8913009a102c2178a6b144e063404c822905ba0d7458c404d9df2289c034804d14d501a6334805b0b1e3bf43d485ab075d016e00f805b084601d453585e90cca01a44348fb10b1e05b42e9838f040a096203ac05b00ea3be4034c069144d01d60268a2680b7289c02d807514d6238416d842b1eb6279203ac4290bd21c64034c2b114d1016e5328d9b00b629ac0348709122501a66ba80ed03d9016e3d78a64809b244c0c986550bf2238417786d70002090445a404780020e4a01cc00100422e9200ec01d0fa20cec2a4855700472ddc14d8d710881007600e8233009a40a42a98b69045e1ed413e8e531e1a0854237823f0415007607a8023050a000c2af822f09b21d4468c86c102d2154c119805d00f600743f040238fa208cc814837d009608bc4e5820d09b2008c0e0803b0abe05a42a9823300ba00e403d87e10356007654c853500fe007201cc2330f6a154c3aa83d303ee18ec2928ab90699008e19d87d0803b007432f86531301007622587270e5a35ec36c8199016a024c49f893308f224c200cc52308bd00360448ea48013007c305860f0782002405b4007803a00340534001803200e400380bd0172000405d804700460cf2023c0190072001c05e80b9000202ec0238bd500473f6c0118b770b0a07ba023c0010f91008e549812d08e5006e66f80c8803300e4003801b000202ec02d84c90032300c7ed833d17aa1cda00cc0690002006c02d80b3027200e40038019008e02ec10686e30d16008c39b8bd5072210dc189402380320004023837f00461bec06d405b8072001c00d8019008e02ec119807500b636f429b8639004a04a408c80ea80b701d401c800701763e2402d40758072001c05d8e2d00023f6c19e87c880d300e40038001017601a47ed833d17aa1f22034c039000e006c00080bb00d2083424d8dbd00ea02cc4024075858a0b2c6b884ce80d300e400380bb1806016e00c82150072001c00d80010176132471687c9067a23cc3f4403980720004028c5d316ed00e611680010466014427280390536227c2d88ab0807302f400080391b76006411980510fbe02e45c582bf176a05f40888831045a1904272804701761f245e2805b053a34e4135814080b71f241f28aa680a3000401c8dbb00f900e6000829b017202f41de80d7045a3fbc01c881714fa2d6c6804039877e006c023902d003202ec27f4033830a309200dc00116ee286c00d402386960d342338cce803300642488033041e000405d823313761f7c3e380d5113e05dc0b7817f1716000c7d082ca803300641168001042600cc02380bb04662ddc3e4807507aa08640a04019845a006c00082130066141402380bb0466300c4a48fdb16ee1f2400c8aa70b620f5410c8f171252056200dc29b000300042cd8001004600cc30e840b06fe006c0e0805100b6011c78b801f0ea200e419a84a7159e09d4214821c807308cc59580471532370c39086f7017600e4034836b0102170c0664069867e08b403480cd117a3a2c67c40399b861c8437b8609067e08b45b780690a85008e0288001017608cc2728b2b0ea2218c5ea813109660dbc30480970585006e13f82850002095c00f8051045a01f401c861d042a0004136823309ca000400d80470176008c5f480f308d500e6000823300a2139403c8047041e025c2878391077203dc736803917d20dbc18888130f6d00e611984e50002006c02d8047017600e425c8c4714cd01f6019821506fe361c01980bb101204744fb40518002097c080805080f314547bb4051a006000602d800100f202bc028822d11b2011c78b87b1118101e6000809b1302016c03c897100f901e603c809b026e20b204dc0af083a02840578ed70e4e1cfc39087130dee014432d80010176026c1bf89750a3e10cc284853912f21dac25d89671582027419e409b800201444b98509045a000405783e500b6011c78b8cd300a101e605780510002016c02381a50136260478b807912e60ca4290822d126501e602d80af0002014404d81a5130223243a88bcf0e421c4c20e83e7008e) (ReplayFast.packedGroup 6 0xfc156807e803b2ddc553803f1662020c0368ac100ee2874156801c80ef35c40018fa080db00fc15688ee8023384439186990332004407280f880bf017c06c4063897a14745bc404b811205ea022c2ad0049010e35c81f8806f00dc70d40098086166c21780091d223cec332845902de163c4e48e930525010e2178c870cca0084023871715da0e14226845900b205bc42d403b8076294c04c80fd0086242c0228da3136d011601d8a53013203f4021890b02ba2b045094043885603f401c803b14a6292c0cd87970e4e1cfc3d689b70e461cd420c8ac11eb6284c1108f58807700e4525809901fa00ec26c890b0ec626dc021813901fd010e07e865b0132284c424806a807700e40d884291f3900e604c80fd0076284c574890b02ba294c2f4819715d2242c01d8849007e284c04c8089031600e417180cf147a040c07381430d361a5c34a8045012a28cc1bd8a2900c606ba01cc03b1426048c485815f02c202640678a3d008628cc1bd8a2907be054c0708038808703f401d8a130246242c5968a530ca201cc213812101320d9c28f817d0c62101c19f8e991c6100ee07e803b14a604e42fa8099158226dc29080930f5a1d046d9821b03e20b2a01dc1390bea1da433284251a6a3a446e88dcd0a1e14542b880dd1b0e1864088859b034500de021803b00da3c4424d80bf041a022c001816906da00dc81887508087083401d80211396042409b80bf0086070402583bd050215c403b8253159e2e440c4407785020704106803b048e022a025c137007602fc021804b0afe09d45518750809705ac0b34043807636c42e9820d139200ec2bf804b017e04dc08489cb052a010c085807714ad06560ff836c831f112402d418d945626220b9c6271add014e012851f0ca2030c4648095031602240b940198032014a020c0190081014600c8050809b00640264185803206a2012c019004905fe00c81a682fb00640ce4169803206520b3c01902fd055e00c878482930064303414780322fca09ac019026904be00c8b2a8257006411c411d803228c205bc019016d02ce00c80b2820b00644844101803227fa07ec019149d03ee00c8a4881ef006450840f38032290a054c0191475011e00c8046812f0064528408b803203da02dc01900b5020e0028b7680bb006404b404382020a3a011c1bf03820744569401d93fa020a00cc043045e15242ab81691c360df419b833b00ba00742a9860908d6008c2af85c7028e1d4454c80cd159e1e3467c81e50032022a033cc6106ae319200ec01d06fa02a202bc0670185012622b8056803b361c317801d069a0424021401d8086361c590855501f6155c01d80fd003a05a408283ff01e60122082c5531a4d03f600e855301fa0abc67340fd8076154c788885f003a339a07dc5d30b2a2df2075c41b03b5036604880b4811b13240958970810713242b74053958203da020cbd5008e04140eb80f6807f03ac04188e3031600fc02089dd0112014c03c89e0810700fc1b3804101063be404b4083807e0d9c0208951010603ec046803f008227740758d990c62392c554833f01b21c3471840fb807e0d9c020842b01050236075804113ba00fc4ed8bcf0e4a1c2c1f380fb067e0d9c041812f01b2100a01fc9d516ee02341bd803f02ce276c20c804113ba142400d857501d6387c25d85d2811b274c02089dd011a131c4a2408d8082277400289e1011a1cfc284853a811b03ac4e980630082277400289e10ca21c9c68689db00822774075800513c214240748ef911c5010604680fd13aa0df402040fd81d6064404689db01fa27840f987271af6025408e80b481fb001407580fd023b01844a240fd811a276c4a88bcf0e4e35ec0758191140103661cc83a3078a275a020c04113a50236075838713a60e044ea81bb13ae01a4075838713a6018c0c8838113aa280434287130376275c2a4866b12a20a8c4e385bb03063a842ec88e3011a033c4ec408d882a3682041c0eb13ba27644ea89150dee1d0404188fd13c1020e07589d913ba275448a86f70e421a944ed86ff0d1e2cb400688e280f302545a1404193b601040758d0d0e4e35ec5b080eb012608bc4d5405380a600144a8405385662512020c6590ca6254401fc00513c1004620e8e110e461cd434c87210d921cb432982e31dda0aec09181490bba0af404186050aba03f40088045012200fa002c0410b1e001430b85e50bce014c0c2805a80a7163c64380058aa60012028cea9004900360c5800c809f070403c40138a66004a020c021040100e60c8808c805b00b42eb40378366055a00bc0950bb6071a004c0210356005c0048553159600dc77d85ad1f0900de00b85531596139200bc0370042386c01080090ba6005c10782ab0ba62f540298d8f1391002601c850f092e00240c681b1002e184c307845902de21344e440398aa62dec24b855303622b5c11e84f70042063c1048037074e011a01bc55301ed005e1098041002e093c238867f0aa600dc0be85d2806f01044e440178072036400b80410aa600dc0ec81d301fe2a52020c021036206f44f88051033e06940208e1b041e154c08e8ad716c60944590804f08ae06d2027c04f173a38b41588680823b06c40de81a513e2010408e85e51a0904760d2855303720472020c5671db20104237811c80a306c40de89f100a2))) (q (ReplayFast.packedGroup 6 0x1944284841f1bae1d0c39a8eed017a00c470d89f1008100c60048081083e00542848651001a00046eb87430e6a3bb405e874b0da21f4c09a8c3d185a011c211808b00fa075c367839918a1005e01680171df2028200bc02d001a00540048001002e1f4c09a8ef9001224342848dd7185a1d2c023868d06de279c0584017801a386c016800d002a002404580471df224342848bd5187e0dbc00b402d802a0034004901102ae003c5298039013229140148413121610c470d8c3a80531424074402787be28fa00bc20f13e227d40234015802a005c07980cf0152108c05b8001001a01340328009012e3be470d810507be053a00bc0b70002003402680650322005477c8105024a002404b8417016e02245f6869d0d0a1a1c16f87130d32007436781450b2a098200ac0b7001a386c000804d00ca03f48088157138100361bd8015025e005400680090002009c00b8009001a005401380010a1232443a580290176049c03e40298012003400a802700022484004800d002a009c00089ef0195009e5298073148a28cc32881e6802b0dec77c800d001200540138089016e020405d803f00f9009e082890d120200fc4824015801a01a477c802d002a00043e284570cd21c7c01080290116009c11287d70276136c10881310232060a013c021011619a438f8067006205e46db8227004e31740ef81e113ee1f4c30440278cd200240108037067a27dc3f484db004d00c6045819502b100a638f83ff069a0d2c01880a3011500563348009004215d41db85950052007422b801501ce2052016c0690cd200340108fb106f605c404580db018e35fc53f834d045601642e48109094900a6082890d1202121c4824027864e04ca006c0cf0019007e26d812d018a397a00bc09701021c4451a400d802e007c0828009012e02dc211837b023a003434386990f4a03dc2a08d871641007e00b81a10012000400f8081121a28fc030810317da1a146bd86f70846009c1bd8a34804f020404a8e31067e150450a82e30246015200fc01703420004045801f004e0dec05d40278142107c28486510a3e14f43a187351dda2b0405e401f8a121944030801f171e0dec480401f8112057403c837b1582282a00bc4271dee00ec007c2b30003005c00f897b004e00044bc81810051000600f897b004e067c03f8009130200040108017004a142401683e112ee10c41bd800f12ea356c2e08f8a805b009400f897b00122604284802700fe000401084311aa500a62df8b76804f007c4bd80091302014c000401f80fe00b40138981004a030c70887270e7e066400b8509003e25e42ed80c90b8614ea013c0251302009c22481b1002e14241f38cb6803f260400f88c9004a030c70887270e7e01ac3d68933158203d42e640278892005c0168981004e0f9c01280c31c221c9438581b1000200a42848d9512ee0c1c69b402d803e1364464402985f2009c00b83e701c2007c464802501863844393873f0e461cd437987210e261efc4c085090f5a24cc30f833f06ca02142b589790bb6390c2bc8161018200b40db40278892017200fc025018638443938d7b003e00344ba401f804e259c091802501863844391869910ae03843b18933027a00a44bc806b021a25c4392870b002e007c1a283471be2018c055836f009e000c0ad404f809e2b4c0e7883480c7162406f401f8002005c2df81f50c3e004c17c83070612013c1ec8107003e037c5694029804a000406187631266009c4b38e110e421c4c72a833f0e4e35ec392870b002e00344ba861f05f20c1c43b4027804a030c70887270e7e35ec39186990e4a1c2c00b86570f7e024c0138b21126625e40318125001a203c025885712ea024404781d700521df447a833f0732187c62482f910ed00a601485df0bc200bc25f86a301c619e2035c025018601ac4b3801912f202cc70887230d3202fc46481251e0902fe01280c300d6259c00c89790116066476f8b55130102ce0358967003225e40458411081e232476f898080d7009400b8657018601ac0618199004a01fc6e187230e6a3d6426c8980812707c400b80c3004a07ec49983e7012500064b9801707d2005c2df81572022000405f401781860644012807f01ae25ec05989810a12387c25d801712ce17740e285cd0abe033206bc02501662604061801712ce05744648ef9019902ce00280cc80d701ac464401781162b0400b8978807f00fc47e4017819a030c01280d712ea02cc4bd80091df2260400b88c88167009406b89750186025432d80b300962322059c0250186035c4ba851f0322033456280b281af030c0c880cd004a01fc06b897b1b861c9c39f80d911922b144c085090f5a387c00d8933097615d406ec7fb143903660618191004a01fc6e187230d320494407811710ad035e061802500fe064406680091df2260446481550ca214245808ce50df207ec11189f5067e0d9437a8e4480a70dec0298974817f386c61a40b38b1a2602049c3771f8501be0378092815f09fc664801c81270a0400e40838fe20a1400e404584821d2c3b38e3a807f049c3a5401d807e007402282ad0106024c59288c281270ac40498950803b0ab400e800912a5024e77c801c81070074089803f032602cc00480f11df202bc0a581e8803b00fc00e82ad01ad007600e808a80db0184407401d803a) (q (ReplayFast.packedGroup 6 0x4416e829f118900460058005099225c404581fb000e20b2007c07f0d3d0036002800d01aa009400081eb014d00360058ef90005002e1228000800f08fc82081770589000e003801d00020ac4066805b0006157a003c2a50001001600080050489000e19a808b000e01dc3ab800d00ba187c0058003015e36ec12a820d007a0014000883d0b7e003c2d88163006a0614052812d0ab207341d98f5b05da0044156808c8023344468e8d29124e31ba007c0010392034c3d7882c801b01dc3ab8003015e083441e80770042136c33481750a060dec08d80050002034c0248d26800f0cec001883d00ee002c26a84db000e0084009801f029a0cc2003c005000220f403b8021063e003400e86c5043e0854003817f03f6361c06381191cda21b41bd816314ba05dc202840b107e05444af8e7302922492006c83d00ee008413a821f042a04540bf8ddf1b0e39b4121837b000a00041dc840b0392034c739400b8006136c010800b010601bc045820d037e01dc41e8335001a00443348175001e140a008c83d00ba187c007c033043900367f58acf1f72043c103400b800601bc19a800b041a042c1de400b8006020a003c00701150026156800180620024007800d103e128c00a800b00220664095800109ae07cc3938d7b00be0f6c6c08a37104e021c013400d802a002402e800b0022066401884d702561144393873f1af61c84389800f000201841f28d81016a05840068399002e288c66682a113f500360068009030e016a00bce1507e60fc40b98096802b002c00881990062003c00680090002005400b8097103e16bc772806105f2063c3a983071469005e0cc81f30e4e35ec03083e507b62fb450080ef120223fc48185af00f5005600e82a900010046007800b00220f6c04e4011801a002c007801100fa0f9405c8031010200242d780b71dca0c1c0568c8301750046007800b00220f9405c4011802202840188081016e002c095800f001a0024284808b002a079c05d40158bb6005400e80b7015a07141ed82d5013a02f46af8ccd0f2207ec068401587b6027407a87911abd004601880810bb6002c20780b7025600340048129024a3874284877d0176006c19f808b0aea016c00985d2801f00c40058009000204ac00780151e2e151c22787250d2a006400b80f3120a291c415802302ca01840d6811f093e0074070813f01c60a8400889fb141a0b9401b8074804704ac0258904802f005c04b800b0256002400a8f17001e151c22787210e260414722833f036210dc0154017802e00040058015121a01b400cc081016e005e0058009002a003c2a381b1086e14246a94015801604ac004800f002a05b422587230e6a1c84389808100fa176c014800d036214247b88601011612ec2ba846b067e395406e80bc802b00a4007800b001206c40008fc30e421c9c3898d7b002a005c52384d7003206640958e55142a28742ec8eab02c20fd200ac00f0016135c014800b002a003c00480231f861c9c39f88fd0a1228b47b884bb036211ac0638215006e1c1a011c0010052002c7e187270e7e008c0cc812b1cf6005400780090362163428d85091f861c84389831f005a0214043846b067e031c72a80431a0d00b62848c8c8053003c005809701e6051c014833f001206c42354029801602dc0cc8ef50e4e35ec39087131c86058402840279dea1c8438985db06b20d8c1f78e430d6a01c43b640238982141c29d4019867e11aa007c00f0115005e0958097010226e45fd8fc2801f005c007800100c200640504017801e002c004800100c202b40408ac1017a177405b81c505aa03bc00e400f801604ac00680090362000400b800f03322f8c0458015004e00a404b811d1cc61c9439386951af602d40b2802d068e0d14154811f003a0384150879102020f0c7358023043d00a6005800f1f861c9c6bd80b10e7e06dc04880010012022c00a812b17c6021c18f81b106c614ec02e84c10051009e18f812b17c606c40828901121a3f0c0db8727012227ac39f80270a12127c2608087005300b41b7823b1a6d003e00b80810142022c0058ac1017a177405b850913d20b54007801c802f005c00cc081016e04f400587710032050200bc00b0256005a005c00b027a002407d809b005200c45268a77005d00c6002800c805f1944284841f008900a6004809b000201840068009000a293400580fb0136157c25d80288017002407d800d0362241c0768a4d005e03d42af87d3001500be0048aa6802b002402d400f801a00240d88595050600dc2fd400d801e00240568015001a000404c806100762914525865b01321a94206880f0e4239ec3c7890b0e2626dc0b08095146600b419f8e431caa294c76f8a12805b06c430f833713ed009e29d85090102203c4864017833203aa00ac00f01f900360048e1b109e055c8088863002a30d2004c009001a000400a806101710056000806500ad00260168015001a002400080170976131c05c818d032219442848b8f143e3be447f808917da368c0ae841f0d0e1a344d98a090de61cd43a581fb06ca14f419f8627074e2f743004017801a00540168009002e02e40c680291df223fa00bc00d002a002400b8031005203a45f6835f06ae1a143468e1b0e261d2c0178749148e108c0678027186500c600b802d001a005400480010102) (ReplayFast.packedGroup 1 0x4800300163be400680010326001401280071c7a1b5c008800f11b100460008193000e009403f809e800f022c0058001000a13244b881fb000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22664 : (runProg 6 (evenMask 217) (s22664,get4 s22664 0) p22664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h12 h28 h34 h38 h70 h76 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s22664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4448,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1057 86),(R Z5606 u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2342,Z6747,Z2342,Z2342⟩,Z3198⟩,⟨⟨(R Z244 u70 70),(R Z4757 u96 96),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5861,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u113 Z2540 113),(R Z7013 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3372⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z5140 u96 96),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1788 u33 33),Z6106,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2745 113),(R Z7389 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩,⟨⟨(R u79 Z752 79),(R (R Z5267 u84 84) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2064 104),(R Z6499 u94 94),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R Z2991 u42 42),(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4516 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1158 88),(R Z5711 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2371 u42 42),(R (R Z6834 u94 94) u108 108),(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z335 79),(R Z4849 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5987 u94 94),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u49 Z2597 49),(R Z7096 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3458⟩,⟨⟨Z618,Z5186,Z618,Z618⟩,⟨(R u34 Z1820 34),Z6170,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u63 Z2815 63),(R (R Z7725 u94 94) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3758⟩,⟨⟨(R u79 Z793 79),(R Z5308 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2108 u33 33) u42 42),Z6595,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,Z3018,Z4152⟩⟩,⟨⟨⟨Z88,Z4572,Z88,Z88⟩,⟨Z1264,(R Z5743 u96 96),Z1264,Z1264⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6890 u70 70) u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z411 1),(R Z5058 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1491,(R Z6032 u70 70),Z1491,Z1491⟩,⟨Z2660,(R Z7177 u94 94),Z2660,Z2660⟩,Z3542⟩,⟨⟨Z691,(R Z5222 u84 84),Z691,Z691⟩,⟨(R u38 Z1873 38),Z6219,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7808 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3826⟩,⟨⟨(R u86 Z908 86),Z5497,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2191,Z6663,Z2191,Z2191⟩,Z3085,(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4688,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1298,Z5780,Z1298,Z1298⟩,⟨(R u49 Z2518 49),(R Z6924 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3291 127)⟩,⟨⟨Z459,Z5103,Z459,Z459⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6072 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2695 u84 84),(R Z7267 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3637⟩,⟨⟨(R u15 Z732 15),(R Z5244 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6278,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,(R u113 Z2940 113),Z3874⟩,⟨⟨Z974,(R Z5541 u96 96),Z974,Z974⟩,⟨(R u12 Z2252 12),Z6704,(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u63 Z3138 63),Z4332⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4464,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1065,(R Z5653 u96 96),Z1065,Z1065⟩,⟨Z2347,Z6756,Z2347,Z2347⟩,Z3203⟩,⟨⟨(R u38 Z262 38),(R Z4776 u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u28 Z1343 28),Z5869,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z7026 u70 70),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3394⟩,⟨⟨(R u79 Z550 79),(R Z5145 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1797,(R Z6126 u94 94),Z1797,Z1797⟩,⟨(R u38 Z2767 38),Z7486,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3716⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z5276 u84 84),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u104 Z2074 104),(R Z6519 u94 94),(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z2998,Z4028⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4532 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,(R Z5715 u96 96),Z1167,Z1167⟩,⟨(R u106 Z2380 106),(R Z6851 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z344 79),(R Z4855 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z6000,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u113 Z2622 113),(R Z7126 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3488⟩,⟨⟨(R u79 Z645 79),Z5191,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1828,(R Z6190 u94 94),Z1828,Z1828⟩,⟨(R u127 Z2840 127),(R Z7729 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5312 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2115 106),Z6600,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3037 63),Z4172⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4584,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1273,(R Z5747 u96 96),Z1273,Z1273⟩,⟨Z2454,(R Z6899 u70 70),Z2454,Z2454⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5062 u84 84) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1496 u94 94),(R Z6039 u70 70),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2667,(R Z7216 u94 94),Z2667,Z2667⟩,Z3589⟩,⟨⟨Z695,(R Z5227 u84 84),Z695,Z695⟩,⟨Z1913,Z6230,Z1913,Z1913⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7812,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3830⟩,⟨⟨Z934,Z5519,Z934,Z934⟩,⟨Z2230,(R Z6678 u108 108),Z2230,Z2230⟩,Z3099,(R Z4230 u84 84)⟩⟩,⟨⟨⟨Z164,Z4700,Z164,Z164⟩,⟨(R u28 Z1302 28),Z5786,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u113 Z2527 113),(R (R Z6984 u70 70) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z484 u42 42),Z5110,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6084 u70 70) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,(R Z7284 u108 108),Z2700,Z2700⟩,Z3644⟩,⟨⟨(R u15 Z739 15),(R Z5248 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1999 u40 40),Z6290,(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u113 Z2952 113),Z3879⟩,⟨⟨(R u28 Z984 28),Z5560,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u12 Z2262 12),Z6712,(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R u127 Z3153 127),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4482,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1109 86),(R Z5660 u96 96),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2352,Z6762,Z2352,Z2352⟩,Z3217⟩,⟨⟨(R u15 Z305 15),(R Z4782 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1389 u92 92),(R Z5956 u70 70),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2568 113),(R Z7031 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3405⟩,⟨⟨(R u79 Z557 79),Z5153,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1808,Z6147,Z1808,Z1808⟩,⟨(R u86 Z2792 86),(R Z7701 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3729⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z5299 u84 84),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6570,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,Z3004,Z4040⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4540 u96 96),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u88 Z1218 88),(R Z5729 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2387 106),Z6861,(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4863,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z6018,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R u113 Z2633 113),Z7146,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3495⟩,⟨⟨(R u79 Z656 79),(R Z5210 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1838,Z6200,Z1838,Z1838⟩,⟨(R u127 Z2850 127),Z7775,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3767⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5443 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2168 106),Z6618,(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 Z3051 127),Z4180⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4638,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1286,(R Z5751 u96 96),Z1286,Z1286⟩,⟨(R Z2478 u40 40),(R Z6908 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z440 65),(R Z5068 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1504,(R Z6051 u70 70),Z1504,Z1504⟩,⟨Z2678,(R Z7244 u94 94),Z2678,Z2678⟩,Z3613⟩,⟨⟨(R Z719 u70 70),(R Z5233 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1922 u102 102),Z6242,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u88 Z2900 88),(R Z7843 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3847⟩,⟨⟨Z963,Z5531,Z963,Z963⟩,⟨(R Z2238 u108 108),(R Z6687 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3120 u92 92) u108 108),(R Z4240 u84 84)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4712,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1306,Z5826,Z1306,Z1306⟩,⟨(R u113 Z2531 113),(R (R Z6989 u70 70) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3318⟩,⟨⟨Z502,Z5123,Z502,Z502⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6092 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),Z7289,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3661⟩,⟨⟨(R u79 Z744 79),(R Z5257 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2006 104),Z6339,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u113 Z2958 113),Z3885⟩,⟨⟨Z1023,Z5581,Z1023,Z1023⟩,⟨Z2317,(R Z6723 u70 70),Z2317,Z2317⟩,(R u127 Z3164 127),(R Z4378 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1150 u24 24),Z5704,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u38 Z2362 38),Z6777,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u15 Z318 15),Z4823,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u28 Z1395 28),Z5964,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u113 Z2574 113),(R Z7042 u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3452⟩,⟨⟨(R u12 Z580 12),Z5166,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1814,Z6158,Z1814,Z1814⟩,⟨Z2806,(R Z7708 u94 94),Z2806,Z2806⟩,Z3739⟩,⟨⟨(R u15 Z767 15),(R Z5304 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,(R Z6584 u108 108),Z2083,Z2083⟩,Z3009,Z4138⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4548 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1236,(R Z5739 u96 96),Z1236,Z1236⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6877 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4879,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1452,Z6024,Z1452,Z1452⟩,⟨Z2645,(R Z7166 u108 108),Z2645,Z2645⟩,Z3517⟩,⟨⟨(R u79 Z660 79),(R Z5218 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1854,Z6212,Z1854,Z1854⟩,⟨(R Z2880 u40 40),(R Z7790 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3794⟩,⟨⟨(R Z887 u22 22),(R Z5463 u96 96),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6624,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,(R u127 Z3062 127),(R Z4198 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4676,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1290 28),Z5775,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2503 u108 108),(R Z6913 u70 70),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z449 65),(R Z5072 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1512,(R Z6066 u70 70),Z1512,Z1512⟩,⟨Z2685,Z7257,Z2685,Z2685⟩,Z3619⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5237 u84 84),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z6272,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨Z2912,Z7850,Z2912,Z2912⟩,Z3861⟩,⟨⟨(R Z967 u84 84),(R Z5537 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2248,Z6695,Z2248,Z2248⟩,Z3124,Z4318⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4732,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1324,Z5855,Z1324,Z1324⟩,⟨(R u113 Z2535 113),(R Z7008 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3325⟩,⟨⟨(R Z506 u76 76),Z5135,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1765,(R Z6100 u70 70),Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R Z7321 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3682⟩,⟨⟨(R u79 Z748 79),(R (R Z5263 u84 84) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,Z6414,Z2029,Z2029⟩,Z2976,Z3992⟩,⟨⟨Z1049,(R Z5598 u96 96),Z1049,Z1049⟩,⟨Z2327,(R Z6729 u70 70),Z2327,Z2327⟩,Z3177,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4456,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1058 86),(R Z5607 u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2343,Z6748,Z2343,Z2343⟩,Z3199⟩,⟨⟨Z249,Z4767,Z249,Z249⟩,⟨(R Z1338 u92 92),Z5863,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u49 Z2542 49),(R Z7014 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3375⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z5142 u96 96),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1789 u33 33),Z6110,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2750,Z7395,Z2750,Z2750⟩,Z3699⟩,⟨⟨(R u79 Z753 79),(R Z5273 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2065 104),(R Z6500 u94 94),(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z2992,Z4012⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4522 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1161 88),(R Z5712 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2375 106),(R Z6835 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z340 79),(R Z4851 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5994,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u49 Z2598 49),(R Z7120 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3460⟩,⟨⟨(R u15 Z621 15),Z5188,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u34 Z1821 34),Z6172,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u63 Z2826 63),(R (R Z7726 u94 94) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3759⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5309 u84 84),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u106 Z2110 106),Z6596,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3024 63),Z4158⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4574,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1265,(R Z5744 u96 96),Z1265,Z1265⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6892 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z414 1),(R Z5059 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1493,(R Z6035 u70 70),Z1493,Z1493⟩,⟨Z2664,(R Z7183 u108 108),Z2664,Z2664⟩,Z3553⟩,⟨⟨Z692,(R Z5223 u84 84),Z692,Z692⟩,⟨(R Z1897 u33 33),Z6222,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2886,(R Z7809 u108 108),Z2886,Z2886⟩,Z3827⟩,⟨⟨(R Z914 u84 84),Z5504,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2193,Z6667,Z2193,Z2193⟩,(R u28 Z3086 28),(R (R Z4212 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4692,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u28 Z1299 28),Z5782,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6929 u70 70),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u12 Z460 12),(R Z5104 u96 96),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6079 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2696 u84 84),Z7268,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3639⟩,⟨⟨(R u15 Z734 15),(R Z5245 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z6282,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,(R u113 Z2943 113),Z3875⟩,⟨⟨(R u28 Z978 28),Z5545,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2259,Z6706,Z2259,Z2259⟩,(R u63 Z3140 63),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4468,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1075,(R Z5655 u96 96),Z1075,Z1075⟩,⟨Z2348,(R Z6759 u108 108),Z2348,Z2348⟩,Z3208⟩,⟨⟨(R Z268 u22 22),(R Z4779 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1381,Z5870,Z1381,Z1381⟩,⟨(R u49 (R u34 Z2549 34) 49),(R (R Z7027 u70 70) u108 108),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3395⟩,⟨⟨(R u79 Z551 79),(R Z5146 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1798,(R Z6128 u94 94),Z1798,Z1798⟩,⟨Z2781,(R Z7587 u94 94),Z2781,Z2781⟩,Z3719⟩,⟨⟨(R u15 Z760 15),(R Z5288 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2075 104),(R Z6522 u94 94),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u106 Z3001 106),Z4032⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4533 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1181,(R Z5716 u96 96),Z1181,Z1181⟩,⟨(R u106 Z2381 106),Z6853,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z346 79),(R Z4856 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z6007,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u113 Z2623 113),(R Z7127 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3489⟩,⟨⟨(R u79 Z646 79),Z5192,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u34 Z1832 34),(R Z6192 u94 94),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u127 Z2846 127),(R Z7730 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3763⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5420 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2116 106),(R Z6611 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3045 127),Z4174⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4588,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1282,(R Z5748 u96 96),Z1282,Z1282⟩,⟨(R Z2475 u40 40),(R Z6900 u70 70),(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u127 Z3261 127)⟩,⟨⟨Z429,(R Z5063 u84 84),Z429,Z429⟩,⟨(R Z1497 u94 94),(R Z6040 u70 70),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2668,Z7226,Z2668,Z2668⟩,Z3591⟩,⟨⟨Z704,(R Z5230 u84 84),Z704,Z704⟩,⟨(R Z1918 u102 102),Z6231,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 Z2897 104),Z7813,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3831⟩,⟨⟨Z941,(R Z5521 u96 96),Z941,Z941⟩,⟨Z2235,(R Z6679 u108 108),Z2235,Z2235⟩,Z3108,(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4704,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u28 Z1303 28),Z5787,(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u113 Z2528 113),(R (R Z6986 u70 70) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3298 127)⟩,⟨⟨Z491,Z5111,Z491,Z491⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6087 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),(R Z7285 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3647⟩,⟨⟨(R u15 Z741 15),(R Z5254 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2001 u40 40),Z6291,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u113 Z2953 113),Z3880⟩,⟨⟨(R u28 Z985 28),Z5572,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2263 u42 42),(R Z6714 u70 70),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u127 Z3154 127),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4492,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5661 u96 96),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u38 Z2356 38),(R Z6768 u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3220⟩,⟨⟨(R u15 Z308 15),(R Z4783 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1390 u92 92),Z5960,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2569 113),(R Z7032 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3417⟩,⟨⟨(R Z562 u76 76),Z5154,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1809,(R Z6151 u108 108),Z1809,Z1809⟩,⟨(R u86 Z2794 86),(R Z7702 u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3733⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z5300 u84 84),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6572,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,(R u106 Z3005 106),Z4044⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4542 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5730 u96 96),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2390,(R Z6874 u108 108),Z2390,Z2390⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4864,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z6019,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u113 Z2634 113),Z7150,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3496⟩,⟨⟨(R u79 Z657 79),(R (R Z5211 u84 84) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1843 u40 40),Z6204,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u127 Z2852 127),(R Z7787 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3769⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5454 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2169 106),Z6619,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u127 Z3056 127),Z4182⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4640,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1287,(R Z5752 u96 96),Z1287,Z1287⟩,⟨(R Z2479 u40 40),(R Z6909 u70 70),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z441 65),(R Z5069 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1506,(R Z6052 u70 70),Z1506,Z1506⟩,⟨Z2679,(R Z7245 u94 94),Z2679,Z2679⟩,Z3615⟩,⟨⟨(R Z720 u94 94),(R Z5234 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1923,(R Z6250 u94 94),Z1923,Z1923⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7844 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3848⟩,⟨⟨(R Z964 u84 84),(R Z5532 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2240 u108 108),(R Z6688 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3121 u92 92) u108 108),(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4716,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1308,Z5828,Z1308,Z1308⟩,⟨(R u113 Z2532 113),(R (R Z6990 u70 70) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3320⟩,⟨⟨(R u106 Z503 106),Z5126,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6095 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),Z7290,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3672⟩,⟨⟨(R u79 Z745 79),(R (R Z5258 u84 84) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2007 104),Z6344,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z2961,Z3980⟩,⟨⟨Z1037,Z5583,Z1037,Z1037⟩,⟨Z2318,(R (R Z6726 u70 70) u108 108),Z2318,Z2318⟩,(R u127 Z3165 127),(R Z4380 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4502,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1153 u24 24),Z5706,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u38 Z2363 38),Z6791,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u15 Z320 15),Z4825,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5966,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u113 Z2576 113),(R Z7048 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3454⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5168,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1815,Z6163,Z1815,Z1815⟩,⟨(R u63 Z2808 63),(R Z7710 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3741⟩,⟨⟨(R u15 Z768 15),(R Z5305 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2104 u33 33) u42 42),Z6587,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,(R u106 Z3010 106),Z4140⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4552 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1247,(R Z5740 u96 96),Z1247,Z1247⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6878,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4890,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1470,Z6027,Z1470,Z1470⟩,⟨Z2647,Z7170,Z2647,Z2647⟩,Z3521⟩,⟨⟨Z669,(R Z5219 u84 84),Z669,Z669⟩,⟨(R u104 Z1863 104),(R Z6214 u108 108),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7792,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3797⟩,⟨⟨Z888,Z5486,Z888,Z888⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6627,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,(R u127 Z3063 127),(R Z4202 u84 84)⟩⟩,⟨⟨⟨Z139,Z4680,Z139,Z139⟩,⟨(R u28 Z1291 28),Z5776,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u49 Z2509 49),(R Z6914 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z450 65),Z5088,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1513,(R Z6067 u70 70),Z1513,Z1513⟩,⟨Z2687,(R Z7260 u108 108),Z2687,Z2687⟩,Z3620⟩,⟨⟨(R u15 Z728 15),(R Z5239 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1933 38),(R Z6274 u108 108),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2920 49),Z7851,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3866⟩,⟨⟨Z969,(R Z5538 u96 96),Z969,Z969⟩,⟨(R u12 Z2249 12),Z6696,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u63 Z3127 63),Z4320⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4751 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1334,Z5857,Z1334,Z1334⟩,⟨(R u113 Z2536 113),(R Z7010 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3326⟩,⟨⟨Z512,Z5136,Z512,Z512⟩,⟨Z1770,Z6102,Z1770,Z1770⟩,⟨(R u113 Z2739 113),(R Z7350 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3684⟩,⟨⟨(R u79 Z749 79),(R (R Z5264 u84 84) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2061 104),Z6438,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z2983,Z4000⟩,⟨⟨(R u86 Z1051 86),(R Z5603 u96 96),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2328,Z6731,Z2328,Z2328⟩,Z3195,(R Z4426 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4458,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1059 86),Z5639,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2344,(R Z6753 u94 94),Z2344,Z2344⟩,Z3200⟩,⟨⟨(R u38 Z251 38),(R Z4770 u84 84),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5864,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z7015 u70 70),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3392⟩,⟨⟨(R u15 Z524 15),(R Z5143 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1791 u33 33),Z6118,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2753,(R Z7412 u94 94),Z2753,Z2753⟩,Z3703⟩,⟨⟨(R u79 Z757 79),(R Z5274 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2066 104),(R Z6503 u94 94),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u106 Z2994 106),Z4018⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4524 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1162 88),(R Z5713 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2377,(R Z6836 u94 94),Z2377,Z2377⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z341 79),(R Z4853 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5995,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u49 Z2610 49),(R (R Z7123 u94 94) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3464⟩,⟨⟨(R u15 Z622 15),Z5189,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u34 Z1822 34),Z6182,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u127 Z2834 127),(R Z7727 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5310 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2112 106),Z6598,(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3025 63),Z4160⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4576,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1267,(R Z5745 u96 96),Z1267,Z1267⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6893 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u1 Z415 1),(R Z5060 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1494 u94 94),(R Z6036 u70 70),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2665,Z7185,Z2665,Z2665⟩,Z3559⟩,⟨⟨Z693,(R (R Z5224 u84 84) u96 96),Z693,Z693⟩,⟨Z1911,Z6223,Z1911,Z1911⟩,⟨(R u104 Z2888 104),(R Z7810 u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3828⟩,⟨⟨Z917,Z5509,Z917,Z917⟩,⟨Z2212,Z6668,Z2212,Z2212⟩,(R u28 Z3087 28),(R Z4216 u84 84)⟩⟩,⟨⟨⟨Z160,Z4694,Z160,Z160⟩,⟨(R u28 Z1300 28),Z5783,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u113 Z2525 113),(R Z6930 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u12 Z470 12),Z5105,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6080 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2698 u84 84),Z7270,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3641⟩,⟨⟨(R u15 Z735 15),(R Z5246 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6286,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,(R u113 Z2946 113),Z3877⟩,⟨⟨(R u28 Z979 28),Z5548,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u12 Z2260 12),Z6707,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u127 Z3151 127),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4470 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5658 u96 96),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u38 Z2350 38),Z6760,(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3211⟩,⟨⟨Z300,(R Z4780 u84 84),Z300,Z300⟩,⟨Z1382,(R Z5954 u70 70),Z1382,Z1382⟩,⟨(R u49 Z2550 49),(R (R Z7029 u70 70) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3397⟩,⟨⟨(R u79 Z555 79),(R Z5147 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1799,Z6135,Z1799,Z1799⟩,⟨(R u86 Z2783 86),Z7630,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3721⟩,⟨⟨(R u15 Z761 15),(R Z5289 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2076 104),(R Z6523 u94 94),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3002,Z4036⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4536 u96 96),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5727 u96 96),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2384,Z6854,Z2384,Z2384⟩,(R u63 Z3244 63)⟩,⟨⟨Z349,(R Z4857 u96 96),Z349,Z349⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z6011 u108 108),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u113 Z2624 113),Z7137,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3491⟩,⟨⟨(R u79 Z647 79),(R Z5208 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u34 Z1833 34),Z6198,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u127 Z2847 127),(R Z7731 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5430,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2125,Z6615,Z2125,Z2125⟩,(R u127 Z3049 127),Z4176⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4628,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1283,(R Z5749 u96 96),Z1283,Z1283⟩,⟨(R Z2476 u40 40),(R Z6901 u70 70),(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z434 65),(R Z5065 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1501,(R Z6043 u70 70),Z1501,Z1501⟩,⟨Z2670,(R Z7240 u94 94),Z2670,Z2670⟩,Z3595⟩,⟨⟨Z710,(R Z5231 u84 84),Z710,Z710⟩,⟨(R Z1919 u102 102),Z6232,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2898 88),Z7815,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3832⟩,⟨⟨Z960,Z5522,Z960,Z960⟩,⟨(R Z2236 u108 108),(R Z6683 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3118 u108 108),(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4708,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u28 Z1304 28),Z5823,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u113 Z2529 113),(R (R (R Z6987 u70 70) u94 94) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R Z3316 u96 96)⟩,⟨⟨(R u106 Z492 106),Z5114,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6088 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),Z7287,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3651⟩,⟨⟨(R u79 Z742 79),(R Z5255 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2002 u40 40),Z6314,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u113 Z2955 113),Z3881⟩,⟨⟨Z986,Z5573,Z986,Z986⟩,⟨Z2295,(R Z6715 u70 70),Z2295,Z2295⟩,(R u127 Z3162 127),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4494,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u86 (R Z1127 u70 70) 86) u94 94),(R Z5662 u96 96),(R (R u86 (R Z1127 u70 70) 86) u94 94),(R (R u86 (R Z1127 u70 70) 86) u94 94)⟩,⟨(R u38 Z2357 38),(R Z6774 u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3224⟩,⟨⟨(R u15 Z309 15),(R Z4815 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1392 u92 92),Z5962,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2571 113),(R Z7034 u70 70),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3434⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5155,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1812,(R Z6152 u108 108),Z1812,Z1812⟩,⟨(R u86 Z2797 86),(R Z7706 u94 94),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3735⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z5301 u84 84),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6580,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u106 Z3007 106),Z4048⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4544 u96 96),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5731 u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2393 106),(R Z6875 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4865,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u28 Z1416 28),Z6022,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u113 Z2635 113),Z7151,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3498⟩,⟨⟨(R u79 Z658 79),(R Z5214 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z1850 104),Z6210,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2855,(R Z7788 u108 108),Z2855,Z2855⟩,Z3773⟩,⟨⟨Z864,(R Z5460 u96 96),Z864,Z864⟩,⟨(R u106 Z2172 106),Z6620,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3057 127),Z4184⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4644,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1288,Z5763,Z1288,Z1288⟩,⟨(R u104 Z2494 104),(R Z6911 u70 70),(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z446 65),(R Z5070 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1507,(R (R Z6059 u70 70) u94 94),Z1507,Z1507⟩,⟨Z2681,(R Z7246 u94 94),Z2681,Z2681⟩,Z3617⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5235 u84 84),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z6258,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7845 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3849⟩,⟨⟨(R Z965 u84 84),(R Z5534 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2241,Z6690,Z2241,Z2241⟩,(R (R Z3122 u92 92) u108 108),(R Z4244 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4720,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1322,Z5853,Z1322,Z1322⟩,⟨(R u113 Z2533 113),(R Z7001 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3323⟩,⟨⟨(R u106 Z504 106),(R Z5127 u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6096 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),Z7291,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3675⟩,⟨⟨(R u79 Z746 79),(R (R Z5260 u84 84) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2009 104),Z6347,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z2965,(R Z3982 u84 84)⟩,⟨⟨(R Z1046 u22 22),(R Z5587 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2319,(R Z6727 u70 70),Z2319,Z2319⟩,(R u127 Z3166 127),Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4506,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1154 u24 24),Z5707,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2364,Z6816,Z2364,Z2364⟩,(R Z3228 u94 94)⟩,⟨⟨(R u79 Z328 79),(R Z4838 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 Z1399 28),Z5968,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R Z2593 u98 98),Z7052,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3455⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5179,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1817,Z6164,Z1817,Z1817⟩,⟨(R u63 Z2811 63),(R (R Z7723 u94 94) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3749⟩,⟨⟨(R u79 Z786 79),(R Z5306 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2105 u33 33) u42 42),Z6590,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,(R u106 Z3011 106),(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4560,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1259,(R Z5741 u96 96),Z1259,Z1259⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6879,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4892,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1471,Z6028,Z1471,Z1471⟩,⟨Z2652,Z7171,Z2652,Z2652⟩,Z3524⟩,⟨⟨Z671,(R Z5220 u84 84),Z671,Z671⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6215 u108 108),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7806,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3800⟩,⟨⟨(R Z889 u22 22),Z5487,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6655 u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,Z3068,(R Z4206 u84 84)⟩⟩,⟨⟨⟨Z141,Z4684,Z141,Z141⟩,⟨(R u28 Z1292 28),Z5777,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u49 Z2511 49),(R Z6915 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z452 65),(R Z5091 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1516,(R Z6068 u70 70),Z1516,Z1516⟩,⟨Z2690,Z7262,Z2690,Z2690⟩,Z3632⟩,⟨⟨(R u15 Z730 15),(R Z5242 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1934 38),(R Z6275 u108 108),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u49 Z2921 49),Z3868⟩,⟨⟨(R u28 Z972 28),(R Z5539 u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2250,Z6702,Z2250,Z2250⟩,(R u63 Z3128 63),(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4754,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1335 u92 92) u94 94),Z5858,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R u113 Z2537 113),(R (R Z7011 u70 70) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3327⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z5137,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R Z1786 u33 33),Z6103,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2743 113),(R Z7351 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3686⟩,⟨⟨(R u79 Z750 79),(R (R Z5265 u84 84) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2062 104),Z6444,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R Z2988 u42 42),Z4002⟩,⟨⟨(R u86 Z1052 86),(R Z5604 u96 96),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2329,(R Z6737 u94 94),Z2329,Z2329⟩,Z3196,(R Z4428 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4460,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1063,Z5643,Z1063,Z1063⟩,⟨Z2345,Z6755,Z2345,Z2345⟩,Z3201⟩,⟨⟨(R u38 Z260 38),(R (R Z4773 u84 84) u96 96),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1341,Z5865,Z1341,Z1341⟩,⟨(R u49 Z2545 49),(R Z7025 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3393⟩,⟨⟨(R u15 Z531 15),(R Z5144 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1796,Z6120,Z1796,Z1796⟩,⟨Z2764,(R Z7481 u108 108),Z2764,Z2764⟩,Z3706⟩,⟨⟨Z758,(R Z5275 u84 84),Z758,Z758⟩,⟨(R u104 Z2073 104),(R (R Z6515 u94 94) u108 108),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u106 Z2997 106),Z4020⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4529 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1165 88),(R Z5714 u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2378,(R Z6837 u94 94),Z2378,Z2378⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z343 79),(R Z4854 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 Z1407 28),Z5996,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u113 Z2621 113),(R Z7125 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3467⟩,⟨⟨(R u15 Z634 15),Z5190,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1826,Z6184,Z1826,Z1826⟩,⟨(R u127 Z2837 127),(R Z7728 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5311 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2113 106),Z6599,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3031 63),Z4168⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4580,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1268,(R Z5746 u96 96),Z1268,Z1268⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6895 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u1 Z424 1),(R Z5061 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1495 u94 94),(R Z6038 u70 70),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2666,Z7186,Z2666,Z2666⟩,Z3585⟩,⟨⟨Z694,(R Z5225 u84 84),Z694,Z694⟩,⟨Z1912,Z6228,Z1912,Z1912⟩,⟨(R u88 Z2889 88),(R Z7811 u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3829⟩,⟨⟨Z922,(R Z5510 u96 96),Z922,Z922⟩,⟨Z2214,(R Z6675 u108 108),Z2214,Z2214⟩,(R u28 Z3091 28),(R Z4224 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4696,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u28 Z1301 28),Z5784,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R u113 Z2526 113),(R (R Z6983 u70 70) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u12 Z471 12),Z5109,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6083 u70 70) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2699 u84 84),(R Z7283 u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3642⟩,⟨⟨(R u15 Z737 15),(R (R Z5247 u84 84) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1977,Z6288,Z1977,Z1977⟩,(R u113 Z2947 113),Z3878⟩,⟨⟨Z980,Z5550,Z980,Z980⟩,⟨(R u12 Z2261 12),Z6711,(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R u127 Z3152 127),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4472 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5659 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2351,Z6761,Z2351,Z2351⟩,Z3214⟩,⟨⟨(R u15 Z302 15),(R Z4781 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1388 u92 92),(R Z5955 u70 70),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R (R Z7030 u70 70) u108 108),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3399⟩,⟨⟨(R u79 Z556 79),Z5152,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1800,Z6139,Z1800,Z1800⟩,⟨(R u86 Z2788 86),(R Z7697 u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3725⟩,⟨⟨(R u15 Z762 15),(R Z5290 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z6532 u94 94),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,(R u106 Z3003 106),Z4038⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4538 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5728 u96 96),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2386 106),(R Z6858 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u63 Z3247 63)⟩,⟨⟨Z353,(R Z4858 u96 96),Z353,Z353⟩,⟨(R u28 Z1412 28),(R Z6012 u108 108),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u113 Z2632 113),Z7144,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3493⟩,⟨⟨(R u79 Z648 79),(R Z5209 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u34 Z1834 34),Z6199,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u127 Z2849 127),Z7774,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5432 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2135,Z6616,Z2135,Z2135⟩,(R u127 Z3050 127),Z4178⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4636,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1285,(R Z5750 u96 96),Z1285,Z1285⟩,⟨Z2477,(R (R Z6906 u70 70) u94 94),Z2477,Z2477⟩,Z3264⟩,⟨⟨(R u65 Z437 65),(R Z5067 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1503,(R Z6044 u70 70),Z1503,Z1503⟩,⟨Z2671,(R (R Z7243 u94 94) u108 108),Z2671,Z2671⟩,Z3596⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5232 u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1920 u102 102),Z6234,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 Z2899 104),Z7817,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3842⟩,⟨⟨Z961,Z5528,Z961,Z961⟩,⟨(R Z2237 u108 108),(R Z6684 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3119 u92 92),(R Z4237 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4710,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1305,Z5824,Z1305,Z1305⟩,⟨(R u113 Z2530 113),(R (R Z6988 u70 70) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3317⟩,⟨⟨(R u106 Z495 106),Z5115,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1630 u24 24),(R Z6091 u70 70),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),Z7288,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3654⟩,⟨⟨(R u79 Z743 79),(R Z5256 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2004 104),Z6338,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u113 Z2956 113),Z3882⟩,⟨⟨(R u28 Z990 28),Z5574,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2316,(R (R Z6720 u70 70) u94 94),Z2316,Z2316⟩,(R u127 Z3163 127),Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,Z5701,Z1129,Z1129⟩,⟨Z2358,Z6776,Z2358,Z2358⟩,(R Z3225 u94 94)⟩,⟨⟨(R u15 Z315 15),Z4822,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1393,Z5963,Z1393,Z1393⟩,⟨(R u113 Z2572 113),(R Z7036 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3451⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5156,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1813,Z6155,Z1813,Z1813⟩,⟨(R Z2800 u102 102),(R (R Z7707 u94 94) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3738⟩,⟨⟨(R u15 Z766 15),(R Z5303 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6583 u108 108),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,(R u106 Z3008 106),(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z4546 u96 96),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1235,(R Z5738 u96 96),Z1235,Z1235⟩,⟨(R Z2398 u102 102),(R Z6876 u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4877,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1447,Z6023,Z1447,Z1447⟩,⟨(R u113 Z2636 113),(R Z7165 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3501⟩,⟨⟨(R u79 Z659 79),(R Z5216 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z1851 104),Z6211,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2859,(R Z7789 u108 108),Z2859,Z2859⟩,Z3793⟩,⟨⟨(R Z886 u22 22),(R Z5462 u96 96),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u106 Z2181 106),Z6623,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3061 127),Z4188⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4648,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 Z1289 28),Z5774,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u104 Z2495 104),(R (R Z6912 u70 70) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z447 65),(R Z5071 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1510,(R (R Z6060 u70 70) u94 94),Z1510,Z1510⟩,⟨Z2684,(R Z7247 u94 94),Z2684,Z2684⟩,Z3618⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5236 u84 84) u96 96),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z6260,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7846 u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3854⟩,⟨⟨(R Z966 u84 84),(R Z5536 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2247,Z6691,Z2247,Z2247⟩,(R (R Z3123 u92 92) u108 108),(R Z4246 u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4724,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,Z5854,Z1323,Z1323⟩,⟨(R u113 Z2534 113),(R Z7007 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3324⟩,⟨⟨(R u106 Z505 106),Z5134,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),(R Z6099 u70 70),(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨(R u113 Z2733 113),(R Z7296 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3680⟩,⟨⟨(R u79 Z747 79),(R (R Z5262 u84 84) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2010 104),(R Z6408 u94 94),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z2972,(R Z3984 u84 84)⟩,⟨⟨(R Z1048 u22 22),Z5597,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2326,(R Z6728 u70 70),Z2326,Z2326⟩,Z3175,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4508,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1156 88),(R Z5709 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u38 Z2368 38),(R Z6830 u94 94),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u79 Z331 79),Z4848,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5978,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2594,Z7067,Z2594,Z2594⟩,Z3456⟩,⟨⟨(R u12 Z587 12),Z5183,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1818,Z6168,Z1818,Z1818⟩,⟨(R u63 Z2814 63),(R (R Z7724 u94 94) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3756⟩,⟨⟨(R u79 Z788 79),(R Z5307 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2107 u33 33) u42 42),Z6591,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,Z3013,(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z4568,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1262,(R Z5742 u96 96),Z1262,Z1262⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6881,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3255 127)⟩,⟨⟨Z406,Z4894,Z406,Z406⟩,⟨Z1490,(R Z6031 u70 70),Z1490,Z1490⟩,⟨Z2658,Z7172,Z2658,Z2658⟩,Z3536⟩,⟨⟨Z688,(R Z5221 u84 84),Z688,Z688⟩,⟨Z1871,(R Z6216 u108 108),Z1871,Z1871⟩,⟨(R (R Z2884 u24 24) u40 40),Z7807,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3823⟩,⟨⟨(R u86 Z907 86),Z5495,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6662,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,Z3071,(R (R Z4209 u84 84) u96 96)⟩⟩,⟨⟨⟨Z147,Z4685,Z147,Z147⟩,⟨Z1297,Z5779,Z1297,Z1297⟩,⟨(R u49 Z2514 49),(R (R Z6921 u70 70) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3274 63)⟩,⟨⟨Z455,Z5094,Z455,Z455⟩,⟨Z1519,(R Z6071 u70 70),Z1519,Z1519⟩,⟨Z2694,Z7266,Z2694,Z2694⟩,Z3633⟩,⟨⟨(R u15 Z731 15),(R Z5243 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z6276 u108 108),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,(R u49 Z2932 49),Z3873⟩,⟨⟨Z973,(R Z5540 u96 96),Z973,Z973⟩,⟨(R u12 Z2251 12),Z6703,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u63 Z3136 63),(R Z4328 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4756,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5860,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u113 Z2538 113),(R Z7012 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3352⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z5138 u96 96),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R Z1787 u33 33),Z6104,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2744 113),(R Z7352 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3688⟩,⟨⟨(R u79 Z751 79),(R (R Z5266 u84 84) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2063 104),(R Z6498 u94 94),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R Z2989 u42 42),(R Z4006 u96 96)⟩,⟨⟨(R u86 Z1053 86),(R Z5605 u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2330,Z6746,Z2330,Z2330⟩,Z3197,Z4432⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22664 ok22664)
