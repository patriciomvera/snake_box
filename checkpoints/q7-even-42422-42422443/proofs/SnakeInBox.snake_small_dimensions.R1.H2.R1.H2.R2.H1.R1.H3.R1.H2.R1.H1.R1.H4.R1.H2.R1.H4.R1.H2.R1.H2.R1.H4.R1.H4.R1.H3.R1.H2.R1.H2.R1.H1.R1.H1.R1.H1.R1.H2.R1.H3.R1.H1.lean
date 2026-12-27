import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32647 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 113262583201856) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512451469814947858) (lf 1098986069003329604) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7986913395) (lf 972892974139195428) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476885643) (lf 7084333429808762830864) (lf 11476885643) (lf 11476885643)) (node (lf 4362477615) (lf 1004393985495842824) (lf 4362477615) (lf 4362477615)) (node (lf 9076798002144061472918) (lf 1099005867393450088) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 8560136020396645777450) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 119857237147676) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 108858027065380) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 891794094777729044) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 129749620490288) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319067) (lf 8043645202929371578414) (lf 1319067) (lf 1319067)) (node (lf 14295801989) (lf 5369225264) (lf 14295801989) (lf 14295801989)) (node (lf 8255266859) (lf 828755793682972708) (lf 8255266859) (lf 8255266859)) (node (lf 3277107) (lf 7453376421863937851452) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160329) (lf 116562057658446) (lf 128105521160329) (lf 128105521160329)) (node (lf 51133264076883) (lf 945866978798223434) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315699) (lf 828753594659766310) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 102264245534736) (lf 5301985295) (lf 5301985295)) (node (lf 63225878437907) (lf 1044957718224109576) (lf 63225878437907) (lf 63225878437907)) (node (lf 15034163414) (lf 6936723444023752441864) (lf 15034163414) (lf 15034163414)) (node (lf 139105067245805) (lf 1062947375842476080) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5973155849) (lf 102265856147496) (lf 5973155849) (lf 5973155849)) (node (lf 68723839311931) (lf 129749620613156) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 891794094777827348) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 1099008059235991600) (lf 3211529) (lf 3211529))) (node (node (lf 270365) (lf 131953610063926) (lf 270365) (lf 270365)) (node (lf 1035945575865442438) (lf 1004421476105519154) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 139104396091627) (lf 108856349163556) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506497) (lf 9002983988851651575868) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 3162491) (lf 2617368583) (lf 2617368583)) (node (lf 128655344124075) (lf 131956025983066) (lf 128655344124075) (lf 128655344124075)) (node (lf 64327672045637) (lf 134155384815696) (lf 64327672045637) (lf 64327672045637)) (node (lf 974903) (lf 7453331373773036159014) (lf 974903) (lf 974903))) (node (node (lf 9731956873) (lf 9298113855443775946768) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407855638) (lf 882786897200971796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 846751500763267080) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056863) (lf 103359462211632) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 9298023796645367906344) (lf 14698111123) (lf 14698111123)) (node (lf 138551351550108) (lf 1062972118746890278) (lf 138551351550108) (lf 138551351550108)) (node (lf 7986815079) (lf 9002839851673342902292) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 891813887463702584) (lf 3490073) (lf 3490073))) (node (node (lf 1315106069458231300) (lf 1785946) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 1941701) (lf 1062972119954849848) (lf 1941701) (lf 1941701)) (node (lf 16175194319) (lf 972878680487821348) (lf 16175194319) (lf 16175194319)) (node (lf 3195211) (lf 9003074066341757288518) (lf 3195211) (lf 3195211)))) (node (node (node (lf 92918464454789) (lf 7822122127965194256400) (lf 92918464454789) (lf 92918464454789)) (node (lf 1351139265865924644) (lf 9298140914424935563348) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 1098997070630109332) (lf 1062968272133914712) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13872528069060052320312) (lf 93463857463338) (lf 13872528069060052320312) (lf 13872528069060052320312))) (node (node (lf 12013756563) (lf 102265050841116) (lf 12013756563) (lf 12013756563)) (node (lf 466999) (lf 1098959680724262932) (lf 466999) (lf 466999)) (node (lf 778327) (lf 8707709954294892953608) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 108857020432432) (lf 2023647) (lf 2023647))) (node (node (lf 10805813397) (lf 105564793733166) (lf 10805813397) (lf 10805813397)) (node (lf 96718788228421268019740704) (lf 122606955757610) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1908841) (lf 8707809040083765051412) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 945857082992246840) (lf 3211559) (lf 3211559))) (node (node (lf 127005875314855) (lf 138553095848026) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978770998018190) (lf 891820484734795844) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084186193) (lf 945863679390810148) (lf 70926084186193) (lf 70926084186193)) (node (lf 3424599) (lf 1099008059235991632) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (node (lf 57727649128485) (lf 123158187999296) (lf 57727649128485) (lf 57727649128485)) (node (lf 118211795902611) (lf 122608834707526) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896979) (lf 1062968266563715108) (lf 7986896979) (lf 7986896979))) (node (node (lf 1286283) (lf 100065222246416) (lf 1286283) (lf 1286283)) (node (lf 62126769446959) (lf 882780300131205128) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510288983) (lf 747672307484622856) (lf 6510288983) (lf 6510288983)) (node (lf 2072701) (lf 972870983906623530) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 8043708243428550230044) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393267) (lf 14965932068) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 972858889278357524) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 1044950569250865200) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826977) (lf 116559910174766) (lf 1826977) (lf 1826977)) (node (lf 56630687883271) (lf 122610042732592) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906726091) (lf 909820588183601188) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 8707755018878469062716) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468488) (lf 131955220676686) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995625029) (lf 111057050501194) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566565) (lf 972868784883105830) (lf 8389566565) (lf 8389566565))) (node (node (lf 13892722831) (lf 8265006115321614434320) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 105013292859412) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978131) (lf 8560036922513145774088) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224719037) (lf 891813885987192880) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330573028833030733832) (lf 116559507521576) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 4362575901) (lf 122606686961702) (lf 4362575901) (lf 4362575901)) (node (lf 7315693605) (lf 972858889278455828) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 97862709542962) (lf 3375377) (lf 3375377))) (node (node (lf 270353) (lf 116560715481146) (lf 270353) (lf 270353)) (node (lf 1486237360290619402) (lf 1062954527366152242) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16175177957) (lf 118753161773092) (lf 16175177957) (lf 16175177957)) (node (lf 3195205) (lf 9003074060844199149628) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 3288686629) (lf 138554572243056) (lf 3288686629) (lf 3288686629)) (node (lf 119311307530437) (lf 122609640112210) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 8560136018197622521894) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 9298167898639304491024) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669491) (lf 945860935041040404) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 74772159791112) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 1044938474622779440) (lf 909407) (lf 909407))) (node (node (lf 8043618171440365453450) (lf 123156577386536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 860288695306485802) (lf 516151) (lf 516151)) (node (lf 7449927719) (lf 9002857866071852417044) (lf 7449927719) (lf 7449927719)) (node (lf 3359007) (lf 7748542339243313807416) (lf 3359007) (lf 3359007))) (node (node (lf 56628540153895) (lf 116562057658446) (lf 56628540153895) (lf 56628540153895)) (node (lf 61028331806795) (lf 1004410481660166204) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911055) (lf 1098979471933243428) (lf 16040911055) (lf 16040911055)) (node (lf 3178833) (lf 9002983996548232970314) (lf 3178833) (lf 3178833)))) (node (node (node (lf 92368171745412) (lf 6420223621556246741008) (lf 92368171745412) (lf 92368171745412)) (node (lf 61026049777679) (lf 8855419057754612645974) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 1099000919121363032) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 1044928579018031146) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (node (lf 466985) (lf 122606955348004) (lf 466985) (lf 466985)) (node (lf 1827031) (lf 74772965359624) (lf 1827031) (lf 1827031)) (node (lf 1827007) (lf 1062958370958917680) (lf 1827007) (lf 1827007))) (node (node (lf 846764701413228692) (lf 117659421818926) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 869299194305118368) (lf 1062954526829281322) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132506789388457) (lf 1098959680724238356) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424553) (lf 8707836081472738623544) (lf 3424553) (lf 3424553))) (node (node (lf 1035923583082487942) (lf 7822257256844736544822) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62127843434513) (lf 945863680263340100) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991999184976) (lf 972886377069330468) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3440987) (lf 1062964968028864594) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 8043708263219759530048) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605361377491) (lf 108858027245638) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 1062977062656868388) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286277) (lf 113259361976336) (lf 1286277) (lf 1286277)) (node (lf 7583703081) (lf 1004411577682149384) (lf 7583703081) (lf 7583703081)) (node (lf 6510288981) (lf 846751500763168776) (lf 6510288981) (lf 6510288981)) (node (lf 68727329366109) (lf 8707908131370195288106) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 9298140883638609985564) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 118760074313764) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 747678905225494548) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 1044953867785797680) (lf 3195139) (lf 3195139))) (node (node (lf 1826971) (lf 8043735274921919152174) (lf 1826971) (lf 1826971)) (node (lf 1468229559387742214) (lf 127556167467056) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16846250187) (lf 93464662720548) (lf 16846250187) (lf 16846250187)) (node (lf 3440955) (lf 972880879511273532) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1220741) (lf 3309941) (lf 1220741) (lf 1220741)) (node (lf 3959808043) (lf 123159530176596) (lf 3959808043) (lf 3959808043)) (node (lf 46734814781461) (lf 1062960575552520266) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 1098969576328527910) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892706439) (lf 117657408552976) (lf 13892706439) (lf 13892706439)) (node (lf 102266796662930) (lf 860280997248581652) (lf 102266796662930) (lf 102266796662930)) (node (lf 104576584825608357357961242) (lf 7231889363602151653384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345131196) (lf 972878680487821360) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6107144219) (lf 131952670539816) (lf 6107144219) (lf 6107144219)) (node (lf 106115557187741) (lf 1004406082137194534) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906709733) (lf 1098959680723877908) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 8560136028093227171896) (lf 3490065) (lf 3490065))) (node (node (lf 6509830161) (lf 116561118134336) (lf 6509830161) (lf 6509830161)) (node (lf 14698537163) (lf 1004410481391730744) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 134148203610148) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 9002956971651933814852) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 7315218469) (lf 8855401038958056620110) (lf 7315218469) (lf 7315218469)) (node (lf 117112149942421) (lf 1062964968028889170) (lf 117112149942421) (lf 117112149942421)) (node (lf 8658002025) (lf 1062940778772955174) (lf 8658002025) (lf 8658002025))) (node (node (lf 5570256915) (lf 92369446043676) (lf 5570256915) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 81370236551188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 1044909887320358920) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 909834881834975280) (lf 2105583) (lf 2105583))) (node (node (lf 10478164982626875818004) (lf 8265069178910537269288) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1564855) (lf 1004411579963850794) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 9002893894868871446548) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 9002920936257845018680) (lf 3522847) (lf 3522847))) (node (node (lf 10847144912193109426215) (lf 138552290541646) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 100949364644900102929432590) (lf 122608163618876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 103359462211620) (lf 1974385) (lf 1974385)) (node (lf 3293521) (lf 1062964968028782672) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2885804043) (lf 92368640737296) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971431) (lf 122606687084582) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215052822) (lf 129749620613212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255266875) (lf 7969822195638356869162) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182981046450943836164) (lf 138548935098396) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12886417590) (lf 122607492284452) (lf 12886417590) (lf 12886417590)) (node (lf 70925010313297) (lf 9002983960264349253640) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658067553) (lf 111056849027120) (lf 8658067553) (lf 8658067553))) (node (node (lf 778273) (lf 7084369475098456277038) (lf 778273) (lf 778273)) (node (lf 1153027620231119008) (lf 105015708942384) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108541542568) (lf 828753594659684388) (lf 128108541542568) (lf 128108541542568)) (node (lf 3359023) (lf 8707908139066776682552) (lf 3359023) (lf 3359023))) (node (node (lf 26940786663461) (lf 123157516910646) (lf 26940786663461) (lf 26940786663461)) (node (lf 1513271052884099088) (lf 107764958068804) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 141303419347177) (lf 972888576092618788) (lf 141303419347177) (lf 141303419347177)) (node (lf 3244381) (lf 1098997064119582808) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 89464347826477860678582280) (lf 9298113881832055013440) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1089988771796639890) (lf 1062972120894373958) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16443662515) (lf 7305676356389798494246) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 138548129792016) (lf 3154255887) (lf 3154255887)) (node (lf 62126769446929) (lf 1004421473286946824) (lf 62126769446929) (lf 62126769446929)) (node (lf 123159866687700) (lf 1044909887320260616) (lf 123159866687700) (lf 123159866687700)) (node (lf 114852675792889672658419772) (lf 97861903990832) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5972959253) (lf 7084333443002902364200) (lf 5972959253) (lf 5972959253)) (node (lf 9224227824150619963546) (lf 14966030372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 133056612319460) (lf 801722100888240148) (lf 133056612319460) (lf 133056612319460)) (node (lf 3318163) (lf 129749620588592) (lf 3318163) (lf 3318163))) (node (node (lf 1564815) (lf 1490998) (lf 1564815) (lf 1564815)) (node (lf 126458200178887) (lf 134153237332016) (lf 126458200178887) (lf 126458200178887)) (node (lf 1941613) (lf 97859890708516) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 1098981670956695612) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 102816082649227) (lf 123159664394326) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076821) (lf 118753631862864) (lf 51133264076821) (lf 51133264076821)) (node (lf 134706416615636) (lf 828753597075750950) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 44533509398537) (lf 138548129792016) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089973376620322962) (lf 860285395295158292) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1126021967331868826) (lf 765686709618032648) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609204256956) (lf 1098979471933243440) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10537361547) (lf 105564391079976) (lf 10537361547) (lf 10537361547)) (node (lf 105565801365660) (lf 122606687223846) (lf 105565801365660) (lf 105565801365660)) (node (lf 15906676933) (lf 7748461254658811691028) (lf 15906676933) (lf 15906676933)) (node (lf 3293461) (lf 7453376419664914595896) (lf 3293461) (lf 3293461))) (node (node (lf 15100813469) (lf 138551351017536) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173398212746) (lf 1004418177973239864) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7449731119) (lf 891813885987192868) (lf 7449731119) (lf 7449731119)) (node (lf 3260743) (lf 8707773038774536716358) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 6198808649475800924176) (lf 1122313) (lf 1122313)) (node (lf 7315365937) (lf 9298140911126400680014) (lf 7315365937) (lf 7315365937)) (node (lf 134704738771093) (lf 118753631895640) (lf 134704738771093) (lf 134704738771093)) (node (lf 7047159865) (lf 846770192460939306) (lf 7047159865) (lf 7047159865))) (node (node (lf 12013707411) (lf 95667980976156) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1044957719029415956) (lf 1515577) (lf 1515577)) (node (lf 12839492372788973043740) (lf 8560117987306438590472) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056431) (lf 107758314094640) (lf 2056431) (lf 2056431))) (node (node (lf 10478164998020239958036) (lf 8855446054063609479208) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 96716463925156082222497824) (lf 972870984376451114) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16577781959) (lf 972858889278717972) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 1044936275599687736) (lf 3260709) (lf 3260709))) (node (node (lf 100617059377319) (lf 138552693194836) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532684431) (lf 1062952873400721468) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856913457) (lf 1044938474622779428) (lf 62129856913457) (lf 62129856913457)) (node (lf 3227987) (lf 1098997064119550032) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1269899) (lf 8264898028930557345808) (lf 1269899) (lf 1269899)) (node (lf 1071961176664260774) (lf 127556167467103) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 134155384815708) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 7453331375972059414570) (lf 16980599019) (lf 16980599019))) (node (node (lf 116558702747794) (lf 8265006121918684200988) (lf 116558702747794) (lf 116558702747794)) (node (lf 1531963) (lf 122608163455012) (lf 1531963) (lf 1531963)) (node (lf 140752589668568) (lf 81367081975828) (lf 140752589668568) (lf 140752589668568)) (node (lf 1056833) (lf 115454224498736) (lf 1056833) (lf 1056833))) (node (node (lf 188431) (lf 7822257252446690033710) (lf 188431) (lf 188431)) (node (lf 178127595151364) (lf 107758515421232) (lf 178127595151364) (lf 178127595151364)) (node (lf 7449976939) (lf 91265639432228) (lf 7449976939) (lf 7449976939)) (node (lf 3178801) (lf 7969876248729490063420) (lf 3178801) (lf 3178801))) (node (node (lf 31339370061863) (lf 113262180548666) (lf 31339370061863) (lf 31339370061863)) (node (lf 50033618231379) (lf 1044957722250641476) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541484) (lf 6174670884) (lf 140753663541484) (lf 140753663541484)) (lf 3408225))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 57727112241161) (lf 116561118134336) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512453668838203410) (lf 1099000917779185732) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 8255348851) (lf 115454895603748) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624500363) (lf 95667175669776) (lf 13624500363) (lf 13624500363)) (node (lf 3288719377) (lf 860280996443275272) (lf 3288719377) (lf 3288719377)) (node (lf 9076798001593970114710) (lf 1099008064269221996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 8707709972986590625834) (lf 16846250203) (lf 16846250203))) (node (node (lf 450583) (lf 123155772080156) (lf 450583) (lf 450583)) (node (lf 94905178124558541550600218) (lf 122608834625572) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 909808493555646484) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 134148203872304) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319063) (lf 8265006131814288850990) (lf 1319063) (lf 1319063)) (node (lf 125358554259588) (lf 6375997488) (lf 125358554259588) (lf 125358554259588)) (node (lf 7181262891) (lf 846770192460890148) (lf 7181262891) (lf 7181262891)) (node (lf 3309875) (lf 891816085681651772) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (node (lf 101166412513416) (lf 117661569302606) (lf 101166412513416) (lf 101166412513416)) (node (lf 48933972369477) (lf 1004418179181199434) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 846767993437683750) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 105562780467216) (lf 9731956875) (lf 9731956875)) (node (lf 1378164162030911539) (lf 1062954524547579912) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 15034163412) (lf 747672310303211528) (lf 15034163412) (lf 15034163412)) (node (lf 139105067245757) (lf 1098976173398310960) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330573028833030750228) (lf 105564391079976) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 4094124061) (lf 134148203995172) (lf 4094124061) (lf 4094124061)) (node (lf 7047258149) (lf 909808493555744788) (lf 7047258149) (lf 7047258149)) (node (lf 3227913) (lf 7969822200036403380274) (lf 3227913) (lf 3227913))) (node (node (lf 2214830097) (lf 138550679928886) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 105015306584114) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 111055640854564) (lf 16175177963) (lf 16175177963)) (node (lf 3522881) (lf 1062952873400959036) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 128654538793098) (lf 138553095848026) (lf 128654538793098) (lf 128654538793098)) (node (lf 51132995510293) (lf 1004421478253002834) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 846767994779959334) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715081) (lf 8855401004873196158992) (lf 10805715081) (lf 10805715081)) (node (lf 93696104730989123407757334) (lf 1004410478975811604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 882780298319101960) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 945859281344233520) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 113260972589096) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 1098969576328912934) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 7231970434992514236436) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 8707755016679445807160) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 1835104) (lf 1368103) (lf 1368103)) (node (lf 15839346884) (lf 1098979471933562936) (lf 15839346884) (lf 15839346884)) (node (lf 16175194287) (lf 101161244229668) (lf 16175194287) (lf 16175194287)) (node (lf 3244363) (lf 972888576092667978) (lf 3244363) (lf 3244363)))) (node (node (node (lf 756683911430455428) (lf 8043483056850111528976) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1351139265865973796) (lf 9298167936022699835476) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 9002984002601856041108) (lf 1062968266563772504) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872528067960540692536) (lf 945849385739485226) (lf 13872528067960540692536) (lf 13872528067960540692536))) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (node (lf 4362543145) (lf 1099000914557960212) (lf 4362543145) (lf 4362543145)) (node (lf 778319) (lf 8707754990291166740488) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 972886377069330480) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638229) (lf 1425454) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171361) (lf 1044940128319766570) (lf 106115557171361) (lf 106115557171361)) (node (lf 7584161833) (lf 9002956945263654748180) (lf 7584161833) (lf 7584161833)) (node (lf 3260711) (lf 9002956965054864048184) (lf 3260711) (lf 3260711))) (node (node (lf 100617059360903) (lf 131956428636256) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 1004411581708681284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722499121) (lf 107758314094628) (lf 62129722499121) (lf 62129722499121)) (node (lf 3473751) (lf 972892974407680082) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 155659) (lf 3260771) (lf 155659) (lf 155659)) (node (lf 31338833158153) (lf 131954281152576) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605361361107) (lf 945864779774967878) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986896947) (lf 1098997064119549988) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537279621) (lf 102264245534736) (lf 10537279621) (lf 10537279621)) (node (lf 62125695688721) (lf 1004410478170505224) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510288983) (lf 765686706262540296) (lf 6510288983) (lf 6510288983)) (node (lf 68727732084845) (lf 93464663031850) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159251) (lf 8265069172313467502620) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 115461539381284) (lf 103916399583387) (lf 103916399583387)) (node (lf 1594336947366314084) (lf 81370034765844) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 17248821441) (lf 1062964968028782640) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269911) (lf 123156980039726) (lf 1269911) (lf 1269911)) (node (lf 1468229559387799623) (lf 12818546736) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15906726059) (lf 93463857414180) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 8560199080687033729084) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122437) (lf 3539313) (lf 1122437) (lf 1122437)) (node (lf 1044936279962468488) (lf 138552290541646) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045651) (lf 122609103241290) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389566549) (lf 91265639514150) (lf 8389566549) (lf 8389566549))) (node (node (lf 11745222795) (lf 8855301925681393827856) (lf 11745222795) (lf 11745222795)) (node (lf 133603213631667) (lf 81370236092436) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278171) (lf 8707610875103090622472) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224653501) (lf 909828284765110320) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269787) (lf 117659019165736) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 1004400584578973734) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 81370034864148) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 7969939293626715226162) (lf 3408145) (lf 3408145))) (node (node (lf 532513) (lf 123157785346106) (lf 532513) (lf 532513)) (node (lf 1486246156383641610) (lf 1098976173398679602) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16980517101) (lf 6174408740) (lf 16980517101) (lf 16980517101)) (node (lf 3227973) (lf 972885277557784644) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 4094042155) (lf 8043735292514105196622) (lf 4094042155) (lf 4094042155)) (node (lf 134704738771155) (lf 1044950569250971730) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577781943) (lf 8707709970787567370278) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 6420223628153316507676) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 1004418175557320724) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 945830694041813000) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 1062952873400696880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286173) (lf 131952670539816) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 860290894329774122) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 7748515297854340235284) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 7969903268128231079992) (lf 3440927) (lf 3440927))) (node (node (lf 30239724199943) (lf 119860592590926) (lf 30239724199943) (lf 30239724199943)) (node (lf 61028331806791) (lf 891816085010505788) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911023) (lf 882808885621522468) (lf 16040911023) (lf 16040911023)) (node (lf 3211601) (lf 9003074068540780544074) (lf 3211601) (lf 3211601)))) (node (node (node (lf 92368641532038) (lf 92368640737296) (lf 92368641532038) (lf 92368641532038)) (node (lf 91277957943850287122169870) (lf 9298167937122211463254) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106587207) (lf 127556167467100) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 1062942977795948586) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946329107) (lf 119857237147676) (lf 1946329107) (lf 1946329107)) (node (lf 106115288719529) (lf 12818186276) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827023) (lf 1044909887320621064) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 1098987168514752560) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 123156980039726) (lf 270363) (lf 270363)) (node (lf 1153027620231151800) (lf 1099000916034355242) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957033582820) (lf 9003074038853966594068) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375405) (lf 9002983986652628320312) (lf 3375405) (lf 3375405))) (node (node (lf 1035927981128999046) (lf 105565330604086) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62128917192721) (lf 1004418178778546244) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991999184944) (lf 108857825738788) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3539291) (lf 1098993765584699474) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 57728186064937) (lf 8265069192104676802624) (lf 57728186064937) (lf 57728186064937)) (node (lf 120410953375891) (lf 122608834805830) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 1099008059235991588) (lf 16577896691) (lf 16577896691))) (node (node (lf 85771571773572) (lf 116557896908816) (lf 85771571773572) (lf 85771571773572)) (node (lf 4362477585) (lf 909832137216704520) (lf 4362477585) (lf 4362477585)) (node (lf 729173) (lf 74772159692808) (lf 729173) (lf 729173)) (node (lf 68727329366077) (lf 828760191729549360) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 8855446047466539712540) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 118753631862820) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 6789149498030877360148) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 1062968266563715120) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 8265096203806836424750) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 127550328922160) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 1044928579017981988) (lf 16846250155) (lf 16846250155)) (node (lf 3506491) (lf 103360267681852) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1613957) (lf 3342709) (lf 1613957) (lf 1613957)) (node (lf 3154468875) (lf 131955623329876) (lf 3154468875) (lf 3154468875)) (node (lf 64327135158293) (lf 1062960569982378058) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980628) (lf 7453313359374526644262) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13892968591) (lf 119856431841296) (lf 13892968591) (lf 13892968591)) (node (lf 133053390700723) (lf 105013292957716) (lf 133053390700723) (lf 133053390700723)) (node (lf 120410684874907) (lf 7305676339897124077576) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975676) (lf 101161244229680) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3959644179) (lf 138549740404776) (lf 3959644179) (lf 3959644179)) (node (lf 139101174472891) (lf 1004410480183771174) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443580645) (lf 7305739396888977145876) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 8707709980683172020280) (lf 3522833) (lf 3522833))) (node (node (lf 6510092321) (lf 119859653066816) (lf 6510092321) (lf 6510092321)) (node (lf 15772278987) (lf 1004411580903374904) (lf 15772278987) (lf 15772278987)) (node (lf 7584211023) (lf 828760191729549348) (lf 7584211023) (lf 7584211023)) (node (lf 3162439) (lf 972885277826285636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (node (lf 7315365931) (lf 9298122896727891165262) (lf 7315365931) (lf 7315365931)) (node (lf 134704470319253) (lf 1062972121699680338) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852597337) (lf 1062940778773053478) (lf 7852597337) (lf 7852597337))) (node (node (lf 5570453523) (lf 8855193845887406506012) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 122605479362580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492374438441861204) (lf 1062924286098276360) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105567) (lf 107757508788272) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280084) (lf 8855364989270316662824) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 1004413778987139114) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 7969885233938512265236) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 945857082321141816) (lf 3178789) (lf 3178789))) (node (node (lf 10847144907794660253702) (lf 119860995244116) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 131405532717255) (lf 972882535489667132) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 945859281344233508) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342673) (lf 118753430536272) (lf 3342673) (lf 3342673)))) (node (node (node (lf 5033385995) (lf 7600815242275805528080) (lf 5033385995) (lf 5033385995)) (node (lf 131403384971407) (lf 107764958093380) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748167) (lf 129757338239068) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 8707691958588081111082) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525670547) (lf 102265050841116) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416630952) (lf 105015708942372) (lf 12416630952) (lf 12416630952)) (node (lf 106390194929471084095537184) (lf 8707908112678497615880) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067521) (lf 1044946171204288560) (lf 8658067521) (lf 8658067521))) (node (node (lf 221207) (lf 100067235512366) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 101161445556272) (lf 1613893) (lf 1613893)) (node (lf 131957033582760) (lf 846767993437601828) (lf 131957033582760) (lf 131957033582760)) (node (lf 3408175) (lf 9003074058645175894072) (lf 3408175) (lf 3408175))) (node (node (lf 31338833174565) (lf 131953610063926) (lf 31338833174565) (lf 31338833174565)) (node (lf 12396716473473078771728) (lf 107758515617860) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1153054011731837160) (lf 1062960569982205988) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3277149) (lf 8707908156658962727000) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 80273610948740) (lf 3195245) (lf 80273610948740) (lf 80273610948740)) (node (lf 101716168335497) (lf 8855401031261475225664) (lf 101716168335497) (lf 101716168335497)) (node (lf 1089990970819895442) (lf 1098987168514957382) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16577880275) (lf 7453250308979743342630) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 7084369458605781860368) (lf 5301739535) (lf 5301739535)) (node (lf 91882494649641645491159056) (lf 74773166784520) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123159866687700) (lf 1062924286098178056) (lf 123159866687700) (lf 123159866687700)) (node (lf 114852675792889672658288700) (lf 972875381952888880) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3825377289) (lf 95668786282536) (lf 3825377289) (lf 3825377289)) (node (lf 9224227823600260169882) (lf 127550328922148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 828743699055116308) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 134148203970608) (lf 3326211) (lf 3326211))) (node (node (lf 1826959) (lf 116560447045686) (lf 1826959) (lf 1826959)) (node (lf 117661570228358) (lf 134148203995184) (lf 117661570228358) (lf 117661570228358)) (node (lf 8389501035) (lf 101158828245028) (lf 8389501035) (lf 8389501035)) (node (lf 3408193) (lf 8707809062073997606972) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 129205167055019) (lf 131955757547606) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327403610181) (lf 122610042732624) (lf 64327403610181) (lf 64327403610181)) (node (lf 138554908639444) (lf 8560118003799113007142) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 10035244966473436872712) (lf 8855364976076177129488) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1499191) (lf 860288693830090772) (lf 1499191) (lf 1499191)) (node (lf 1126021967331803290) (lf 8707628889501600137224) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056891) (lf 882808885621522480) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 7600923341861002149928) (lf 12550643867) (lf 12550643867)) (node (lf 138551351550138) (lf 1004418176765280294) (lf 138551351550138) (lf 138551351550138)) (node (lf 16443547845) (lf 7969822183543728963604) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 891813886658396216) (lf 3326229) (lf 3326229))) (node (node (lf 12953329809) (lf 1687630) (lf 12953329809) (lf 12953329809)) (node (lf 15906463941) (lf 972882535221231672) (lf 15906463941) (lf 15906463941)) (node (lf 110620845065368920025317422) (lf 909828284765110308) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3293511) (lf 8707836089169320017990) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2751602697) (lf 6420169578360718196752) (lf 2751602697) (lf 2751602697)) (node (lf 7315365925) (lf 9298239990318203011150) (lf 7315365925) (lf 7315365925)) (node (lf 134704470204565) (lf 122610042765400) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528069060857757752) (lf 882798990016774186) (lf 13872528069060857757752) (lf 13872528069060857757752))) (node (node (lf 14161191059) (lf 7822203199355556839452) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 1062954525352886292) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 7231970428395444469768) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 1044942872669356080) (lf 2056415) (lf 2056415))) (node (node (lf 10537361557) (lf 9298239969427482083368) (lf 10537361557) (lf 10537361557)) (node (lf 96718788228421268288241712) (lf 1004421475568648234) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781927) (lf 1062930883168305172) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 1062950674377605176) (lf 3309861) (lf 3309861))) (node (node (lf 96218610196615) (lf 119861129461846) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071978770998051014) (lf 1062954528037240892) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856716849) (lf 1062952873400696868) (lf 62129856716849) (lf 62129856716849)) (node (lf 3277139) (lf 127550328897616) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1400971) (lf 8855193839290336739344) (lf 1400971) (lf 1400971)) (node (lf 1071961176664260750) (lf 666607518017028104) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571270) (lf 1062977062656868447) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599003) (lf 846770193803214890) (lf 16980599003) (lf 16980599003))) (node (node (lf 116558232961156) (lf 113260167282716) (lf 116558232961156) (lf 116558232961156)) (node (lf 33539064487979) (lf 107764957872164) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709958062240) (lf 828743699055018004) (lf 123709958062240) (lf 123709958062240)) (node (lf 8657969249) (lf 118753162035248) (lf 8657969249) (lf 8657969249))) (node (node (lf 778263) (lf 105564793733166) (lf 778263) (lf 778263)) (node (lf 1459221260487139332) (lf 122608834625584) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7315742795) (lf 1044926379994693668) (lf 7315742795) (lf 7315742795)) (node (lf 3326257) (lf 8560172059089269456956) (lf 3326257) (lf 3326257))) (node (node (lf 26940786663433) (lf 116560715481146) (lf 26940786663433) (lf 26940786663433)) (node (lf 63228026216531) (lf 1062957277017636932) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541480) (lf 127550328799268) (lf 140753663541480) (lf 140753663541480)) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (node (lf 31339370061861) (lf 117660629778496) (lf 31339370061861) (lf 31339370061861)) (node (lf 120410953392339) (lf 909835982755938374) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679251) (lf 1098993765584617508) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279627) (lf 7895990169053459496976) (lf 10537279627) (lf 10537279627)) (node (lf 7583703087) (lf 74771018940424) (lf 7583703087) (lf 7583703087)) (node (lf 1777753) (lf 1099008059235991647) (lf 1777753) (lf 1777753)) (node (lf 16846250171) (lf 8707755008982864412714) (lf 16846250171) (lf 16846250171))) (node (node (lf 712727) (lf 131951865233436) (lf 712727) (lf 712727)) (node (lf 103916399648939) (lf 111057050353700) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 81369229459476) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 972892974139195440) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319055) (lf 8855301942174068244526) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 14965932080) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 882798990016725028) (lf 16040960235) (lf 16040960235)) (node (lf 3326259) (lf 891816086486958140) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 127555698237606) (lf 119860592590926) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327403610195) (lf 972888576562495562) (lf 64327403610195) (lf 64327403610195)) (node (lf 9224480056519836713138) (lf 891803990382477350) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 7600923328666862616592) (lf 9731956871) (lf 9731956871)) (node (lf 1378164161762451474) (lf 1062924286098661384) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1794139) (lf 7969741112153366380552) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 846777889042399280) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10330573028832359645192) (lf 1376296) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 8389107771) (lf 134155384815652) (lf 8389107771) (lf 8389107771)) (node (lf 7852630117) (lf 81369229557780) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 8707709977384637136946) (lf 3293449) (lf 3293449))) (node (node (lf 4362346525) (lf 105565599039546) (lf 4362346525) (lf 4362346525)) (node (lf 58829979639883) (lf 122607492628530) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484331) (lf 5369102372) (lf 16980484331) (lf 16980484331)) (node (lf 3547567) (lf 8707908141265799938108) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 128655344099466) (lf 131956428636256) (lf 128655344099466) (lf 128655344099466)) (node (lf 64327672045589) (lf 115461539463250) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 7748479278952925855782) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970662170760) (lf 8265123208911926280208) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717107957927) (lf 1004411578487455764) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 891787497708060680) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007711) (lf 972880879511109680) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 117659019165736) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 1099000915765919782) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 7969840197942238478356) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 9002902921859335503928) (lf 3490077) (lf 3490077))) (node (node (lf 30239724216359) (lf 1966192) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 1099000916973879352) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 1044936275599491108) (lf 16040943823) (lf 16040943823)) (node (lf 3260747) (lf 8707809069770579001418) (lf 3260747) (lf 3260747)))) (node (node (node (lf 79174032212100) (lf 8264843985735028801552) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 9298239993616737894484) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 1062972122102333528) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 972870983906361386) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 1277980) (lf 14161436819) (lf 14161436819)) (node (lf 4362543145) (lf 122606686879780) (lf 4362543145) (lf 4362543145)) (node (lf 1843423) (lf 8707773004689676255240) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 108857825738800) (lf 1958111) (lf 1958111))) (node (node (lf 12684894365) (lf 113261375242286) (lf 12684894365) (lf 12684894365)) (node (lf 141300197728441) (lf 1044928579018416170) (lf 141300197728441) (lf 141300197728441)) (node (lf 13282160193960349040680) (lf 8707836061681529323540) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309863) (lf 972878680756518968) (lf 3309863) (lf 3309863))) (node (node (lf 819750800968704134) (lf 138553498501216) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 62128917192783) (lf 909834883244310596) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084153425) (lf 1062957271447273508) (lf 70926084153425) (lf 70926084153425)) (node (lf 3490135) (lf 8707836095766389784658) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1161938600137375748) (lf 3309923) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57728185999397) (lf 138551351017536) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410819158163) (lf 1004418178912763974) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255332435) (lf 129749620588580) (lf 8255332435) (lf 8255332435))) (node (node (lf 1187973) (lf 105562780467216) (lf 1187973) (lf 1187973)) (node (lf 4362477609) (lf 891817738707189768) (lf 4362477609) (lf 4362477609)) (node (lf 729175) (lf 74770012209160) (lf 729175) (lf 729175)) (node (lf 70926889558125) (lf 1062942977796210730) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642899) (lf 9298113862040845713436) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393259) (lf 115455096930340) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 1062930883167944724) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 1098993765584617520) (lf 3162371) (lf 3162371))) (node (node (lf 1269903) (lf 131953073193006) (lf 1269903) (lf 1269903)) (node (lf 1468220762757849094) (lf 6376095792) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040943819) (lf 945849385739436068) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 8707773033276978577468) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3178869) (lf 10000343173) (lf 10000343173)) (node (lf 127555698237576) (lf 117661971955796) (lf 127555698237576) (lf 127555698237576)) (node (lf 51132995624981) (lf 1044946171204460618) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936101522781798484) (lf 1044926379994775590) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706443) (lf 113259361976336) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 122605478903828) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978123) (lf 765686706665242632) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664527037) (lf 101160438923312) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1946378259) (lf 119858042454056) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311901) (lf 860288695038050342) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564517) (lf 1044916484390125588) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 7969840217733447778360) (lf 3440913) (lf 3440913))) (node (node (lf 794657) (lf 131953878499386) (lf 794657) (lf 794657)) (node (lf 1486246157188947978) (lf 860290895269298232) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16980484325) (lf 127550328537124) (lf 16980484325) (lf 16980484325)) (node (lf 3260741) (lf 7969939303522319876164) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 7315267627) (lf 9298113889528636407886) (lf 7315267627) (lf 7315267627)) (node (lf 119311307530389) (lf 1044957723190165586) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 8707755006783841157158) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 92369446043676) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 1004421474092253204) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 972852292208689160) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 1098981670956531760) (lf 2105595) (lf 2105595))) (node (node (lf 51129237069845) (lf 138549740404776) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581247) (lf 1004406082405629994) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 7969876226739257507860) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 909828285973217336) (lf 3473695) (lf 3473695))) (node (node (lf 56628540203047) (lf 123159127523406) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523106831) (lf 1004411581171810364) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 891816085010481188) (lf 16040714415) (lf 16040714415)) (node (lf 3244369) (lf 972892974139195472) (lf 3244369) (lf 3244369)))) (node (node (node (lf 92368641532036) (lf 6862945479326081286160) (lf 92368641532036) (lf 92368641532036)) (node (lf 91277957943849737030778894) (lf 8855446081551400173658) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 65426781003847) (lf 127550328922204) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 1098971775351783466) (lf 8389615675) (lf 8389615675))) (node (node (lf 5704425491) (lf 123155772080156) (lf 5704425491) (lf 5704425491)) (node (lf 105565532897448) (lf 6375735332) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843297) (lf 1062924286098538504) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 111056043720752) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 131953073193006) (lf 270359) (lf 270359)) (node (lf 9445602264933595545760) (lf 105015306240048) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1080992019110461608) (lf 765703198936973348) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440941) (lf 1062950674377703480) (lf 3440941) (lf 3440941))) (node (node (lf 1035927981531652230) (lf 7600923349557583544374) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1513271053890756686) (lf 972885278027612228) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111225898279995991998988336) (lf 1062958370958917668) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3178845) (lf 9003074072938827055186) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 8855365002464456196160) (lf 57727649128457) (lf 57727649128457)) (node (lf 1089990970954121427) (lf 1044957722384859206) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16846332147) (lf 765703199339659302) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 119856431841296) (lf 1171471) (lf 1171471)) (node (lf 7583834161) (lf 909801897895477256) (lf 7583834161) (lf 7583834161)) (node (lf 794713) (lf 972852292208590856) (lf 794713) (lf 794713)) (node (lf 68727329235005) (lf 846774590507466800) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1543675913) (lf 9298167905236374257692) (lf 1543675913) (lf 1543675913)) (node (lf 9224227824150620029098) (lf 122610042732580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 7969759133148945661972) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 1098997064119550000) (lf 3285391) (lf 3285391))) (node (node (lf 1564823) (lf 8855401021365870575662) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 129755190755376) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 1062942977795899428) (lf 15772246187) (lf 15772246187)) (node (lf 3522875) (lf 1044938474622943292) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 3959775243) (lf 138552693194836) (lf 3959775243) (lf 3959775243)) (node (lf 51133264076869) (lf 1098989367538212938) (lf 51133264076869) (lf 51133264076869)) (node (lf 138554908754148) (lf 828753596270444582) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7600842263877932630150) (lf 123154966773776) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133053122240658) (lf 81370236190740) (lf 133053122240658) (lf 133053122240658)) (node (lf 1126021967331868874) (lf 7453250292487068925960) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606910140) (lf 1044936275599491120) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6107389979) (lf 100066832859176) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021021) (lf 1004411579695415334) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638241477) (lf 7453313349478921994260) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 9002857885863061717048) (lf 3178773) (lf 3178773))) (node (node (lf 10805813393) (lf 123158187999296) (lf 10805813393) (lf 10805813393)) (node (lf 14698504331) (lf 909828284765167672) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 846777889042399268) (lf 7584210991) (lf 7584210991)) (node (lf 3211591) (lf 9002983993249698086980) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 4094042149) (lf 8265123242996786741326) (lf 4094042149) (lf 4094042149)) (node (lf 134704738771141) (lf 1098993770618060882) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852597305) (lf 8707908129171172032550) (lf 7852597305) (lf 7852597305))) (node (node (lf 10134659219) (lf 9297915703657241051164) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1044940126843371540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839366271999406669852) (lf 1098953083654111240) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105535) (lf 945863679390810160) (lf 2105535) (lf 2105535))) (node (node (lf 10478164998020239958042) (lf 8855392010868080934952) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1581121) (lf 1004418177033715754) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 8707754996888236507156) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 972878680488017976) (lf 3195173) (lf 3195173))) (node (node (lf 10847144912192706764806) (lf 123159530176596) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 113813078204559) (lf 105015977672764) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946257) (lf 972880879511109668) (lf 62129856946257) (lf 62129856946257)) (node (lf 3162451) (lf 1044953867785797712) (lf 3162451) (lf 3162451)))) (node (node (node (lf 5033517067) (lf 7822176171160722800656) (lf 5033517067) (lf 5033517067)) (node (lf 131403384938639) (lf 122608834625599) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 134153237332060) (lf 135804250415303) (lf 135804250415303)) (node (lf 114248065300118170422165562) (lf 7231970447087142141994) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 117108525670533) (lf 105563585773596) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565532897448) (lf 122607894986788) (lf 105565532897448) (lf 105565532897448)) (node (lf 106390194929471084095471648) (lf 747678904554389524) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056881) (lf 1062960569982206000) (lf 1056881) (lf 1056881))) (node (node (lf 221199) (lf 7822239238048180518958) (lf 221199) (lf 221199)) (node (lf 178127595274309) (lf 105015977410608) (lf 178127595274309) (lf 178127595274309)) (node (lf 131957033566376) (lf 91264834125860) (lf 131957033566376) (lf 131957033566376)) (node (lf 3506479) (lf 7305793462074738245692) (lf 3506479) (lf 3506479))) (node (node (lf 22542605918217) (lf 105565599039546) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513271053890756624) (lf 122608700588100) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1153054011731837160) (lf 1098989367538040868) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3318163) (lf 9003074076237361938520) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 8855446067257749012544) (lf 128105521160359) (lf 128105521160359)) (node (lf 1089990970954113170) (lf 1099000917913403462) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577880243) (lf 765703201487142950) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 100065222246416) (lf 5301723147) (lf 5301723147)) (node (lf 1466419) (lf 122604674056200) (lf 1466419) (lf 1466419)) (node (lf 123159866687700) (lf 747672308155727880) (lf 123159866687700) (lf 123159866687700)) (node (lf 114852675792889672121417788) (lf 97862709297200) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5972860937) (lf 7600842277067709333544) (lf 5972860937) (lf 5972860937)) (node (lf 1548349) (lf 127558314950692) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 846758097833033748) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 1062977062656868400) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627507527822) (lf 119858981978166) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 126457663250566) (lf 882810542271004722) (lf 126457663250566) (lf 126457663250566)) (node (lf 8389533805) (lf 103358119936036) (lf 8389533805) (lf 8389533805)) (node (lf 3440961) (lf 8560262131081817030716) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 129205167022219) (lf 138552827412566) (lf 129205167022219) (lf 129205167022219)) (node (lf 48933972254741) (lf 14966030416) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 8707691956389057855526) (lf 2023543) (lf 2023543))) (node (node (lf 10035389090458612408334) (lf 8043735258429244735504) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 31339772796967) (lf 860290892853379092) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 801715503818473480) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 891816085010481200) (lf 1056887) (lf 1056887))) (node (node (lf 14698127515) (lf 7822284270745919422504) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898730652) (lf 1004421475300212774) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892455) (lf 828743701471100948) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 7748524324844804292664) (lf 3375385) (lf 3375385))) (node (node (lf 15100813457) (lf 1736788) (lf 15100813457) (lf 15100813457)) (node (lf 1663173) (lf 1004421476508172344) (lf 1663173) (lf 1663173)) (node (lf 16175194347) (lf 101160438923300) (lf 16175194347) (lf 16175194347)) (node (lf 3342663) (lf 9002983994349209714758) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740061023700435124228) (lf 85771570872336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351112876781551652) (lf 8265123246295321624660) (lf 1351112876781551652) (lf 1351112876781551652)) (node (lf 1098997070630109380) (lf 1044953867785855064) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13872528069060857626680) (lf 891806189405732906) (lf 13872528069060857626680) (lf 13872528069060857626680))) (node (node (lf 12013723795) (lf 8855220867485170778140) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 1062972117538930708) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 7305757404690416893960) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 1062957271447273520) (lf 2056383) (lf 2056383))) (node (node (lf 103914386186389) (lf 100067235512366) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288241696) (lf 105014769713194) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 7969939277134040809492) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 1098979471933440056) (lf 3326245) (lf 3326245))) (node (node (lf 127005338443943) (lf 123159932829786) (lf 127005338443943) (lf 127005338443943)) (node (lf 999912930287337614) (lf 1062952873400983612) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722695761) (lf 1098981670956531748) (lf 62129722695761) (lf 62129722695761)) (node (lf 3293523) (lf 129749620588624) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1663115) (lf 9297915697060171284496) (lf 1663115) (lf 1663115)) (node (lf 1071961176664227982) (lf 105012487553032) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191327264458147414166) (lf 1062977070374420584) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980598971) (lf 7969840210036866383914) (lf 16980598971) (lf 16980598971))) (node (node (lf 954848892909928580) (lf 116558702215196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 67623924949035) (lf 107758515421220) (lf 67623924949035) (lf 67623924949035)) (node (lf 140752589668512) (lf 846758097832935444) (lf 140752589668512) (lf 140752589668512)) (node (lf 8657969217) (lf 6174670896) (lf 8657969217) (lf 8657969217))) (node (node (lf 778255) (lf 7822284274044454305838) (lf 778255) (lf 778255)) (node (lf 1459221260487139332) (lf 111057050353712) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7315742763) (lf 1062940778772611108) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 8707746011679214305340) (lf 3162419) (lf 3162419))) (node (node (lf 57727649128487) (lf 123157785346106) (lf 57727649128487) (lf 57727649128487)) (node (lf 12470512453668972429395) (lf 1062957271447494724) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 140753663525096) (lf 129749620490276) (lf 140753663525096) (lf 140753663525096)) (lf 3473761))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 26940786647049) (lf 119859653066816) (lf 26940786647049) (lf 26940786647049)) (node (lf 133605092925651) (lf 1004413780866187334) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679219) (lf 1044953867785797668) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187979) (lf 8855220860888101011472) (lf 1187979) (lf 1187979)) (node (lf 35737416622097) (lf 105012487651336) (lf 35737416622097) (lf 35737416622097)) (node (lf 5973401685) (lf 666607514862911496) (lf 5973401685) (lf 5973401685)) (node (lf 16846119099) (lf 8707773023381373927466) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691175955) (lf 138548935098396) (lf 3691175955) (lf 3691175955)) (node (lf 103916399648923) (lf 122609103093796) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 945837291111481364) (lf 942183) (lf 942183)) (node (lf 17248952545) (lf 115454895603760) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564833) (lf 113261375242286) (lf 1564833) (lf 1564833)) (node (lf 56630687948871) (lf 118753161895984) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846266603) (lf 891806189405683748) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 8560181066288524214332) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 127554691580040) (lf 123159127523406) (lf 127554691580040) (lf 127554691580040)) (node (lf 48933972369429) (lf 1004421477716131914) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 91264834207782) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 7896071233846752313360) (lf 11745239183) (lf 11745239183)) (node (lf 1378164162030886930) (lf 1098953083654496264) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 51133398278219) (lf 747672311108517896) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719085) (lf 882806686598234160) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330573028833030750216) (lf 113260972589096) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 68723570860061) (lf 1004396186532397094) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 945837291111579668) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 7748515314347014651954) (lf 3326217) (lf 3326217))) (node (node (lf 6509830173) (lf 1523770) (lf 6509830173) (lf 6509830173)) (node (lf 1486246157188972619) (lf 1044957721042681906) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 139104396091621) (lf 115454224236580) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178821) (lf 9003056046445689634876) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 1053944579064422538) (lf 138553498501216) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327135043605) (lf 115455097012306) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 846767995585265702) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 9298140877041540218896) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 122605479264276) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 909801896485978120) (lf 51133398294557) (lf 51133398294557)) (node (lf 974943) (lf 103360267518000) (lf 974943) (lf 974943))) (node (node (lf 14698373275) (lf 119858042454056) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 105014769352746) (lf 516155) (lf 516155)) (node (lf 7449927751) (lf 8707709960891962720276) (lf 7449927751) (lf 7449927751)) (node (lf 3522845) (lf 909828285167910968) (lf 3522845) (lf 3522845))) (node (node (lf 30239321546759) (lf 2064508) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535523139655) (lf 882810542942093372) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 1062950674377408548) (lf 16040943791) (lf 16040943791)) (node (lf 3457359) (lf 8707836091368343273546) (lf 3457359) (lf 3457359)))) (node (node (node (lf 756683911430455428) (lf 9297861653864642740240) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189349415) (lf 8265123247394833252438) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098997070629994644) (lf 1098997064119607384) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8389615731) (lf 93464662769706) (lf 8389615731) (lf 8389615731))) (node (node (lf 7748434236364146507923) (lf 113260167282716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532537) (lf 105014769303588) (lf 532537) (lf 532537)) (node (lf 1827035) (lf 972852292208951304) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 1044943972181000240) (lf 1958079) (lf 1958079))) (node (node (lf 12684861589) (lf 116559910174766) (lf 12684861589) (lf 12684861589)) (node (lf 141300197728417) (lf 1044957720505810986) (lf 141300197728417) (lf 141300197728417)) (node (lf 132506789404841) (lf 9002983966861419020308) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326247) (lf 8560262128882793775160) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981531660455) (lf 138554572243056) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 53331750412305) (lf 122608700489796) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129454063665) (lf 108857020432420) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539287) (lf 9002984000946279481426) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 7896134310629814681664) (lf 57727112224777) (lf 57727112224777)) (node (lf 133604958691475) (lf 1004421477447696454) (lf 133604958691475) (lf 133604958691475)) (node (lf 8255332403) (lf 134148203970596) (lf 8255332403) (lf 8255332403))) (node (node (lf 1286289) (lf 1179664) (lf 1286289) (lf 1286289)) (node (lf 3288670225) (lf 891787499385962504) (lf 3288670225) (lf 3288670225)) (node (lf 6510288981) (lf 828737101985251336) (lf 6510288981) (lf 6510288981)) (node (lf 70926889492573) (lf 8707836073776157229098) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12282159239) (lf 8265123215508996046876) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 122609640030244) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 1098959680723779604) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 118753430536240) (lf 3187075) (lf 3187075))) (node (node (lf 1564827) (lf 138550143057966) (lf 1564827) (lf 1564827)) (node (lf 1468229558850871302) (lf 14966030384) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040943787) (lf 972870983906312228) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 945859281344397372) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 1044957722653294666) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 1062940778772693030) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222791) (lf 116557896908816) (lf 11745222791) (lf 11745222791)) (node (lf 133603213598867) (lf 1004393986301149204) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398212635) (lf 6936741458422261956616) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975724) (lf 945857082320945200) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3959660571) (lf 123156577386536) (lf 3959660571) (lf 3959660571)) (node (lf 8389107741) (lf 1004403883113906214) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 1062930883168043028) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 846777891189915704) (lf 3457297) (lf 3457297))) (node (node (lf 4362346513) (lf 1572928) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519692063694858) (lf 882810542673657912) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1135039063399416036) (lf 129749620228132) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293509) (lf 945863680062013508) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 4093992997) (lf 8043744299713359953998) (lf 4093992997) (lf 4093992997)) (node (lf 134704470319301) (lf 1062964973599031378) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913385) (lf 8707773021182350671910) (lf 7986913385) (lf 7986913385))) (node (node (lf 3422773267) (lf 7084306414808068325404) (lf 3422773267) (lf 3422773267)) (node (lf 135801968418983) (lf 105013293318164) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 74772965097480) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 891820483057057840) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 7822347321140702724136) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 882810541734133802) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 882786896999645204) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 8707773031077955321912) (lf 3490079) (lf 3490079))) (node (node (lf 10846928735012546469894) (lf 131955220676686) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 100949364644900102929465358) (lf 1004413780195098684) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 909830483788398628) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260753) (lf 115454895603792) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1138699) (lf 7084306408210998558736) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 9298167939321234718810) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 127558314950748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255332411) (lf 6936804527508742930474) (lf 8255332411) (lf 8255332411))) (node (node (lf 5704491029) (lf 131951865233436) (lf 5704491029) (lf 5704491029)) (node (lf 105565532897448) (lf 14965669924) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555800657) (lf 8560262102494514708488) (lf 53332555800657) (lf 53332555800657)) (node (lf 1056893) (lf 972888576092618800) (lf 1056893) (lf 1056893))) (node (node (lf 270351) (lf 138550143057966) (lf 270351) (lf 270351)) (node (lf 1153027620231151776) (lf 101159298072624) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1080992019110461608) (lf 91262686642212) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457325) (lf 1098979471933538360) (lf 3457325) (lf 3457325))) (node (node (lf 1384489) (lf 113261912113206) (lf 1384489) (lf 1384489)) (node (lf 1513262256791076880) (lf 1004421477313478724) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507192107241) (lf 1098987168514752548) (lf 132507192107241) (lf 132507192107241)) (node (lf 3195229) (lf 1062968266563747928) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 8265096213702441074752) (lf 57728185999369) (lf 57728185999369)) (node (lf 981902380739747986) (lf 1062958370959122502) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16443662547) (lf 6936741474914936373286) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973579) (lf 123154966773776) (lf 1140973579) (lf 1140973579)) (node (lf 7583703057) (lf 105012487913480) (lf 7583703057) (lf 7583703057)) (node (lf 123709622509781) (lf 74772964999176) (lf 123709622509781) (lf 123709622509781)) (node (lf 68726792364093) (lf 882803388063301680) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214764553) (lf 95668786282536) (lf 2214764553) (lf 2214764553)) (node (lf 9224227824150620029082) (lf 6376095780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 8707628896098669903892) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 127550328897584) (lf 3293443) (lf 3293443))) (node (node (lf 1826967) (lf 105565330604086) (lf 1826967) (lf 1826967)) (node (lf 127007486173319) (lf 129749620613168) (lf 127007486173319) (lf 127007486173319)) (node (lf 9224444023324234301610) (lf 1098971775351734308) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 1062952873400860732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 7181131819) (lf 119861129461846) (lf 7181131819) (lf 7181131819)) (node (lf 64327672078421) (lf 122609640030288) (lf 64327672078421) (lf 64327672078421)) (node (lf 138554908754132) (lf 7969822193439333613606) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1187857) (lf 131951059927056) (lf 1187857) (lf 1187857)) (node (lf 133053390676114) (lf 122605479002132) (lf 133053390676114) (lf 133053390676114)) (node (lf 999919527894007962) (lf 765686708812726280) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1139548161054703804) (lf 1062950674377408560) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10537361555) (lf 102265856147496) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472861) (lf 1004413778718703654) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443613413) (lf 828743700665794580) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 7969876246530466807864) (lf 3277077) (lf 3277077))) (node (node (lf 12953329821) (lf 131954281152576) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 122607895183416) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 882806686598234148) (lf 7449960527) (lf 7449960527)) (node (lf 3227975) (lf 1098986069003305028) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315267621) (lf 8855419053356566134862) (lf 7315267621) (lf 7315267621)) (node (lf 119311307415701) (lf 1098993765584724050) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852466233) (lf 828755793683021866) (lf 7852466233) (lf 7852466233))) (node (node (lf 10403094675) (lf 95667980976156) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1044916484390510612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861148) (lf 7969822176946659196936) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056439) (lf 972885277557686320) (lf 2056439) (lf 2056439))) (node (node (lf 10478164998020038606868) (lf 8855419032465845207080) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738222010417) (lf 972882534281707562) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911015) (lf 8707773011286746021908) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 101161244426296) (lf 3227941) (lf 3227941))) (node (node (lf 10847144912193109417990) (lf 131955623329876) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 131405532717199) (lf 122608163717180) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856913489) (lf 103360267517988) (lf 62129856913489) (lf 62129856913489)) (node (lf 3195219) (lf 1062968266563715152) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1171595) (lf 8043537100045640073232) (lf 1171595) (lf 1171595)) (node (lf 855780147877691534) (lf 127558314950719) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 134148203995228) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599027) (lf 7305757423382114566186) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771907383428) (lf 7822284264148849655836) (lf 85771907383428) (lf 85771907383428)) (node (lf 12886417576) (lf 105015977410596) (lf 12886417576) (lf 12886417576)) (node (lf 106390194929471083827036192) (lf 765693303332306964) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056865) (lf 1098989367538040880) (lf 1056865) (lf 1056865))) (node (node (lf 778267) (lf 7084387489496965791790) (lf 778267) (lf 778267)) (node (lf 178126521409540) (lf 107764957872176) (lf 178126521409540) (lf 178126521409540)) (node (lf 1925227) (lf 972868784883023908) (lf 1925227) (lf 1925227)) (node (lf 3522863) (lf 882808886426894396) (lf 3522863) (lf 3522863))) (node (node (lf 57727112241189) (lf 9298023806540972556346) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 1044942872669577284) (lf 1728595) (lf 1728595)) (node (lf 132507124990184) (lf 118753162035236) (lf 132507124990184) (lf 132507124990184)) (node (lf 3375457) (lf 1099008059235991644) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 9298239982621621616704) (lf 128104447402121) (lf 128104447402121)) (node (lf 1744981) (lf 122609103142986) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 8707628905994274553894) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723143) (lf 8855256889685120040976) (lf 5301723143) (lf 5301723143)) (node (lf 63225878470707) (lf 1044909887320743944) (lf 63225878470707) (lf 63225878470707)) (node (lf 14564376788) (lf 6789149491433807593480) (lf 14564376788) (lf 14564376788)) (node (lf 114852675792886373586534460) (lf 1044932977064558640) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5973155861) (lf 8855220874082240544808) (lf 5973155861) (lf 5973155861)) (node (lf 4362575931) (lf 129755190755364) (lf 4362575931) (lf 4362575931)) (node (lf 7852597349) (lf 882786895388868628) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 1099005860212703280) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 123157516910646) (lf 1318945) (lf 1318945)) (node (lf 126458200121478) (lf 1004411580500721714) (lf 126458200121478) (lf 126458200121478)) (node (lf 13429788193594314408036) (lf 107756703318052) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 8707836083671761879100) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (node (lf 102266259726474) (lf 123159932829786) (lf 102266259726474) (lf 102266259726474)) (node (lf 64327403610133) (lf 127558314950736) (lf 64327403610133) (lf 64327403610133)) (node (lf 974935) (lf 7231970444888118886438) (lf 974935) (lf 974935))) (node (node (lf 82209907429036952849072136) (lf 8265096187314162008080) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 882810540257738772) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 828737101985349640) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056879) (lf 909830483788398640) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 8855301938875533361192) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198940) (lf 122606687322150) (lf 138551150198940) (lf 138551150198940)) (node (lf 7449944167) (lf 8707691946493453205524) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 7969885253729721565240) (lf 3424537) (lf 3424537))) (node (node (lf 15101075617) (lf 1753174) (lf 15101075617) (lf 15101075617)) (node (lf 1941707) (lf 105015709237304) (lf 1941707) (lf 1941707)) (node (lf 16175194343) (lf 945857082320945188) (lf 16175194343) (lf 16175194343)) (node (lf 3162443) (lf 1062958370959097926) (lf 3162443) (lf 3162443)))) (node (node (node (lf 92918464454791) (lf 85771570872336) (lf 92918464454791) (lf 92918464454791)) (node (lf 1351139265865973802) (lf 8855419056655101018196) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 972894631594852500) (lf 1044957723592818776) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13872483031964266987576) (lf 909820588183650346) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (node (lf 3825655849) (lf 1098983322371915796) (lf 3825655849) (lf 3825655849)) (node (lf 778331) (lf 8560136001704948105224) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 1098986069003108400) (lf 2023663) (lf 2023663))) (node (node (lf 12684861595) (lf 102266258800686) (lf 12684861595) (lf 12684861595)) (node (lf 96718788228421268288176160) (lf 93464864456746) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9076870068535266164902) (lf 945837291782946836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 7969939296925250109496) (lf 3162407) (lf 3162407))) (node (node (lf 100616656707719) (lf 131956025983066) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071978770998050958) (lf 1099000917242314812) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722695729) (lf 107757508788260) (lf 62129722695729) (lf 62129722695729)) (node (lf 3359063) (lf 134148203970640) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11476787339) (lf 95667175669776) (lf 11476787339) (lf 11476787339)) (node (lf 3288719401) (lf 74773166325768) (lf 3288719401) (lf 3288719401)) (node (lf 9076798002144061571222) (lf 1099005860212703327) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 846770194608521258) (lf 16846315739) (lf 16846315739))) (node (node (lf 116558702747780) (lf 117658213859356) (lf 116558702747780) (lf 116558702747780)) (node (lf 94902964506261946789871642) (lf 122608700391460) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1153045214564909216) (lf 882786895388770324) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657838145) (lf 127550328799280) (lf 8657838145) (lf 8657838145))) (node (node (lf 86441664369572614215221262) (lf 7896071250339426730030) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369674949) (lf 122609103093808) (lf 15369674949) (lf 15369674949)) (node (lf 8255266891) (lf 93461709930532) (lf 8255266891) (lf 8255266891)) (node (lf 3195187) (lf 9002893916859104002108) (lf 3195187) (lf 3195187))) (node (node (lf 31338833174537) (lf 138550948364346) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470404365078758055954) (lf 1098986074036666436) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1990771) (lf 134148203872292) (lf 1990771) (lf 1990771)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p32647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17d2889c1b706dd444639c883084eb1bac13a819ca21f01542ae83a0a21b02bc055801a9abb137437f84f2926b0a3c14888aa85c70b8c212843f0876352a171c2e3086610bc6a642e39aba111c7d642df85be0b8c16d8934a21719ec35942df93d60b7c49c51098652133486e510786a6029c821510588663eba877c5310ae11d1e3d28746a1bb06cc8774de385260a5443d4de18cfa0c5267fd0dd1bc233fc2168de289ef137427b5103805e0e0a880c5530ae143fe2df85bd0a3143f63fd8839907620e287dc4dd034e133427950f98aa615b287bcd511f6a109c7d850f59ad23edc2188feaa1e71b3c36b86aea1e3188c0728418a1df137437f84f321020d7a876c5950a310c5e1a78316a1d7012403150e981b6106a873c4e909ca1272872c04903d5105627384e90829438e2ad85570dd5438606d8418a1bf19f418b50dda1ba341c2148d0aa1bb110c2188e02a0eb1c0483a50db902e1c963fa8724a1b30b540878068a1af15441ce50378aa6079a3b8d0370ee10c661a78318a1ab0d3c33e8318a1a71654041824484fb0d4c13e50d1869a06dc1b450cf84f243362e585c70a310dc63858370a19714841bd50c99a3632fc08e8eb0932f0b841738996a18f0d3c30a86190629431631b861708bd0df6293837c8f5f1fd43d747398fea1ce2861c5370d5a18d2860c7b10e771e5c39d50178aba405a85fc48f09e50f7e27280a907bd42f61a6870b037e0db285dc70b09f942e638581bf06dd42de2da834b0516026413550b5866e42ce382836ea1631bcc1ae50af83760dba856c52706f11cd63be8734a15713ac27483a0a15306f484744ff8e1613fa3bec8430ef9429e68f811d1dad13fe27281bf09fd4296072841c85830d2416050a38e421ea283ec34520f942860118378a13f0b1480b509d8036407415682d2a13713a480f801b026e067284cc84f0ee1425e3fc874390921d0a84ac4952081424e33c86770a3142460dd908f814e0312846cda51c4e07d4664508b83ea37f2844c34d06e1421e299856ca10b19ec35a46b989d602cc35c50838cfe102c25c50818f421ffe40087fea0ff06ec062507d83660d8283dc03101ae006a83cc673026a0c0283bc34f0d0a41d62de86eaa0e7188c07282b4a0e3111c06580f0a0df148c0e050618a96010c1c84f3780ba1d54390c8450e4139c62e185f88e1f1c3c7b38dc10a624182387cdc10e1e14e4830470f8e1e335c6e0820f1ce2146c79b81c0a0c70364018905f82ce03da79bc70f19ae3cdc738851b20c93d963a981c09e4719f43754e71804237023efc7010d5d1d7e33d86ae8e331f7c427873c8e2b1ecc3d3470f9b821c3c03d875e8e1f418c7b5870f1b821c6479b802f003639c482f87149ce318143038f5f01ca3c8a38acdc11ce234ec01290631ed6146c0e087590e2a20bc38c8f370a723da47b2906d8d2211143164e719b821c3c38c8f37005e006c29c8f6917762ef412d8e711e591c666e0802920c63dac28d906d005a34ec38c9056a0db3704014870f20c63dac28d801b20da1c663d787190eb6417c0e0506da0ae0df469d842f01b63d7a738d06702ce035c06080928e1f41b4796850f17762ef43878e7120d60912387c70f20de3da41268eb0a0df14e46e080291e6d41b63878dc100523cdc29c825b1ed13cfe049815b02c20672387c70f1e7e3702835c047008a003c833830b033941a63d5881d906a2072833c1650186024a79fc0491c6e146c0fb81c08ebf39c41248eb08e1f370401b804b1e7e1d4c387875f009238dc2a181f703a6419c73882671d61419e0258f3f0a86012471b87530e1e1d7c01b81f703a609942878242a0cb1d6c38c87af06f1418e6e0853720c33da412b8eb0a0bf0824758505d8e2a20bc316505b8c9a044c16947bf8f7e210c3d35059802a004403250578a56009c223837ca0ab17c42f786eaa0a710cc06680f0a0a31934089847ea09f069c0bf84f30e92213c3fb473781e21d644108736a09b049c330904b8e82200441e504988b203e2823c5c10bf141160c2818304fa1b7c16a50438b8609f2820c3490206190416186610f0e213c41b40ff8cf612e207cc0ff002603e2036c07b012501ae036800f00d540fe27284fea07b0b2c02881ea8bfb035c07b45f78bee1b442fe503b800a40e206bc0d701aa0672818d0310ebd1ae62e683de84f70d4c13d46b78d6e1b3435c50278006409a81cc60705491d9e27583de8e3b1c743b347bb8fea1eea81bc84f104540d642187be8f671c3c3d95033800215140e9503190862042817c57d0af636223dac7b50f8140b6049902b803203da3edc7150fb540a600088138a860e3a389c71310251e0638a87808f6b1c4c3da50278af60eaa3bfc7c3106a1f623b0c761108a1dfa40cc7bf10862062812c8450ec109de1a98276a047115c1c1502190861d7a397c8270e5d407e086811100354076087810b00350dbe1a6836ea03719ec09e84b8a03317e429885faa02f01540f5501589ce0ec41ef5013866206dc1b7435f868a0d7a808c0d9056918ee02f8061003518de31d85110c6d403e2f385e31ee1403606c900b8c320ad2804c2c505e1401e28a82ab03d9401636a86cd02760c5a801d0030bc6177476450039d96179c7d250018daa1b4c7ffc04d00a206727fec03101f93fee129825904b635fa7fcc1b306b9) (ReplayFast.packedGroup 6 0x192903c2a9221948163e387fc826f04dc079833b02d11a6e26581ad0d35480e06c82b0a1ef044c240469b892213cc87b869aa403107423251ffa21a09f28fec0b304f947ee11890b723ce0c0a8fcc643058147de35c90d322650ed61da8145097547d6016806523e7005c07b51f187621b3436891ef897647b60c68766a3d70bac84491e98d9e1b448ef47478e8e05528f3c78f0ee54796018806ca3c700c404951e1831a12ea8eec1d904f209dc36f91dca3bf076413e91dd83260b52180c55d00aa0e7a099c133060144ce0599132a3b71c4c3d451d9892235728ebc9971d4946961a791a49ef300b485d801a9a8b3e846a284471ef1475687b84f2a3a7063406251d1865247028e7c73f0f3a0d828e6c5950ecd455e33d9156a397116c1c151c981b203ea8e3c50f0a2e18e28e2c243047e165442551c3a1a60f0a385c70b037e13f28e0c35f02aa1d143d051bf813602f28ded17706f546ee780825b1b4946e6381915ca36f078c154801aa36b1c2485751b3810a426e045909a827304dc09c801aa36304fc0ce50b3837642ca3a6c72f0e99208e41185eca35f04ec86a51ad826e03cc0b451ab8d9e1b5c35a51a98e0619f435a51a78c8a1baa8d2c681062e187630e86eaa34706dc8d0c70906dd16e62dc826aa33f1c4c3aa519d8da209f28cdc7a123331ffc27b5197809601928cac593048d464e3428318a32304bc3368302a31f1c1c27e518d8b1609028c5c53b07054626383915ca30f1c242fd5185905e1e6a895d12b076202c405684b7081a006a406c80d0fc211c28c1c1b10df616cc399c09b0e65448627b9121024d46063819138a2ff09dc13e85c7048945f6297917b805245e61ba81c122ef1d743d85175852e026411880bd216e4264394513786ba44dc0935173a03a0b528b8c72f017945be0ec8996a2db1c1c89c516b80260ad28a7c35f229e02f28b3c68122cd45a605280c4a2cf04fc157831a9097051c25d47478e8e212a8b2c1bd015203128b1c04903d145861288e14a2bf154c0f4515d837213f28adc13d0975456620284b4a2af0ec425d51558762454e0a386870975454637e835ea29f1cc43d0514d89d2101480d514b814e09ea131c35f04c645263b7879ea28f1bfc1af51458b5a18c43575143a12e05528a0c0a7226944fe2998570a27b04bc0aa513b8cf612ea415c797105544e60de84fca26f1d043d051358b8609ea899c5cd04f544c62a990e4a25f14d42a88570a25b1f6c3d650f7905e1fe286cc2031b590dc61a68370a19f0de43d7874ea197202c3fb50bf8e361fda85dc045008e0672858c7170e9d4276298856ca12b05fc4074733817a17b4399882aa0eb17041f0507181260054031506d9042142a835cd9f0a5636c2833c5c304f1413e0728623056d4116007801701f941062958f6484eb0d4c13a4f3f80623cfa7fcc351213924d626e904e90af0054835485586a24362429c353219d214617190f6909f1bdc85f484d85c24102424c52520d9211e1709094908b0a3449a48438046432a420c67920e920ee27290ba906b0d1485848278e1217e2400c18720891fd601590668f4b009c8384361868a0d82135c34b04d513d626e84f485870d24161426d869609b23d1c3451ff10d761a2835c86b70d141ad4359868a0d621e7c4e3079d1d2e3d2874a8f2f1e943d147958f4a1e523bbc7a50eed1cce3d2873282ff20040bf474590021d12398c8010e611d064008740801b1e5c006477b8f2e1dea3aec7970eb91c9e3cb87268f0b1e5c3c247178fea1c5a3e8c7f50fa11f763fa87dc904b209c41247c7904e1f1a3b7c8270edd1f8641d87e0905f2124423478f90921e3a405c84f10151c6e427871a8f1b213c3c64787909e1e1a410c821105d1fce41087f28fe320d43f847cd906a1f323e1c8350f8516ee42285ba8f9721143e54675908619d2402c84310091c36421870c8fab210c3ea46cb90ae1b2a40fc8510d95203e42a86ca901b214c365480b909a1b2a33ac8410ce916ee40f85ba8a17202c28548099012142a403c8070a152016402850a8ea3203c285474f901a142a0bfc74f02fd1d363a6817e8e971d440bf47498e9605fa38dc74902fd003638d800c8e2f1c5c00647118e220032386c70d00190bfe1a382fe86030d1c1804303868e0c0a258c4df096111be270846e88e3138423843d189c60f42279c4dd09e535760d98d5c9bc30d3c6f040ff89ce03fa1b8c1bf06e1437e1a790dea13f157484f507d8dfe41f2852c623214941e61a39078a107139c841504386a6410a811c535204509e61a9827887c713ac1f144b589ce12d21eec4eb07b90f6e27583da87c313ac1f042d586a20b5216bc35105ad0c6e1a7831a862b0d3c18a4313869e0c4a241c4e909051206274848088ff13a423f42d186a20b42169c35105a5404e1a7901288f713a423d447d89d211f21b5c34d06d50db61a6836c86d30d341b4512b8b82405225ec4e7097912e627384b8896f139c25b44bb89ce12ea27dc4e509f513e627284f889fb139427e50b5836e42d2828c4e920a1416e1a8905aa25314cc31a51278b8617ea39ac0cb054a1cd40785125818a01340f45123824644863fd873f90761cfa88fc0db01f94476013837aa23703c4860837aa233145431a476990761da23f2c8010fc91e2641d8788a22f01340ce51158b86)) (q (ReplayFast.packedGroup 6 0x9245ca4abd81a62af25b4c26717152af6308840285f74b5417d8bc7005214bc5b4875b0f5e320c5ed837d17aa2af2641d2a5169609245ba4bd588862f525b4c6dd038207c45ba42fba5aa2da417d4c4fa54e2d3a17dc2b9173a1b741a78353189e2d3c17d8b6312bd313e952825b17f52ace1338ab296d32da41a7834d174726a418f89b095732ae42218ba296d3093c8bc8431088e110c627825b16d1313e9528b5c96d3320c6278b690c2e4ad42878638a2f34a9c5584c558df219741b08b0b8f2e20fa3c2c2a70f0a1d42020c0710082003257dc4a708051c7638e87b095cf074428382a48573315415c834f06a20ac490182b3003218641a7851706a6091c5738b0b15f62aa421886dd22f2099c575517986a611944b34c55853a3154297852d259d315697292e725fa0ae48bc8431088e4be462a5179a2f245ec96d86dca2f30d441a682ef005207bc8bc52fd869e0d441598ab30a2e4ad41248ab0a5f71ebc82b52f9869e0d4494f52f783e22dda973cb77254e09245a752e5869e0d4490152e183824b6e0f881f316e14ad61a78353048149d61248ab2a05309245cc4b91969e2d8e1338b76965b150c01f856500ba0fa41c74aa3807e2e4254bc543152717742b248e18a862a0a36ec6dd11c12a3602e90db0ac91b761b986dd25a92a0e2f3856491c340a459692e7150649d40f792d516c6148c4704a83a0524b9c59692b125aa2d8c29192b506f21e9c81a92db151a2a0c1288aa3077e2a4c54b80750b060f1c1d552db8f621d7481492d516c6451e107906ea0534b54596802925ca4b5401486dd965a0f041de86dd25c12e461e3838e96c74b6c5968b9125aa09245b150278502451a5b1d2b116c51ed61e390270f6a40a297ac28305262612979c5430ac922ee1e388baa5e31ed41d552db965a0d441a99037043a4b6c96f8af2a5c34b845bb83c117294b8659692b104924b841e08b68a5df185c20c52ed8a6611541c152db86a22cb41a99037043a4b7c96d8b70a5d7059c8f152e98bf215aa973cb2d15f64b969708b76a5c70b844f552e184924ac45a752df86a20d344cb52dd80460dec851805ca5b709249588b488e9f1eec3a752b1869e0d441a98241256208fa96cc7890e911f1e3e387e2a097412c09152d586a20d344cb92d4a5af145c31a52d585e22bca969c41f06f54b4615982b10a2a005c0f652cf869e0d445ff929f17391b7636e834f0dce0d441a992cf0a26165c0f68015047d4b3e1a7835304ae09441208b46a59b1ec43ae906ea59716540418246a593177c2b252c7a56e1002962c02120dd4b0e8cf8564a333160c1d54f658e1a3d923c5d1990f154b0624a8a66a57f100495ec7db0f714aee29681c0a573138c050817ea56f1f743ad47178e2e1d6a95ac35106a64ace2ae805503d94ac6289801503d94abe2a1838aa55b11cc955c04b073d4aa630b8632909b1bbc42642b9869e0d4407286230571408e01a9022a54f0d3c1a99294a54b0d3c1a9918ca547059c19c52a1878e273a94fc61905654a7600c80faa39700d48e5529b8a6a0e0a94cc6ad0c6d419683281c0a52f185c478c5330c712386832906e8643238c470832111e14a5603d823ea5270d441a682f0a523150c947c03f0721438623990e0a51b18440698400a51700b4229928981b603ea943c53b08aa440a8e5c53b23952cb61a8834d05e2265c596528590421d62941c45b250300d41c1527f8a76440a93ec6ad067549ee29a9102a4f3185c874527786a20d34176527586a20d4c02481e4a4ab123492a5273868e19b44055271935e0c844d3526f8f0e1e62936c6fd035e0a648a7526ba4d649b451383e9116949b61f583e5115949ae45b8a2907ce291230ec6210c3949a631786312199499e3678480a4cb06f4383903ea4c7051c34384b8a4c3028c92fc0a50035497638184fca4b7192c16b50018da2400413e51bf83620f9c8df5259865e08c48c85257899e055292ac1050c7e11ba929cddb19c2081c7655041900a4102679cf1d19e6081c7085251841636b2927c52f06f549369268213040a3842926cdaf041a3c72925d24b249a37141038eb4a49b08541078d9aa49732fc66c8209191d41ee03d907aa287069c09884c3228613ca91ec2e12479492617082c3820619041615247891a28e2922c4891289490e0898482a24306b48905241835a049a91fc63f0cb948f6081923681bf038c06f819ca47700bc03452398022005403452378dee06b424a9120a46b15a42fb5233869e04ec0ce523182760c62917c709208d1a1636686810d0a406428c522d8996124486e51cd848617148e6522b8b9a02cc1f051f9821247e2914c30324520d7a8a3c231063e19cc09a9147060648a63c7879aa44f01ec912c58b0485488e2da831f0462097c3b5876f21321e7c135816f22a1488603d8242a35f0cd48d7521f8366451a35fc231063e097c3b5876f21321e7c13586bf06bd487609d90dea3f7186431c48238ce647ea2bac80b104515ce2b9850d0ae9078e05781e304f91d363a680bca43700ac0495219880a11fa85fc4dd0916041485f84f6a41f483c0a082b0a42f14dc31a51fd8b9a47f2907d073241e0aca90ac59304891a76335869ca427049c3a0878aa4231b5c323864d21c212e2907c62109714836016806485a3042c168520b84ee08e480e5209a176) (ReplayFast.packedGroup 6 0x11b627384eb14820f9451243cb8f2a2fe427383bf18fa149c63a8b670afa1b9436985f3064e01043f48c5f089631343f5845915b2009c637841f06ee2a8423687a90f961eb43f987a70faa033453b84db09d6151c1fd88050c1a178427883cb0d96175452b45e189ca136c27384d314da1a3c2ea86ca8a8f11b42838547070e100c25486cb09e217841f64aa1864e01043f48c5f18de112c6268c151542129c5ce8c2e954330543d687f30f4e1f5481a87eb020a1e545fc8041064e1fa462f845915b2009c637844b189a033420f8a7709b6100c284860d0c1211c43f387e5173a30bc1d383ad013a0f24039880f0e9613c40d084d487f71fac19380410fd2317c637844b189a1e545fc84a707f630bc63a83bf16ce31f42be852710091fae3ca8bf900820c9c3f48c5f08b22b64013844b189a033420f86e50da61fac61783bf18fa30fc2f9837d0f4e1ecc3ea84010a0e2ea41c58a6989ca13a451c83e514751fae3ca8bf900820c9c3f48c5f08b22b640138c6f08963134066841f094e0ffc3ed87ad06ed1fa6637848d09d2139461f84ef14711e5619380410dca1b4c227845508b631bc6268c5f15b204745509111182a11ac1de83c1185e17cc61f84a714d10c9e020832717f214ec8588041064e2fe429d90e718be04748818aa0864f01045648c4d064e10a463743cb879613c436547498086152c1c7432789ca13a424d8a2d1eca28c204fc60516d2414a020cc810db61b4c273804117f2027c62f8c6f064e112462683bd078230bc63e86af0963129c3488a42864f2ffc04fc04117f2320436d86d309ca13a424683c118de30fc63e86af09de1a4453540419902010420f809e808301040148b1c8083320402086050e9214ac1bd87ad104218b463784a70d2230bc1df8c7c80831d24640852b06f61eb441087a70efa1ec453b84e909b6139c62690a5174e010456c91bd16ba317a020c6070e7614ac3d280cb0c5a06840988ab3054e0a9426484b1064e040c3f487eb0f121e543a59249008246423a4cc810a560dec3d688210f621cec3d3877d14ee13a42739029189a42945d3860718de46148de8ad90f4a032c0d0814d054a1d24267862c8e93139427484db09ce13ac5338a550212495404e87e10e9146f62268abea30b317c27284e909ce12349605029990214ac1bd87a70faa18141fe918521ce40a28c2c3f706e62aec22e4417809642aa04fc447085e027c56c4415882e10540098511070545e62278ac8a22313a42758ab8a1fb41743d650b1a5022b62814c4e509ce29747b2c48918bd3c8e2288abe990711248814a6189ca139c4868a610986298a63ac4e709d631ae04185950771311630c82b6986300540494bffa1ce317a04fcabf1899027604e809f0e192fc68c2869897ab162c5dfc07b04892ebe27484e721492ea660a8b9d89d2139c27583990736144c00a83b897230b5c1784b6d806a115c07d4b69a22218b25b1c3e70362026c149914e8b7302842dc4a6989ca13a427384eb14ce29a41f28a4e96bb13942748ae7892a491a56fc2bb05e52b560248068959f036c20e4abf89d2139c55f4ac98c2e105255fc0db082d071e30380cb06f61e9c3d887ad0efa1cec0e34abb89ca13a425047338f521c4c3d887270f4e1ecc2a18b2d0a0600fc2b2805d0b660a5c0d487329573012c1cd469f8de21a7a559c60f0cda0a9a427c4dd099618ac42790fd0cb92ac6227910295471c047914a73a3b615924f4c215259125e617c824492eb010c0e948378db212d23eec7dd0f05204e200800907211d86121851303d11526107860501a64b1c96245038a8600fc1c743438a862a8a17ec403257a204a17dc2c503d50afe16282b485731004234849e846f193492141d1a25a0dea0e4c029249d071e41082a70f4a0c9c31641c5838e071496a92930a5e00a420f91bd0a5e00a497086dc838f4b5415c86dd06a20d345ce8abf038e0af41788bae838f1b7497b802501961b744ba81d0838b4b5415c86dd05f607145ce8abf254e00940658b4f038e072411b8b6303a10a7e296860703820a943be8752846f4bdc36e41d1846e1d4c0e085030a020a943b081d0846f40843be8ae683934b5411b92a7169e0ae45ce802514e61b741a7834306a20d4c1a682bd057e2ebc0e4897917fe257c4b0863705de0bf414f86ad03de1be45fd865d0a5215f441b81c110161d4c2a4880492f311145f84975a54e2e4211bc1c906a6259a0e3c353038e259c0e4d2a7169e2d8c36e41c7957e10e45f841c585f64b5415c81c5157207140e381c9046e110c220842915aa2b7c94b8ac8846f07140e381c9159e10c42238c7518d64a5c62242358c2e18e20e4c1c90dba15140fb852f00524a4c55d82bd03821d4c8108ab303a1072636e81f70a5e00a41a8834d088607043a9902105e21b742a28bbf057a2da40e841a5834a47020e3d2a71562110c5ae41c5838a4a9c1a9834d1362259c1408b46838b071436e835316da099c4b341c5a4ea07144f49028838b032c29780290dba0d3c1a98607237a07044ba81c7039207144bc8235046e42c24f4c34f069a2f544f4825106761ab456d49e980ea1b741a982511752032c4ba89670a5e00a40e281cb1ec925d61a7835106a627a4118897497530d3c1a6927d17512f565ea8c8304a230c2641c34f069a49f25eac251077e))) (q (q (ReplayFast.packedGroup 6 0x17ec34784170a26139c4bc8a57158e2ffc5598c13180e129c4ef4979a2222c0c5bd8025164e2d52347c46d0bab194c5874417882e2c0c2ea8ae915f21a3c20b856113b62f8c1de8c0712f2295c556853b08b647ea4edc5d515d22be4347820d16fd25e62ea8ae9175e2acc57c868f023e178420b8979152218142364979841a148c01281c10ea62c9c40285770af6306429c85190c322ab22eac417166a012459386e50336065c370829d0baa1a3c16981eb03da07bc581827b0a462cc423689db019600940e0875316d62acc308807b12f12dae564844b023e17824bcc77d100a0a9c2bb897893b731d46038b0316f6139427484e70ac2295c5638ab316d6059c60984a713ba276c8248c0e96d709545e64b318caa1a3a2eac417166a2bfc58185d5166a086c02484e909ce148c0128b7b041207043a9877d166217fc3088ab3083a004c0344b558a460824541919f0381175659a85610baa295a5a9c01705692ba627484eb15d12d4687385e08a8f00bc2a3480d819a10cc20084030c5a0414328866b10192d3610781c096630aec1628b9f165f032c1524b278a8615145ae8b0f9576178253ac02706f61e9c3be80cb24920a92538c4e909d629d48878a70960f4a140e04af9a2222cd410d804905f52bbe40e859e95d32e7c8878b2a956713a42758b3b221e3032556c65508d92a4622a90e68ea313a42758a91221e2a02347c4e909d62ecc8878b2e874b0efc34783a500820034372819b09d213ac236851f0ea2162c03d824307822ab4887827c955b2c0c6048be300522dec1bc91db15051d46006846d0a3e13a42758751221e2c0c6038b9f16a2181c2c188070e262dec5418c088ea30034236851f15ca2cdc59a8b2b164e181c2c187510eba1fa48888a808fd3083c962468f874a295c006853d0a0215142a18ab3077e1fa45568b35165642ac01b801500962bbc5408021258a1d4c3ad87250f5e017405b8ae9164e01d438680d316763c8c55f92d30d1d2ba601886db0322162c122806d02ce0c5a556c031001a150c37286db03361b4c2748189032213ac8878aad0b1601ec1228b7b062e08240b3806d018a17ec604821b0bce24c2556c54316a2150c1248b7a874b00341d28545155a295c06c803115d2417c36d81910632480c1628b27049e2cc2574c031001a15142a1853d0a4603645748b352156012c5778a81004207043ad87af01f6107c1e088430d1d0e965568a5701b20104372819b074a00c457c80f702ce2c1c13e9226960f2f7c1278b6a95f300c406c86db03220b145748b8524050e9657c83a495ff086c8724af994ae0b14369803124060364178901301ed2ba616290110a2e2ba49134af1a0421c7a577c1f7041e2a021d2caad185e2ebc52b80d9001a148c0209227074a036436d819100620efc07b816706320adc2ff83c1049e148c5988bcf179207dc2c1802920810e9636d86d316aa00c430280f701f6059c20f8b610d662d3434a83bf16a6139c275862d13c2274441683a510092ab652b86e503362ab42c5922704fa2ba603d8245060a00c406c86d303120b141b7801b03b60bb2559c4e909d62aca556c03101b2417c5748af904962bba020ca57001a2b1c5568b0f077e0f045838aff1632148421483750f4e1f541938af1029a18646118c3f0db606449138040987f40341628c2f8dca066c13e4c2394ae403430c814d00621b6c0cb81910dc20b5486183190b1601ec8db8242981f129c409846b09de3022409cc3b1026303a5fcc0310db6064406c814d003601ec5c2d05f0631296652584cb14b12ab65568a570a6e4a0c5c28b5d17dd2e1622c90e6955b2ab40068b7f8a462b760149064958f114c55f4aad801a08240fb8aac956f012491d4aad96520efc006856309d613a488786e50da62dec5c285fb25422dfa52bc00d14ae2ab42918bf915ba0f04561802906f21ea43898ab7158d307616282b2956f2adc541c52304122a0a60ac02906f12ffe27384eb00fa0ee25fccaad04ae2ada5e2c4eb18a630dc6118c0d0bba4a825d4c16706812e9e2d58340973b036407b4b67878e1d2258ec545007a080c0e94ad989d213ac01f803d159f30648878b40958b162c1224ab38a8a150c557cae5221e2c0a550c42f108529de0d986ff06c242046ae4a5789d213ac2a28543155e443c562481389ce13ac1e38a24882b13a4273844908291fae3f586550ca62ef23f5cc690cb22f123f4c4e909d615142a18b37221e301a3cac5090a0a204a347c4e909d615142a184af9666443c5f144ad895e12b484a45e189d213ac59e910f181d1756016854784362b52236c4e909d62d148878c1c87f713a42738ace879714e41c14389885210848738bee870f162c2d74327894e2af20a6c61901b20ada020d0c30631003661f879517f2010419387e918be116456c802718de107c1bb87a70faa40d42258c4d019a2a840068c2f094e0f1c2018509074d00363ca8bf900820c9c3f48c5f08b22b640138c6f083e0ddc55087a90f961e9c3ea87b10fd604142258c4d019a29dc26d8c7516ce0f2c0a6850707120e1c201800d095601c43a581ad03520fba0a6c3cb0f2a2fe427383bf0dca1b4c2f9832700821fa462f844b189a1fac22c8ad9004e31bc20f83770f5a1fcc3d38105019a29dc27284db09d60fec23684d514aa06840a6809d0e95) (ReplayFast.packedGroup 6 0x299452d8437088a10ac1e38dd519fa374c5bf8dcc985f07bc2f385610a1e146c28686d90da2376c1258d9500f6090c13285cd04e235f41138c231bca14ec1de86b11c2638346f9869514b60f1c6f68c2780960e72611c545184d212e6048c2304b2179c287851b049a360c4ab807b1ae6090c2a281fd04ca212c6e58c278aca204440b90210f5e40cc1bc484b877a212a611c5e71bb6092c6ca89571afa07f44984c198c0e032c1534c1593ce0cac19788ef222626da539ca7306f1303e2a2856492af143c2868c0e91a70a5414b88cf06de06ec43e832f10b1212e36c86d10d6a375c6ed85df049a360c03d8bbf048609c46b981fd17fe256c46984c91096255a467c941065e233a5a9c0cb20710bee1628b5305f5303e13881e9002a090a606c081048530266fe82591ba1301e36c86d10d692ffe0478de3222624fc5fcc29710dd027e219809e8d7f0a0435f46858db21a125f1c1ad217d2f7e0d7914e979f14848bd4a938a3a2a4a247c6ef091d2f361f491829793069c92b469b8de21a6a5e2c28924452ba62a68ae88fe3069c3f84bc1804a070220bc42d082d2ee6290911c95470d3c5514a978a3a2a5a5dbc34b25712ece0579000908f1bdc4234b9f8a5e3052599c21f16652e163849088958f043c5634a718c9a29c2558c53b15612dfe22690e0907706ec41d47a38dfe1e8a5bdc45324f12dae054907496bb139c80d4b5184aa092473d4b4d86760d0409d831a968b148485043a588660e925a0d24b040a084c64c4b3d8a560dea42bc07b008a012442b8b3ba2fe08fa07ec0d701f92ce625f91d8966f00b407d4b358c9a43da599c5332201213e2a6854f0dd5123e247884e8583190416044f580f601dc13d43d189ea48141e848b3947e22cc1f38a24966304f425c4b2b837213ea594c02f00c92c3e1dc83c29607014c1cd4afb882212e257cc58d07712ba62c285310a312b96110806a95b315541ce4acf809e0672563c1df05a92ace108821724a12abe0da80a503392ab606585d8950f1b740fa81f1150d2a2e27580a903392a060d5812294e3490c089844b09011fc626184f28be712242f947d98fe21f62534c8e301de26c252bc5c50a3127a61d889dba3e213f40c081850976210e36c87669027069c37f91d08d1f1b4436c86ae8be71bdc91f446d90061e5c83e43a5804a027a020c04122f20e9423683bd0dca1b4c27484eb0ac20f042f9868f187a31246158c730bba0f1c2358a508d1f1a3c37286d30ac217cc1c284e909d62f1423584a7144629a460f468f89d2139c347846b146d1a3e37286d30ac217cc27284e718a630dc2ee84ef14d911b655d804118b60ef461391791886129c1d28385077a204c6134417819a2bea020cabb164e15843478521082e295c0208ac708da2d7458a8c6518862e840148611219e15dc2bd8bff184d2036235928c895f059c8f2446d8ac2105c52b8ac715760e94020868f08da40341628521101a2c546328bbd0052083461d84af2159203632c86e50da615842f984e917722f045db846b0bba28ea39bc6170839105e347841715762d7439b47958092019239bc521004e0dec3d487130e6e2e242f38c3a8ea320e432e4737964e159458a820917111a3e55d8bef0d1e1cdc08e8a8a8e6f1a3c55d84e909ce1cdc5f58617083a004c236804917de047c5d8821b00d11cde1d28abb17de11ac27489be8d1f2aec5f783a50ac2295c5638beb08d62fd427284e9147213bc5f345e18c3218d22ecc0250e6e07022eac6f7228512be3d48713152d11b62368abb167911b61d28561095e2ccc2ea846d023a2a022eac4e909d6295c79183bd16762cdc2358a23078e2ce2257c3a5090a2c9c2b085210baa176452b85e116762afc22984ae8bc311ac211837b0f4e1ecc3ea87950722201401b86050c222d145fc8b2a8bb32cfc2ea83a50a42105c1bd87a70f662c9c27284e909ce176451b8a390722130c01b803f11fe2a04048808f00c91766272848b138517560148ae488db0e943298b45077a2cdc27484e70a762cfc558846d167512be5a28653167911b623584a7146d105e20f90e7083e105c564846d18f210fc62d446d888a10e46344417882e109e21c842d1885105e624842718b50e961d284e909d62aba1d2c4170ea21584574868f08da12bc12b89db0baa0e9459845d5823a2d42257c4170ea200842918b4d083e1754559868f08da181457484170ea2083c2918a71164e136c2b087530eb61d643aa87d50f5e208438988430aca12bc2ec86530c9e178422b880d14ad276e27484eb159d1a3e57484170ea200841078523164e15844ed8a570d1e0104556845b095e210c3d887a90e4e1c4c2b289e9052e2b6402e4ae989d213ac5bd910f16512ab62b086e50da6276c20b8751041e1a3c02085f509d213ac556910f1832177c5194aad8ac21b9436985f5044e2d042ef895493b72aec20b89db0ea1175620b87510ac217542368ac9158e112c52b89db823a17824bcc3350d6512be27484eb095d1a3e2b08a5709d213ac20f8abf15661a3c887897917c610a460949798ac2295c20f8abf156613ac274868f221e25e4018918a92f311b42158c128d1f158452b841f157e2acc347846d084a2d42347c56114ae107c55f8ab300621a3c5998429167d1a3e20f918a882f4444604911116f6179c36985610dca)) (q (ReplayFast.packedGroup 6 0x31f684b8158930b00c4815484b873a02bc13b4783909626146f287830da231d463e48578a96010c85581d28f07215c6f28985109600ac90180c1018645e42998535043e1e0c4db90291b6545e642b898520be26dc11281d904e245e495aca0b05b627ca901c84b18fa37928bccdc721c309346c04db7827e18ea6d9c9970a1e45e48ee48579bca261436890e124ad1e0e015850f0dce1b946e38dc91b6e09346c08bbf00f6215c17c8305003641ec6d980c719f6181c3c151db842607e46bd51d18df244da800c2e1111137964c2884b0a1e1b446f2837118ea400411191d124d6480c2e68883050a45aa888c2e11341400688885350da2422463a88870b9a0dc48ed9001006249ac6de8c93023634128edc6d118ea221c2e683710a1e255c8e8920323b64af4108887390f621cc904c3e510f144463688c7520be44426f2c98524ae088c11685350a1e14348e892031bca173c95a914e9bcb07bc28d850d0b9a076c138839d23b637946379208a29f453c14a8297050a2202807d00f1eb6177c7ac52bd8a36371c6db8c8f049a36044ab8d7103f6466a941d28319b207f464f5283842a07ec71d50af842207e46444985930a42bc9415179a2f22efa89bc1ab226d4a0e82f89c4947728ec3d1848b14891e8e18e8a0b0356049c39f879d106a1e8c5249181148937969418de4a413361c1268deca16301e485843d787ae0f0a63ed059005642c482c86e70dca00ac3fa920897f3011c2414887910e0a5c142829110d1211663e8845052a2fe2865c6e70dca1b7c03482f3002e42ec8c190caa57300ac851c0a706c62b5485149858a1e143490289850b9e4ad605480c5037626da941c24d1b0926de4db8ddd852a0a144bd4985909648144c28573043a143c36f90911bb924fe49f8295050a0a4448c527da4fa252c13f898ca4fb0a14148891aa4f3424492bd24f24ad49461488938930b4814425898520be0b6418e850f0a1a49e492885cf015203140dd89b6a4a3378c11386df0b9a029c0ed9251018a2b6452281830902122c51d52798a1e089c82f82d9063a143436c848524a2173c91080a9018a06040dd81b50672402418d52519bc61b64368808f212224145228a0b1aba133c2668a49228a28ca903c14706352616287905f240e4814848905f24a22612903d2211296476c10a92071c21261682f894a927f261449f8281123d49d602a81e8a4df32240fe8c98a4af252c928c28d1415493e14882951271490e64a81fb1aed488e24a8a44a40702e4901827123b5363e704824d1b1d482e148829710e1481e1268d92a03702ac80d4b1d8a8a2c748188564a40b467c4e25203817248848edcc9b049a322a8ecc70b24d547468e08271244141068cf9110943b1be40d59040942b28541f38a1ca38337f41268d8aa23b467c88e51bd86ba2c2c330519f852e223a8cdc03d143d4646320848ea05306348148276a30b051c09e833e910f461443d827f110d4616141828f123d45ae8b588b6a3070c1c15b5179a2f2064c90551798dce1b9436f819d240e0b5a4dbc9b7050225b28b5c28312d9453e97a88ab0502221a88ec8b70526282a4c2c28d04fe2612888c8b7051e252a63ecc7d108a21ea52dc01f14b543de4e188e51382439e24a85d49fab3f542ef8fd6a1c331d403550db966a0bca867c64102064252865c049008e0b5a861c0b91bfd42fe0af8c31801e30c25dcc71d177142c60af809298b700c462d50af844215ca709c50f0a1a384a855c7650f764182851c0690dce1b9400a90bb2146314a82fd0ab0bc6417a855ce110bce37f26e9c1b31ba5428e185917ea0eb07641785065892e0e6282fc5df1bf541262469060a0834924937835c9bc706f4287850d2152378a819c1bd207d40a6185808122fd406e03d8276a00306140b2806d04ed3d9689184f69e470ccc15b4e7b82ce03e2709d0911bc7031405485ce9bbb029c62980c5177e0c140c18b909abb357484087a29ba71bfc8cd87a299fb436c02e4c7583764222637c03f143d19ce33990ca98b7059c81649418032024a469c08f0681212e42588d3128209646da8c5b05ce1b441b589b698b709642f18dd09283250429982591bb1250612c894092b7190433049418db21b4435885110a1e146c6ec8ddd0a6a372c1268d83177e01ec12182711ae625040f7822118b6324401e895b14160a4c50fc02318dd256e14a859d141925061268d830a1e01ec12182711ae61b444a08a1f06de444c0dd921b192207ec63a895a943f1b444a08c7512b60a3450f4c818096435a63ec293051e24fa4a0c295052e1674148887d215e250263ac6911bad31be02e90a32141317e06380f697ff04ec18b48d390961b446ed8bff11a60dac6e38c1586ae26ba5ffc5331c21234e6ed85110a1e1b6436886b111a6092c6ca807b177e316c5ff82951829316e36c86d106de444c17581810376024c8b5831697ff376c3688c151bb60a5c5ff4c53814e09da5ffc9b9065e238c047888c91a71b6436886b11bb63054368829117fe234a2f4c7fd104a17a2626c2f90f070a9c97d87829887377432a8db4987f09c42e74c2f814e2bc60da80c494cb008c52dc03d163a2bc402e484b8a22143c28d86d90da230242f3884b03de30bc12c824d1b0601ec12182650b9a09c46b98c231b9614ec1bf83bd0d6237746eb8dcf0d22) (q (ReplayFast.packedGroup 6 0x13b413286d1037631d41b782d92572198c848805904361d0408052b98da24cb40dd836f18ea4ae4848532d8b8648128eac24d1b05345e12b82491a2d28ee0d691d50ff620e424a86fb1475328e65182071ae94b860d883e709ed32961038ca4906b145428b85ce825b197428f812c8f0f4c7c87f415381de06ac19684d1106a1e743d0873f0e8a054a096c64102060d2c37781a10f0e1c6c4059249058204b4970532b8c32437a994c2ab21fd30361558315181a0c5a993c14304854c9636c86d126314c8e0c980c4a643044c20382d724ea08da98ac6d90dbe0aac98a82d6a3d70fdc8f5531f8b564c4a98ec40708fd4c6e0c0836ea63316ac3575317873a08da98ac18b06354c4e36c86d10c5e1aba988c03101ed4c3e2c285aea61b163c910530b8db21b443595309834213cc3fd87f90e7e1d0c0a9c15302454c1e2a6856ca60b15342b5530385d631d252bc5c914ad4c060899301046d48fe2058b30821320e40848627247d4c0631182d6a5ff07648fc8113184e0b5c4008236a5fb102c31251f983b2089a8f5c6270c49448e23f847b02220e7251dc1030e821e2c51d895a9003188c28c466385d647ac0ec88008c8700ac03441098c86042436c86df0fc21e243314127824e08543304491892206b4077912321f5381e1038e068d7b407c240466388de47e41fb829d0c49197e33186bd0cbd2d065a0821124954706446828125f93a3e74791c0911b2584141888ca5fb220c149897aa5f701fc1215245a48a491a97cd2211b1d3a3e12b92f89b1f3a3c6c75137820a44da97cce8d049237f2905c32b05ce20d20acd2f904fe05649058924a5f305642e18962a5cf4b9c146827f12f54b9e48d8281127148f6250923d09453a3e12482571d1d4b9610481f119514b8633492cf839a1e12928c449090548f62028236a24b458c89246c3842a07ec1038d7a8d3718c4347448f835a123c31586c30d35055e0778156a447412c32e520b8ad224628eac49523a31bdc27b49198b5217da440c019002e02d2437c91910de0a3413f888090df2464434828110dd24661478293050624628cfc11305ad45fe0df925ca2df44f4147827f10fd44f64358283122d432e0d086ef099e125434fd1d50d3d345680d917e94b723bc07789d69477296c7b2497383b208920b6cd09049234520acc9c502da0564905474780960f720acc1590da231d40dd836f02da14443a3802b219505b68cf86d1227205b43d1c495138505b60b6805902b206ec3688c7505b2086c175836f050a04044e1874182061bd491e92410bce1d0441e895a82031b9c372897313e21734053902913de06741f28101246d05b68cf874702b3495c8b7829302b21b440b69223227222da0b6d16f0526056445b86d1227205b451d815922de494489e80a705ce1e8c387513d8a1a173461380a700be016436f84a1227a1b9c17389f3020647441949121120949468b7828102b226328b7c15914151c6638c81269abb133c1968d5c82b30a540ac9250a24306d48d94159a23a056488e8295224237745045121852a282451d816d136e45bc28685cd184e1bec14a80590dbe12548908103020a28144f5913d8a62076489e8224a2df26dc29882d922de089289ed2cf18a533ae67582150412324a390c10305811c4602e87210e21428e0d38323227941b625d84b502821062675cdfb040e33aa51dca3b24ad384e37b878a88e318fc238478b835a1e2a6f1d06d0c5928ee4db816d0a62260e11381d905e208b23c5d249092a1e2a3d1c21b18a6018402c850f0dce1b6437286d1018601ec5df863b027e0674080901f01ba0c5c3d18a3b090a40fa3c1c03f0bd333f4979416d938a17a497087830492095c902816d0dce1b94368898303760dbc6f18e13014e428c10d9029033a086c030901b0e16407c25092471fae179c7f94e138f06092412b850f25ce48847464de38376088470949838bd24b8414a816d240a378c4c189b705e2314c053822700c2143c061901b177e40749724983852a0a14902816d043641d44c14de38442378c50452f7811a4072972c6e70dca1b7c16b830f033917a697082d90f0648140b686e70dca1b442f492e503760dbc97a80a725ee089c814819d0202125402c85cd0df644841f289baa5ef092412b821b21454bd61428962a5cf179c9108e90a5cb06b437d82d9052a143436f8ddd092a13dc4db87fb0b9a1cfc83a822718a6016461392410206041450292cf13d517a6970878304ae48140b6856104421d1c0d685b11bba12542f452e1852a48143688c75135d4b6e32082e10cc1260e6f189829bbb0a541f28ddd0b9a28022f4c6fb0bd213da969c0e103394b3e10d823702260b5c072904f047218ea964c4a3080a1282963c46909414b1608982d4a58300a40e052bd805e1e5259bcb372407005c032517986d642240db833ea147089c1388e8d0bce3a4284bc6d90da240ae19a86b4996300840148cb092eb152c4ba4de5856a0c5a65dc0e12305255e06f841a82db41043c182570492495c65d81f1040e255c0b6850f0a1a48848b18e1e9977252c142904124ae246c36881bb06de31d495c87478376384a34ec1310e8e1a724abccbb12ae32aa0b6c08d0da206ec1b790a318e90566368913882af055c0b58158825310149314125825205b4092415382e6054a6d9c7890581) (ReplayFast.packedGroup 6 0x12420abc12d0202055c8b6896a824f0b9c09341578202263c24a86f70342056419784cf09e61fe440187430f2e1754905898121fe055c3a090a312ed055e0d086f7092a133c27988030f2e482c3fc8743065e055c4be4153899e49643c98745214504b608081092381049e2498152824745fc05041098e1602860ac86d10b6204241a5827f019e1a2485a81730b8209b463a90b305b20c74199812711da273449789ab0342138c0509303046204bc4cf815102062edc38d87930e7a0c0c09186bb01de04b20a8c5bf0b821b7c2428493248e448c518840721fd049e067826d21660ccc3688c7505b205cc85a810904fe0564148930311ca16c42e089a70462125437b81ad09ba1a241a586d90dbe054409782c1133219040e682ff139643fc907812685ff040c24a86f7035a137409642c193360b044e44291919a43fc0a8931f125109b60848283112e05cc2e080cf216a1a240848283020216c426e81ad0dee1254136829106662174800815105fd0a4685a828310ba1b441b582d904da125437b81ad09ba170434482830b62054414882ff9122222c4448231025e0b06081812c85231b441b781810b8216f41a586d90632437c44888890486020c83980a1020612f4314889484db170485a828302b21b442d886df05222374844836b03060c7416982d511222174445829d03860284118812f04da479c17f42918b7a1b641998c0d21fd05ce067810902e604040ac916b13c642cc19986d118ea0b6485a868904fe0d2c36c85b10dbe13740d686f7092a23bc49889ad02a24c0c118812f13ae26843208103025a273c52b862f039a0a444ef41cd89ba19cc3f8412d8c820d2c0508bb70eea20f4407826d12b619743378671039a147c6f141278c5e4bf2067c9c3020205cc0848127025a16f42e085bf058246d4067808f067d033e0808173025a16f42e085bf058246d418e86d118ea0b640ac86d90b62404c1e8890705f2125437b81ad09ba0d2c24788e911ce237c0508641020614642ff840b09e61fec3fb87891072202c38d92490e42256c32e8669019e073428f8784881713044758147081612e21e8c6d1037616fc2de930307a10b0614181590db21b442d882c122f20b648b782eb11321bdc0d684dd05060d2c42e888b111222443368641020646440508519101e224c0bf923f026a2252160c2830da2404c42e412da2d6023c47741278296125437b810904fe0d2c0b9810102b21b4409381bb18ea0dbc16c833f02a204b42de85c1058243fc2f989d913a2268c05081030c521d044f04629898604c449a45f38dee12540a5833f063a06b426784f30ff61fe43c487430baa17cc0958bc88be71b64910831b053a41cc390926313390b062df82d9092a1bdc0d686d90dbe0bac4998929099e43fc27982ab0ff64c843f08839125617cc8f59254825b052c36881bb06de0cfc17c831d18ea0b6424a86f7035a13741a585b113ce24c4267930309e64c244d087fb0fee03ac32081030f1220e4405865d24920b0433386690c524b3a093c14b050605cc08081590da245ac09682d920020dac8b7833f024e43fa096c5c1092a1bdc0d684dd050605642d8889922de224426790ff014213cc2ff87fb0fee20e43c692591116049c4448641025a256a3bcc51f0cb9049e36886df05d60aac844818305a50426080896b021242d408088d7021205cc08081270ef21e2e170895c8ef30d1c2df85bd020204240ac815112ce4c7c28c4347820205cc4b6412782b21b440938c7505b205444b6878712cd049e4b685bf0b8216f437b81590da21b7c8b782eb158e42241b5818306660b4c400887f12ca257c1f3809b068e04bc98b8be312d104260808109024e124604788d687a3146491091252629049e368810903760dbc63a835502e604044b6812702960c7416c80b702e604040ac833f05e607bc14d87790efa262c17c81a10dee12544b7895d099e43fc08184f3261217fc3fd80eb054e36ca093c6d103760dbc63a82d9260625ac4b781a1092a05444b386f70b7e052c0ac86df099e245c27983d121fe1fec39f8839264225a431f8105024d04260b9810102120b6417086d106d642240db818302b245ac4ae86df11950f46994833e821305cc0808491021245ac4b5896f10fe125437b84dd0b821b442d888d720262574320896512be4b8493987f6821312440ac916b131645bc0f7887f12de125437b85c1034216c4267895d12ca13cc87f83e701361fec084878b10ae0f42248c6d114761244368885b036e422446ec2eb22dd216e0ac86d10dbe237442d4a3ba2d6052c0ac86d10dbe45bc46ec2eb21120dac0c188cb867e4ca4169485b90b60a3c465449191ba221c0db82eb2111054637b8150837f163c120417382024bd20a8c495035a133407790fb09221fe40b9874302a10406368810122724cb2080c1bf0202170c5224a05a09619820dfc295037e0404368932d227228220dfc70b0202170c0df8a4492e7095c6b541bf820206fc368913913851d062059262837f04043a081bf0da213f23a0c297112d0a46205920f0c49040608085c3138904060ac8101249e0a542e1930505220b64170897313d50a460808ddd052a0a4499680b704ca1d0451d89ea8e8305640808ddd249e0a542e193050b8e172c2e686df23f24bfc02c9237020a2812080d32d092a))))) (q (q (q (ReplayFast.packedGroup 6 0x154c2b54ce7a37218da63ed01319ce31f2905c9af0656271a8f5c5150399335e66b8ed91e36111c69551e788863b528a8c50d0a2616ba851c067008a012c1f0477387d249b237eceb52146366a34ec39f009e1d9a18fced91e0e10c469541a383460cbc34e4175a0063b020b7c6d90d9a17e20b5c281063e08c437e85b502d609ac0b78175245105ae3b990990f1e1e64181816b22a1474e2b38569212546f6020800c8bd300fc2ef851d042a17a2793c0cd01963c9a1d2c52d0749409e0d99026987f163c61f51998c8a4c72390c2e10e4146463269300a30719ec8ad51798c9a4b128bbc55d24e9451e19a921c895b137c2564bf980962fe288bce2d03e636b250bc5ef142d43ee2b18a451482130c48250d989061282851c1f71c41422e2cf906906e9206e2cf87cb103541ae4b486570cb23c7a1d5cb9f0b0601d41e383aa9da3004c00b80689d9f3b3c1e38ed0a097153429a856ea02731f421d843d1a6140060258ad89ff715342e74ff390a20b8c21e84231ac53f562aa83d3184d3d9e0248db295bb14bc56e4cd799ae34c42208d1e99af11142218ede97c73ac47b3821519ad1b0e3618be29e6f0b9c49c4c3f8aae30fa728ccbf1d6a080c7104de38a4600fc4d64ddd99e636de669820f1b5d33b6728908b19d935ee4a1894907ca252a4b5c93906522342415d151105625aa6b5c075233133662968d589953365c6c2842f1b1929961338a648d871b0c972926e9933082c64e4c898a5a3c8210bc217195232646448201191d32a666c820d03e632a266ccd6b19b1085e6db821703fe082c6bd4db79b6e35c41018dc49b6f083c0fa8e3a9b67155c0f44d6b83ee327a6afd06b0a5a14bc76f4a65840629926acc1f51369353e303862c9a9b39941288f1299cf3c542238d2898fb3b7c76b843f1a3d2f8e63e8cd117c6323263ecc7d21b235ba63ec20f03ea38b2606ccd1041a32325f1c20f03ee32725e4c6050c592ede5db8cdf192207dc6504bb7976e37641018d72976f07d41078e4887571efc1d5491d850224725a8ccd3191a09446564a3b946628841f28a30945b333471481f51b51286e78082511cc1285e2a6909c93eb39a4764824f1b59279e11b84a093c7102c08080c5151607324e8cccd1b52083c78849cf99ae37040fa8e36937312544a449b5807a26b20a8c27102a126b60108f37038126ae01f803d1c99269e01f803d1c49229e31188a6933b33847d28ddb1efa008c5a29177228d266e4ce899a934b36b473482511e39268e72d82511b3d26866d082511cb926064c088f5064627d24cfc473093526767fd8e6b049e36ba1e8c1ab07a1266e72c8ecb04a236724cad0990b712606194831f11e525fe251925109410f460d683d08cbf1be432f83608f0b06ac173863f0f09255e37386e512ad25f66af842f1a9d25965048965141525de297919a92df1bf41b0496d89022b9a14fc0cb053d25ae37e85ec92d33ac478886551e2925961f28a0092c306cc37f84f72102487a4afc3b107b9257604392f692b7378499390de926b125448149338946102425048e3890a238a495c3e71401197e585865e91f3416411341d580860752477c3e7130d23b605c921291cf0b1411648e38d7a2b9a46fc22d0596089a46ec885044d235e0d984f69117222c00d47458dce1b943a2911703d91e56116822500561e52461c2e11331229e072841a9137190416e8784910b00ac032428b85ce0b8444d4057872a015a144c5ef068d0a1e143828911090a1e453828b050e286a453c97f05322652144c8a70512230a466c495092628c2465c0db08b92266827814d08bd19c667386711ea9211e2f38846912f1b9c37286df05ae0674445918291230bc4112488b8dce1b9406e92d29113050c6db487f85a6086c16b485d89461c3a42dc029004a353241ec0e10c75200e37c835c8ff33e5c2ef8f948fef0b1411347f181520f723c2c6f923791dd605280568e8b014408447419faa179c2f18ff28e7b271c4e184c113811c6e4cb870e8d77124c2468a2c848f163c1234673a012089a338c11b1ab119a659a8ae68ccf14cc98246298a6a4c122f9c55507310c1e286830689e7005400781df203a015a248c109044d123e5638ff88817060c99143d1834223e21a3c53126090c1e28785ce85ff149c50f42c18db21b7c312840f0035042637386d90dca1b44084429180f201dc0ce427f8066024a136c0e1060e0ac20e6c04f073905462c78242825b02040ce4109a1c607b2080c18123a502860508101021226da091c45f08ce185c31a40cfa2ce43fa050c12d011e056409680cf22da05442de8101039a04b406780a10246170436c86d10b564c94225845507861ad40438af90672051c07f41cd8b564be20b6cb511ba2092c6c540a1824616f40508281025a040453480f922da0734251922102d9048e09180cf825a028414080cf0212023c4714151892a05420e6c4950926285a0abc3c71401033e096916d01420a04067817302ae26d4050828102e626e424a828102b2054c2ea90ff13661d044d24173865e26e20abc0cf01420a044da82811362125437b81a101de43ec2668c7c81430d1c096815722da02820abc12d020212440ab85ab025a17dc2b091810202262c0d085ab0db21b4437b849512c20b9c194835d0f3a20e435786270cbd055e0ab812d0202) (ReplayFast.packedGroup 6 0x1ca627184dd16860fb426bc7cb0f81000600084d70a6a14e439585f70bba1ca2395c5390a6a2e5c2fb85e70e53138c26f84dd145229144f48a4087ab0f540e644d7800214d458d853918f61dfc27184df09ba00cc1de8c6d185a1a445a187c50f821fcc3e584d707de052c05b825100da2d92364c20d0381000600086c917ee14c45fe8afd04ae2de2364c0010efe2fcc2f5851102fa0efc5fe45eb95fa2f945bc851b89c6137c26e85e707da1f243e89035102e0e9c2828a828a0f1f2c1f7417d89c613742ee87d907da2fa43e487cf0f661fcc62f815517c2111421b8ac116fe2fb2000c77f02fa00021c6c47304d60f0c1d880368547138c26e933c82fb146c27184dd01761ea43e583ed02fa158c56e426b89be138451b417d89c6137428d80bb0f521f2c1f685e715d902ee5cf837508822c5a01bc4e309c2288a001c7b70f661f0c3d383a900060de2000c77f000200dc29880bb02f9086630382a282fb146c8508aa514fe00a485640bb8f5a1fcc05d8aa5153611040aa40bb8f4e1ecc288851b09c613840118b0d017610ec220844718b2311c5688b7f2652304205dc7ad0fe6146c05d8155173602e45c640bb94f24c9405c8b96806f146c54f8c6d08822e6c05c8b92800300043bf401d89be28ba000c5eb0a36138c2708001006e012c00e83750f4e1eb43d987f3071a0554608401d8002012c01b85eb09c61384220801d0f4e1ecc1c687ed160100765cf8b16800317ac00080bb0f4e42b400e80648177000490680ba82ef110462c40bb8bd6138c26e80bb1556415c3d487cb07da178c576415589be137455340bb8bd64c945de85e300522e7c3d8825b0f5a1fcc410873b2042016428d86c909be05dc0b8817d09ba02ec39687290e561da43c490990e860944135859d15ba2ad422384d30c5a0554283860701e21c8400482e903ae08622f5ca79264a2ef402c86c902e205f436082970bd620a439880ba961b10bc6004a7997862c6a000c0b7000200dc02584e309c2137499283ef0f921ecc1c68b00800302dc28884e309c2137462b843b088e10bc53c932507de1f243e587b30f5242b4000838d16022aac5868b7f162529e605b851b09c6137453c932306f1315e05b851b173530061bd912d07fb137c270860507f929e60148a79178714c45904b9b89c613741f787ab06e929e6013801d09b629e456b80c30182035c597c08700351f6626f84e10c0a10ac59787d907f92cbe26f84dd0d2210ac2694b2380fa006a570c07b00351fb601484df09ba1fb41be87ad0fe63044553c69109a51fb62208c108eff2cbc5e1877f18fe2c8c1098b9a8eff4c846008c57154e00bc5978bc30fda2b8429a877f023e319a591d32118021fb457084e309ba0f0464285dd0a3a0fb43e9875d17822c8a62bcb2f17861fb408d8ae0986b01dc5d5c07d0ecd2cbe9908c01165e1f2481a83c1190a2d0c1de8c349687138c26f857b074d2cbe597933918fd2cbe3f68ae1165e2a9c00f84e309ba2eac0f7821d17362d0c05c803d07de306e02e87270fa52eae5978aa709c613745d587b70f9a4c7c1f74baba642300429a84e10fc215c45a1855120c2306a597d321180200bc62b87c90f664c9c5978c7f044201a2597cc570f921ecc99387d1102e1df49908c01005e1fb45708c5f18360f0464285dd0a3a2cbc2b281ef00d12cbe28385451686086c80b909f05762cbc5d54c5f89c613849574c5789c613741f780b726722b9463f477f8782321427184df07060ef420f8449186a315c2bd83a70efe137c27080cd07fd1fb63f68c8526420f0460047eda642300499d8c7f0a6a4cb461a80350706138c26f857b074e1f143ed93370fda00d427084dd083e114463b8c5709aa0ffc0a58c5ea67b17741f6533ba64230049968c35266e1f2499cc4e309ba0fb42f38b9aa66f138c26f9035074e15ec1e08c84a66b036c00d53338f664a42998c4e309ba289a997c70709f14cb699083bd18014ca601f838ca64b138c26e9324a64f138c270803700960e3460d5325973e4c8e3d583eea6432e6c59184e309ba2e7c5de87a90f960a5c1f74bbd89c613745de531f81722e6a98ec61105494c26382836aa60315ec1d652cb837e4b2c3b3435f85260d7a97ec05525f93ffe7ff81eca5ff016c44752fd8aba0e7297cc649090148561869214a5ef144c2878570a5eb187415952e5938e18ac4de461f8c3e186c37552d38c8a1bac30f8482977b2e7c3d583ec9777435c2a881cd00aa410a3d5c7cd0f552a0630a86130dd51f8610e91008c1b19f418d435f835e0cac1af44f7977a2eec0ce42fd8dfe06cc1b0879d107218fc33087a10ffe13dc32e810525a60b9c31f86ff036613741a283e50bce175c53b83610f3a1e6439f87e110162a0423892550c1a12a4066803f05f94b4e17386ff036648dc92085e7239d4b3e298856aa58b18fc246866092df0a644b752b98b821c1c2fd465d820a18fc37c83610f3a1cfc3f0883915024954219865c88e304142468470a4eb00cc94d51179e2a3c6c21a8ede8dfb1bf488b820d040235ba939c5590dd549be427856aa4db483c2b95259860209f42e685f2a4a3006c886804904f938ee0f882051c75493e4e2888f07d226ea39bc4670e6e117a91fc5150c7148a6299856b0a2a23c290ec69d07b5484e7698efd08863492907c2232027)) (q (ReplayFast.packedGroup 6 0xf82001c26b07fa0ebc135800309ba0ec4315840514610ebe395826b84d613e424b800309be27a4517426b93d209aa001c003075e107c24f84f887b3189c18e880309f21e742428750876f185430b8b30875f107c00086370006000426f84dd09c2299c33d841f076241b430b862a8007000c151436186c22c2c32d40378c6e0002001c3af0762000c0c6915713d2066426d80011502107c4668633094614ec29b853317da00dc63143af8dbe000c0c983d9090612044f492c880070a8c80a82a30006257c23983d30c550a8e26f89c082ef14cc31940bb8b920e4c1f04003800613e41fe401d8a6e1fb2001d01500060ec400e40038002000c30b8a56803b000429d8533003a00dc5f280bb17ed00de01b8b43185a2c142ee8bbc806f40d43d387c10f960a8c5cf8b1a803b000429985371866146c63d40038dbe0ebc23f83d307e5000600e83b709f2000400e8037076e1da436786830e5a1dfc27181771441000600e8037076e1da436786830e5a000c000877f09c60e0c007803509f6060c24090d7097a2882341c68324311da627184e114461cb61db89e9006d12f662e843f15ad10460a0801a82ef05dc21d8aa4876f138c26e8a27006e007400084bd0e56104452b872d072619fc28c83b723dd1cb652b83db07c20edc0c992f90a311cae27084dd147112f601b83b10c5600da1f9c18b0326210c25e43af88fa11ec0c986df07c100de26e83f309c2137c51b83af003a00dc23f8683830613ea1d7c01d0d9e13e201bc3fd003a000434183af09f213ec36786d10306138c26f84e1146e289420384810ece0e4c01b43af87fa00743bf84df09f21c0c1d74683803a061427d40378766146200ec03709be137400e8a3e87db0f6c1ee86df0513064c241401d87da007434180370e560a2420f899e8e570fb400e862a8d070f6c1ee86d923c118ae25a84b70db247b226ac55109050fb627184dd006e2732144c03709be13744ee803709c613744e6801d05120fb43b383db031a11cc25b43ed803a0a2436c9159006e1374518428989c2137451c8037851209ac00e89db006e0a263bf83ed0002000c00e84970d060a2426a862b0ece0f6c0c2839309fa1c1c2b542898efe0004001801d092e0fb426a9305051217440508b7d172e1494396869117191a0e26d925d09aa0614395868307521d9a341c4e309be289233fc67f0d0614621f6c003090a125c38583ec8cc317043b343ed8d8e138c0b886c11442280c173866107da20fc02c879706c202e48b288ae8e5314b421586951791007627084e3003a0ec4511801d0762000c000877f09c61da4636872909aa2882394c003080a1ca46254769803a137427183b1139a00741d884e3092e288426d80010e561dfc315c4e30c5628aa395d25d0e0619ec0c3931924dd0076242826b07fa125c00e870b00061dfc26f83af140e46e4173890101de1b1c0b8817b0d82281200ec49700391ca6001877f0fb20efc63d45eb81520f8226acc6d088211145fb928115ad134e982856b0aa20f821fec4df09ba28fa1f9c4df147d0fb6363817102f61b0482643af945e18ac52143a98b824c121d3c4e309be137452a849714950e362a786450a31055638085f8817717743944003871a02ec00185dd0efe138c26e8155074e107c2248c4707fa1da43eb43a7817605540018001074d055600185dd0efe000427184dd07521cac1f687cf0fe6055420f8445070600d455543a980021dfc1d4841f088a440c53d43a98efe147c00185dd0d221cb41d484e309ba05543f787cb07e602dc0be83bd152905f6017919681771dfc00180bb17e61dfc00180bb0fb22fa41d4838d0bba138c26e817d07da14543e992ad0eba2a243f48afc87531dfc00180bb0bba138c26e83af07522f821d7c0030bba000427184dd075e440c1f687c90f66317c547872b16010ebe1c680030bba1dfc27184dd083e112440c87c907d90ea662f87b70f9a0fb21c6c77f0ca60e321d3d10315361cac58b438d98b21dfc00180bb17da177428f86910e5a0ef46124375806a11441c140bb8a3e0a8c3e587a90175000e3bf8a7f00062ff41ba844118e10dd628f8bfd0ca6318c1ba87a70f661f5462f83fd182e0e34628400394fe0ea400183bf0bd5000e1df877f0a3e138c26f84dd00060dd43d387b10f5a1ea43d987d50eba1fcc3e58c5f07fa0fb42e883a71852301461084d30d1245449568a950fd22c121d3c4e309ba1dfc28f800306ea1ea43e583ed0ba21eb43f987a7206a000426f83a7075e15dc53c85af16be1a2426940038a3e1104223842f18522b44623800318be30445bf85150a2e4ab453c8a9b16be42843df83ae8007138c26f8002875329fc3bf84d5075105de0bb8bec954b10dc5f943a9877e194c28f84e309be2fb46128c59088200741ba91530f4e40d41d483af00de2b145ac44d594fe1dfc28f84e309be137420f83bf08ce00c43298bed184a31641ba8b9b0f4e1eb405b90350fe60ea426a806f0296024a54fc14b00d929fe1e08a7e94f74a0453d4a7f877a30cc28dcb970a362c8253cc4e309be2efc91091530d722892414c033070520663d987d518be0ff460547ed8b1214623e2c7cd0f6d1da63e583ec875f138c26f80750b060eba3a1c70320651cee38184f88e5b15ec5a188190b3d1cae2ee84e309ba0fb43e9875d0fd1) (ReplayFast.packedGroup 6 0x2e0a5cbc00118712e4e1a490ce971f0b64835448f8c8e123a5c6c515262d28763238ff88e8b083c6f145578aae1d1216dc2db143907fe28d8d6f1b3607fc6464b7f94363692411c5270b3d04d609a882296fb02a43b347718e0642122dac5b50df642dc3b882968533183419c41af835e0a625bcd1d51bb501e61a881130c9a21fc545807910792dde2978d5896cb154c10f90e496c311cc1804313862e0c4c2c992208e2b1c541bc4b5f948e2d6648184c9147d2bee29785211b5921464ea83eb112520ae69486c51a550b8e171885115f620aa033c02f00cd2d5e21d84251f5d2d5621b843508423ec25a7c4c709a213345374b438236047c666446d8dfe11b259fc21f0add146e2e5851a964f40d46b5496f8dae1aca46bc1ab12dd17b614991be852f0fac14b85ec88db11b446b4b23835a3d92590c70518e92c6e72b8d9b04a23ada1afc6f106be420497042e585ca357258cc7070bf10a662d98298962f0f6c9354b13a1820dda588cd8f1a9a36a2586cd8f13352c2e0c886ea83a300a429781d1064d2c1e29792c0960b1ebc5cf4b01a6661e9a57ed24303e232920eac54b03a91c764ba871d173d20ae6b384311fcd1bf641586fc95f712147f94ad386622b4a576c2cd03d52b8638283332636437a56ccfe31f6610bc7f84ad78b820f6a569d00522252b468fe8ad904f92b0629b8a8e8f571eac1f841fd9bb207f46b94ab78aa243ba55ac04b0c852aae239846492bf0f944a1482b9056476c4af4aa78b8240022c2c5850b0e1baa54eca9d127d2a9624a810305c249024edc9db06dd2a764228a9b81421f6254ac26f23622b12547d0cd0a32162c13d401d88ce007422f4a89827206d40ce8085203929fe2c2858b229529f628792d694f748541b286ea92b3254c1f3895894f303948284a67887a45f2529c617083529466a28a511a8610ec6a44a51887a10fc7bf47f9a0061fe2527c243047e28de2c983169423012c0158ae0941f283c0fe82091af9283e70881f11ca9281613e904302b24c3a401c58b1005276e0c2827c939b009c1bc499f8a42308a4afc82b1ae207f46e248438e0217ea415c2091c75007630b801c90331b3c36f85fa90072b14120807f04f91fbe013844322351fb6827905a8e331234082871908e11f66053827c8faf02a433047d3836247423e3c5ab08df1c0488a43cf8c7e123408283e90b66026c1e787c708dd1f3e326919e8f831454288856a8f7f012410f80688f6f076413e472182064b6439047978b820e541f0477f847e02b49654773a18a18d226dc4db0ee6318226dc4db0782137226dc37309b62c445e9877318c20d4c913824f16ad1dce3b992a716ad1dce1288b108ed346f4540475189d2469a3a4c5150a2215c2396c41f01f2335a14cc29907d220aa206c1130c9a416c16b81d905ed05060a0840d096d1cae06b80fa8de700b499a46c78692040c3a546c5887210dc69846c18dba29f40fd8aea834b1bcc09884c903491a7e04d8772817b0bdc16a4099813202f2341c70906d5196e8a8909c8c571c2463a412d847e01fc09645cb83e607d465f451b99323882092c1250356473a069c0d32639138e289850f0ad5137e36c831689bb13745fd8b77049a313a26ecb7709ba4a941258b4e89bb2f1c26dc34f069a4a8c0e2449b88ca126a10cc219163112f6235906088230f1c2358a22880b087c55b421989be104410c8a9d080a2fd429786e5033613a42759227171e09f4103910f182600fc50f80b9187908662758219182613a455c4219843212f48de800d03ee2c9c2028bf50a5e2e7c3d387a920421c4c4ba8565050a2e3a25ecc3d043214cc2028bf50056137463983bf18560f1c5cf87a70f521ecc3e58749167e154c024821f0ade019c2e880b707e1086610c841196c209245c74219843210165c78257078231ca10cc07b097a2fd410c8ba5060a2b1426f4219843231e4202841109be31345624219897a31e4372819b03122b4c26d800d09be162c03d8167244e2efc8f1827d05f20c141e08ba517ea031410f9131173e0aec3d3877d043113862968b071791136e26d84df98e6137612b8b8e89b72c9c1e08bf5187a00a45aa8b8e897b2f5c12a8b8e880b033406584048823181c3028405974a2ebc62444038de21a7a1fec0cd08660f663028402874f1c242fa417b827a05c60dc8168824f451c09d816900624722077c0990e9900de1a985cb0dd5000e87f85fa80031384360817b02e2137c27186c70002189c00183fd024e00dc52783a707b2242407782e70e1628421ecc4e3006e000c26f812707fa1384527849719ce000201bc4e300060ff43858a0107b2101401b43d987fa104420280010d8e05c436087030cf649740c08afb0c7214dc35a82e707b11046202849f024d101609383fd0006138c270849714450d862a88398824f000c27184df144a0ff427f800309c61cec25e84db030210441b08405144228ac0938a0089b713ec1fe44bd8006138c1fe8b2b11f50d861fe873b09fe000c00086270d8a138c0b886c109c2283c529832d09f21c1c173836114a1104625c86cd09f105160a28410892700ac59140ef81de124c91143fd80064cc2151c7010c65000e15191f100050d861b08bf110050fce0dd8368875f14cc2b543618002189c36381710d8217742f18360851306f427d426b8512))) (q (q (ReplayFast.packedGroup 6 0x26ce00692f492a3003454a4585801a161248ac00d14f5244e0068a888e570034395412d801a04b201bc00d006d244600692d2921f00349374291801a0a4230fc00d0c3d242e0068a80921300347ff40fd801a03f2475c00d155d213e006884e91870034551461d801a1872460c00d246522f6006907a81bf003406f4895801a3de243fc00d2349219600690ba84eb003413a4841801a3cfa3f5c00d10811bae00690e28dd3003482a46e5801a41da2fec00d0bf9035e00680d68dc30034375419d801a067236dc2d915662d0460646d3801a14cc2fc926e8c3700340ad85fc8adb1ae48e6451f878e00fc60d83f089ef0034029839c89d7003435086a70b4a438c28c42198a2a186c16b887f22c50036006821889d300ac56a42fd85ce0bf2273c049043e457a272c3eb12a1108628a85110ad90fee2ee8a48866f168c2fc419b977207520cbc2330e19019e29b88648083003c8f9400d832e0cdc1fd845b00ce46f40068041083e066c57a8bb10a4607dc8bd419b80ce0fec8de8197066e116400684e509d208040cd43fb89ca13a4250804100ce1fac0064197832e1084033804107f6003419b841f0a3e0ba432a87eb164a11248bd8c02832f0fec02086e1032e019c8de81c305aa230a1fdc4e509d2128402083fa83372b9c0cd44c18042082c270438996b2064626784c111d5019e55d806683130af406940678082065c0c486d321121b8403382d50321066e1c48b148323066c0cb84e509d206240c88ae7132e13da1fdc19b032e1394274818903222b9c27b4389866e116c19b841f22fa2fba033c067043e0e22033d1010a66019a1c4c1890dca066c36984e509d213ac06283890bf249ac5738c3a871314c40cd8189018a154c27284e909ce13ac2b58ae70b562a6461d8b89017222cc45a84c1117101061c480410dd21b6c36984e509ce1cf44e189c10d66130c0b388e480cf0cdc288853507f5010655d8389066e0104006890907120cdc1bf87e080832aec03388950712070c19b841f09ca13a4020846708c22b9c45e8baf18d22a645d08427250a1fa2033cabb0712070c19b86db0da61394273821b0092230400691bd08ce019c492808f0e7a1abc2d590fa91832304484c4670a661f82460c21b07022b5245ec4e509d22b9c63486911179225655d8b1509ca126458446e983861ba436d86d317ea46f410e913e90cf009c58980f090cb162c35685ae90c7023c07b44c78a5a45ea1c4c6e503361394274827d15762b9c1c444c589de11ac51c449989de270a005d30100160f62213c52d1a9d108619b84e509d21284230441590ce218c260886487132e2458a8b5b04ae489c6324337912a105427284e9066e10b42108389093214ec9408acc87130e2419bc41515920cdc2138beb088603e45654427882a2b2429d842725022b2a213c41515922a4421344158da61b6c26284150d5d131619b84c5149a2982262c4e509ce2d3c26384bf098a2452263c4e709ca2d3c48884cb121d105619b84e509ce225420a84c711822d3c26685ab14d923062738900898f12fc26284c7122a16ac4894415912a13942738415098e133451f4415912a105419b84e511820f9448148c189ca139c275890b097e242220ac8c1186e2afc6208445082923062158c40912b0cdc27284e713aa274c26188e8866f139427389c9066e132c1fcc4c513b90cde19b84e513850cde4e4808f09ce12fc44a84bf09ce13ac51283f9063a026c1f388c1097e0fe427389e1066e26ca4e4ca4d011e0fe427284eb13aa27244d8833713b1272618e86ff13922d8c4494a4d89ca27542738a4b8982274a460c6ff17bd10564608ae30856110456584151585230621b8acc917b0f0463243f994960fe445e84cb097e139c4f048bd94960fe445e84c113b122f627389d287f3292c45e83f909ca293426289d4917b22f40c4819102d22afc61b48bd9496023c27288bd149a23044ea4a4d89ca139c4ee48c189ca131452343f989ca13a42738a6b14de0fe453148bd89d622f425f84c1149a0f9c46048bd89ce13ac45e83e714b122f645e84cb118d292e0c4819102d22afc04786db0da6139427586b50b320efc2d583c114ba49ac27384eb17a2307c5f38c371612129c2148a4b14be22f412a8bcc94bb06440c486db0da61ad41e083bf02d22afc27284e71646307c5f38c37094e10a452e4b23811e1b6c36986b50b561394275926a820b041459143fb88ce0fec22e4b5b97122d6c1248b148a3f147c2918b24984343348ff4c178b4616a428c4c13869a1c2430f4c11891a288a605c16500d93016112806a980314ac220869121fa0df23a7c74f021a11f25fec5330bc12fee246913697ef1cbc8df4acf8a6216ba029c053159d068e26481a297bf0a4c5ef4083810616541214bf58386438c2a991bc97e702c400d435586aa4b9c14980a710e12fc68bb8bed8d724bf25f4c3e924112f96104852300422f8601f80b919fa2382229c453252d1d3e23d8b350c8a0ad21c7c74f071d2f5e3ba801a97a71464420856a978f42ac0ea4b3f8aa62cfa5e1c55524e52ef609e809122552e363e583f096af1b642fd4b0b831e2c2a196c43716ad074621481d0834b0cb40d247698dba1da22e5c1f10b951b2629186c8950f101c5c646c1950e1b023cbc0b10f2d2e963848e70973701ec90a4b838002) (ReplayFast.packedGroup 6 0xf667eb8fcd1fa61a441ec4005898a1d9493d848f08a2115c0c48b23043e07bc20f8257077a0f042968fc51c9e3f1c302846b000a41823b2c4c524f6123c22d818904ae0f041de8fca898b49ec247845b08ae13141de8df50cae37c2262d27b091e114422d84571646087c20f8c810eca37bc7078e05098a382a3b2c3c10eca37e46f58e031af238341e386050086152c2bd8525071d1d963b286571bd11d961e087650cae38023b2c6571c1235dc394c54b001513166ff8411878e1042247c18924f61314224848f1a0e0f0412b8d60891f320493d841f1646087c2628455077a123c6858d0119ea343c681854b00160f04686448f8312123c01783c104ae095468b806d15b6351c0af81650b37219403244c59646087c0c4848f0eca166c1e08781005e1ca4262478183de33d46848b891a0d104620884ef1576289a3b2c59b091e0624591802f1902354c394c21f04421ca43b1c37109f613e40c286d10e0e09f48a7472999022b1a2cdc1890b3634241e084c48b372ac40c483c10b36195c4b9459b8cae343a247c189091e34141e082571ab5126680f847c891f0624640927b005e123c976844f05120f0404383bd0932062c25b859b0e52342c6808d071a0613bc1e384a714a91ca639482571aa91ca612b8d611aae407c208459b898a342224cc47d09322b9c262c2571ac912666858d011a121314683448f891e0f0424c8b230312345c160c0c3010e030402f821f24f614d401792a70c762b2c59d8889033a407c06e859b0fb20b04866459ba442144c250916d0ad51266591821f24f6107c6408d0b1a1a340467a8aa90a96030404383bd018618ec68180df0016341a247c3c11a1e25cc0c4cb23043e0884640927b005e123c0f78a911742126422b81891c52388432b8e308313114422b81ef0a6a062215ec52d0c0a00120c4c28903120af4289856b066e1b3c23d8ae71dc63ac417081d4857b0a2439482bd03aa3b8c32b8eea857b0a2415e859b1d360364431459b8b362b9a394ceb11d6613bc923859b871a11ea0c4c7650f76166c0c48eb11d5212f4757459b9e2a3bac25e8f0c83131d8c3c088210cae36a47878f050e52062476290631d3512660f78a911742107c29a8d111a42346c67c8d310a9614b424c828922da4604224856b1a4e181417081d50ec640944108bc922a2201c2cd8d2e893334ac5d78449093234a25d7ccf91a62152c02181ef083e118469392c70c0a14b41c880058f7a1ee43ae87db00092e86976845b089e34a46888d211a36349c5c4c46b05c22f1a247d27b164608842478a90958f0194573804708f92a467568d2508ae116c77d86571e05001620080050381142e7548e211d6e152c75c850b1d65123e2478b2309da49ac110927b190214d4017806520b22b1c5ad8a910b460cdc367870111c620246948f1308b63c3c3488f14952313b45488ae71d622dfe173892a96b749ec29a844909422fe4367833707192b1e82c802f00ca2c8c276926b0442320493d8535170a1a0c1b381b7066e2b1c22484a1071a2fe2563c53509da2a4457380411a51123e5918221190249ec29a802f091e2b1c935856716b62e14341836720b2060419b8a910a322b9c694845121063c3c78288b30772129c7774b5ba4f632045918221158e2d6c5b1c2e714112d6e0178eb11a363aa42288eaf08d628e423e811100c92b1e5918221190249ec29a802f09fe13ec27c8abb00ca41640c086cf0d9a1c1c563856b0a262d6c22884b907720a2c7588ea91d5e1044755428b85160b9c50083e914152d6e6948d1b051630441f482e71415123e5918221190214d401790231a362d6c385806520b2123c2b5854f158e265a247c70b1a36159c38383370a32123c4cb4b5ba046348451383c7077a348a591c06b16b60a241e0923b1902011c544804500922c8c00a92f715ce090c5884b5ba47632040238a8916b315cc8b684a0866f16f419b4b4f9d6237040f88e369683420c1dc4a89a4f614d454485710892153c24143d98a5a13845e48005105a1f541de83d9094e3f0a592cdbd1d5a07c471a4b23a086412c13e4b15851201aa589c1f9040a35d2584ce8f16fd27f630e82b493f316441dc48a1914227e41f389fc93df21c41f3894291df22741f389ee910723bc441492b9256228a404c8b914560f9c52347c38cfe12ea285ceab1d5e002e292857b094e1814404850b0f861f6c0054af5869a1c244274ae389de2d7a566c9c513760f944e14acb810e118406f801a9593050c561c13f00352a6629a8abf005e2a6255fc5c1260d2a2697c8a88957713ec27c818324cd2ace08580e6955f0efc3eb4aa3836a230254cc5eb2145257e4a58871129217ac4af4a958d9e1b7c2a792e895230e3435e4a898a6a15c2540c305209d29ee028804d033921360728623057d0a962238025167a1eb441087a70efa032c3038427109a0a92537c20f22f929ae013837b0f4e1df453582bb058a034c7924a6d888e45f2535c21b05e51e9622387a521822cf2531c15b0339298623f810d01f5297e01685fc92fb25f452f8d630882352a52fc429085635424bec97d1ad1297633e83330d6529662a98b650be21a1428c86470dc129361a682cd05962454040819c947f067409c85fc944b1b7c2ac8b7d073900360068c1280a7003402949dd801a2f0a4e4c00d17a5)) (q (ReplayFast.packedGroup 6 0x1e495949a18e2a0d5c6c1824d1bb6123c3c089a1045925ce82c921a91c3008c02e8b270e3d223629088e1078e2c9c4084715891e0d5c0fc824904ae2d2c741888d0a620f0473a852f13960fcc38a8223195e154c4db85ef0be225cc97e830125661f5c82d85890c3a146238ac9cb07e60d5c12482571d062234273816d136e385c1e08e75005214bc3dc8e77077e39e438a8b6693970d5c12482571d06223424787811343088c2a991c10d064b3a3c0c02b238243443c04973816e31bc73b488d86ae123c0fc83d9045a0894024888507e626dc12482571d060f0473a8e81014217ec38386591cfa128c20f917c90c71a1418c47b9955e32021abc35707e630541ec46978dd607b21abc3570d061a5a1abc24b04aa0d5c12c8d95229e0dc41b4836b030a1b441df8d8b0ece49aa3b2c5670a6217c443f851886af489c1ab848f88b60fcc973435780f608fc9108513261a0f6412a82590106123c1f9823d0446326c1ab8031023634321abc25904aa37cc1ab8747014a077c02a83e31bda37f41e382e113d91d1e00d81ed027e0aa4189423d80f608fc910802b00be2224189823d132d1b4e06c8168891f123c34bc3d906ae2232247c07b04b209541ec90d123c6486c686811b1935116e4378683110d0f661ec8255049609646c092271b8d084606c801a83f30f6410281f90422084c6b98c9109ce37621eccdb50492095c73792271e650d9e34886971d990b065738b10851701143a34119a1261aba002c6830eca2e12000c11900020b642028005051618ac8b6838f09410a2e08c802f051646243c0428b823200140178b5b00c9001600280e906ce046499783d907822c8c00082d9080a14d401782c120b2116c14586d285834cbc16c862b05822c44573838fa2f2265a1b3c119265e0f042028c8124f614d4017844f091e2b9c588836700da441c9108517071d0d9e1e08119265e00bc640927b089e123c5738b1100f6000416c84050a6a023c1b343d982320f04640927b005e0f64976844f265e123c5738fd71bee095c77d43d987822c2403d81191646000416c8405000a03a429a802f05820d9e22d802f00da0d9c8d1899686cf01ec16c828b8fea2e144cb423d855208f400d411986ce14d42b5854f0c520f0400082d9080a00bc08c808707b104662b5851305b20464442828b002e2c248ff922086cf000416c802f06ce43441f98781a0b2024a1b3cb2310c6017c1a685350ad61e0442783670f72000416c83710a9e0014640927b005e0304043863b01be25cc250901f090525ce074834d0a2a14d431a8aca90c70d3429a856b0f02213c1b3802f2162166a3edc14509711e0600082d90d9a1e023dcc00105b21c14984878198ea42243b2d0590fe91d8e8a8856a8e53159c60b47218c5615ca369d26b05b21a0c33fcb7f16c5131633f84b4891f11f423d81950d9e1b5c36f86d288b7407416a811908231b3c36f85f882330464023806487b345cc4cb411985aa153c2b54001800208842b9800104420f0429a81188747268477442bd9b56399c1288f18823315c42a6882705ed0006640800103de48ec0238a8902322d640354119800207bc91d8b151902011c544840515ce2d3a005ca95090500061de811900021014002927b19020af40058dbb1d56095c1e08f4e80170f040058d711c7a095c710400b87820f1c2a583a30ea60f346e18d9b0016121424743cd8a5a2f021d1c7b316cd002e20f8dc71b86370400584491b7d0af675483c10579000620283bd00010e3e19b87010c69000600081199d5a36f41e082571eb50006640927b005e00047548eb91d563acc976844f1d62104475740018002001493d841f190200bc1c78f511e7238cc5da8f4d25da113c7a58f4908d6123c06684bd178e0f343dc87db07fe203425581190e410e3e640927b07820af41d1838f08aa372412b8f728747370c12b8f6c857b0af46dc438f878e123c0c4cf6904ae3702002cc8124f600bc5918221043e0624002838f07460ef41ec8d351a7a3504976872887b3115c22d84511ed63d147b18f5108223dba1d1cd3708b63d721c7c0051646087c110927b083e32041c783bd1e8e34dc71a8f3b08a2152c7ab8f5300160f047ad438f800a06245918221071e0e8c1e083bd04ae3d3a1d1c3bd1b750e3e0028b230442320493d838f1b7233ec22b84511b82370c2088dbe871f0014591821f0442320493d852d07460f643028f411c720f1c1e080430a963db42bd838e87b334f42288f60874700140c48b23043e0884640927b07460f6439484511e7a13147af448f89de123a394cd3b1a66131627783c7091f289c144876287b3408c2248d3887472c8c002821f044249ec20f8c810746408c6898d330a960f040058d3e87472c8c0c48005043e088493d841f19020f0415e84111c6e1ca47b442bd84ae3d0a002c1891646087c0f7927b083e3204247845708b61144262800507820f643b28257057a1e041d186571f750e8e25383a3078e272c25b84b503021b3436c84fb0bf22b32403c0870c751e0632b8fe4857b3efc7f78e531fd211ac15e84bc8ecb32043b282571fed1d963b282571fd91d9612b8fc108223fd21ecc3c1098a49ec247845b03120f6412b8fe087b30f04262927b091e114422b8b2303de107c32b83d8800b13140c48c81000a0ef412b83c11f71) (q (ReplayFast.packedGroup 6 0x21a222dc15302ae07f42f489b70ade324429885651b060f04391888703de08746e88d730172099c22d456f8a620884572856f216645422b2c56521660e1a2f4c1fd02a617a412582590bbe36522f4c15303fa376c1268d830bbf138c910459b8046017439387b1143e0ddc6c8852b088610a46cb8cf708a6363222dc03d0046017438f872720421ec40e9850121410f660fe81570442116c43741fd82a607f41ec824b04b236549108517010637cc708859b1936085403d823f02ae17dc82f85e91bfa0404189894b0f6a089a1ecc87d02ae054c0fe859b1bb609346c1930d074e21e40dd92210a262bdc4f183d88b37054c0fe85df049609646ca8b1f01064c34910807b047e37cc289891d074e166c5be905f1bfa309c9508dec8bbf054c0fe8af71bb2376c2ef824d1b06020c986922100f608fc289887d074e166c5be8dd1184e21b4514459b8056486c0db813b0b3521f60fe891c90f3488428b851300f608fc443822705d607b4007801700da0afc56947b5816e0b141ab90111bda343438ac01f0a3d17a60a981fd20be17dc0ab914f110e089c17580a125660f6412582591b2a326c6fe8ded010602e46f983db11750f660fe81531bb232446ed8dd11b9a02e412685e91b061ed438a4281849609646ca41fd82a60f6405b922707824b5439181fd050206ec8da90b322a205b41df89e310fa092c6c98c8b1b1221e46c3487d9bb232446e78dcd10f3179c10a893a850307f40a9922707821c8c96a83d90502092c6c98c8b0a42008c973822702a6092c645821502ae05b40808be11b0e157495989e3058a06d41898980850326dc0a981fd1922489c1e087231bb20f6405b8d8314ca35cc10a816d151227b20fec153244e0f0439183d902ae030c0b68281236a42cc1b791510da20efc5be8c2710f207f41258d931b12361c2f392a090f3086c8b1428187b221e44db808f050121e6913816d02a60f0439181571bb2360c2f392e703de086c6b98267133d07f66ec8d831b9e37340fe888c90db373c1e38dcc850321b4194828111b121b647a85ab02e521662908a728f9b21b45af47158106373a1ecc15302ae470491383c102da1c8c3e683d90496364c64585e70a42085438a802317c244f46b68d8705d64aca1ecc1572382489c0b687cd02a60f043918dd919220f64290821500460bac1138be1256637323e6d0b9005602841df918700ca0a2c93547818142461a391cdcb0496361238ac03d0a8a085401185210e290f6685c8153110e116c8d18c910b56085405c887d10b2375a0a9c15704aa092412b81530f020f6474192210a26143c3f085710ad6392c0f7822104aa095c1248e83236a174498685f90e02095412b8f9719c200f401082491d0648842c9851301063e3403d8bdb016e017438f87230f661f345b38f8913c606d41fa8fa3238a21b21ecc78102a614c41ec91b510d342cc3b143d98f0202dc0a9824904aa055c91383c11cea4b9c110821d195e0f6470b478182a6095c124825502ae1e047418bdb261a488403d85130a1e08fc2b8856b23820bac8d08709234606040368313002627f23c0c153049209540ab91c1244e0f040b68e7510d2088410e8caf1c2e02e41ec45658b1609049128019110e1e041c3448f8a4621e42b2415384aa095c124848f2172054c8da90b3130e489c7cb81bb06de1b440418b7d1599261e0b68e810bce023c4828e7f148a133c5244153891e42e412b825502ae054c17580a1230e261c041922700f63e5c93591cd07b602c495988dc930f123c0509187049209540b68e810bce45aa247c48f244e24762fb89b6891f470412b824904aa055c741816d1d020f0473a92e7136e24741138a89091d247610d8e170a8a2a0c43ccb05102d21b60c8898f05022832434c24904ae095474190b9110e116c8d18caf0b56081c05c887d1cfe216643c84cf10b11e0617580a1069a1c144fe8ae08e2b2c742b2828319f9123e124825502da3a046578be51ced054e24790b90492095444385f72342468c8c3922703021b640b68e81195e0c642d58209017221b443e886910f2054c42c448f84ae095455a845b018646d4060836f0da20f842478083244e26847c68f971f12283c1e3900312a5123e12b824904aa3a0c0b68e811cee0efc2f382091cf20f1c4a9445b8056221c8d1907087b3081c4bb4357858a4aca0fcc03d0a8a2a320abc1f9091e055c11141f98e2a020c1ab891d1b9e116c1f981f907b24c349108b7d0a26374461387811b99055e38a808306ae24746e7845b07e60f646e889b70fae4bf40ab8dcc923b116c1f9871506ae095c48e92e70446020c9138f8d261a3e5c5be92fd1f120f1c4c382811401247612b845b07e61c54041835703f20f64913930d24423e345be85131f2e309c7c48781878e08f448e415782ae0a0452a445b8e2a116c3c0822d0446154c910850f23821a0c2b549cb888645ea4d0c02b00921d1a49dc0230a3d247648e893a8e8f488403d85130e8e08fa38ac35703f2123c38a8d83049a376c1e08dcb134202dc1f989cb0446324401189b70ba237445448dcd077e147c6e74a89955e4bf24e5c9a107e61c541ab8d8307b2272c2738d7304ce2956173897a93971c541ab8d8313423744061824d1bb60f046e5848f03f2376411289ed13960c024f6cdcd111a0efc6e749cba5fa) (ReplayFast.packedGroup 6 0x42445df840122a60a544b28a09140e23d42618df88a83001c70482591ba912ce2ca83b9095212cc2ca90d30952200418b4281800e0a045bc413b8b8644d45478bd5027621fa283c0a70a0e2a3a282c50506560ca4486428f800e33fc2328893051e24a2283c5c32282040443f8bd48a0b286419788f683a701ec0e991e289e321444eb44ab8b8613d4015925106a62f544a8813f203a03745b283170d9a17ea254c07b0b2a434c93183b888b7077410d8009188510163e3920a880324141948a0a87df233c194832b11a90e268fe81ce80130d4c004429b91720cac45142558f8a0fc20a0c3c50f562d12031c5c30f8e461c90540098a6e2b0413385ae800f054c12a824904ae001c74180630282029c0048e4b04fa07c40ac829b21990dce36c802b0186017c444888b062d0a6e053827d0db201ec59d8e4b23fa02dc14d8f7d0002040467083170c3233647d4429b9c9647f405b82650a5e116c8cd8ce08013054c0a080b700c6095c12a8249000e3a0c0048f7d1f2e10146709253212200841de86b91f1a4bf47c483c70a3e0a54500403b80022ad454c40098536494c670852f04e2029c05b8f97018a067c1c483c507c20c04234852f17b22f741b98b9f143e3e8c7cf87a70f52002401d803916c21f543e58f9b07de0fc421483ff080213c42ed84a90956182484a4373973e3e8c3d484ef0a0d0a6e2978271014e01ec1a9802b0092030c92888bd01be351c7cd829b086208145358f328283018c12b8255000e054c0a091fd1f2e14147be8001077a33847c680b9039e22b45dd83728a0b392c0f891fd04ca14bc22d8ce1007a02e450f445b99021c747c441418282494c6708f9701722b747be83bd0d723e3497e88ad06e70f1c7c441418056087c875406382a6018c54d800702a6018c8fe825504ae3e5c2fb81ce80c7018c12b82550492001c74181531f4a148c104814119c200841b98f7d19c23e947cb8be11f120ef45f64389943e4bf401f8f8886e705041b9899c828309c41378fa5041201ec1a9802b009249442fb80c31f2e22f406f85e71a8e3e6c14d8f7d077a3e8c7c6842d094e28cc0a08a40853710c48be4063800e17dc03141d380f621040b080511179018e003815304aa095c7d28f9700c63df41de86b9039d018e2f381c30412095c12a82491d0609940148b9f10b21ec42a1877b1f12018c67080b910f60a6c0ec82db113d018e03d921b156a086c868911c800f09540a981d30b16116c2e18bd5000e17c403191072086276c1aac18d0eca0a36126835512710936146828f1145018e2f8853100f62f542e1858b06a6154c52c86850a321ba443f86470302040409d81472342024c1df85ab001e1ae44e384fd03d60e2410e8f930cfe3cba003c15308b6170c2fd86cd03a62f540039043031a0c5c1df818500f6441c1e085d10b16095413285a90ade454c0318227049a38fc7bd8cdb0a462c72126c029173e1ec4393824d19be39247ca80b9007a0172126c8590a7a15144008ca11c86391c7208e450172129c43b40638056486c36991fe800f116c0a985c30bf61b3437681d30ba2095413285a9077e0f0435c856f00c6001c66f8f951f16008405c851f25fa3e1a003c523000e3ddc66d802117c24bf47ba40078a4600a442c8b9f0a0a150c2a0853f0f4e1ec481a877b25fa3e0c7c28f811796337405c8a1f0536001c01d803903560932031c07b17aa162c1a9802b0092006c09f8317055e037428c895103ba030c031456f84aa07bc14782090ade3dec7ca8f8b156a2e7c7c387a9078e2e32280c939052621c222dc15308b6029c28083ad03a601ec5ea815308b6162c2f481dd03b61b9439181010b351c8e03d8bd506a6030c444863b12a2037486f46e582a6074c22d85e903b21b94116909105e11b961df86b917aa01ec0ed808d003604fc1c3853703b20f0405383530186086c45e895101be0fcc06e901f08ca0c5c366913909462b9c56689971ea917a627492788b37437c04685ad00360abc28c456f8412081c66f4565895a1406050827c895b02bc442445b82a60f0412a911d217241040f78add077e3ddc35c926a87b31c1405089da875b14c480942678d4e242a126c4ad0759074e124825502a644cc1df8e7903a6450489a9067030a4bf48d08e7702da0f1c4568293140107f62a1885883a7054c0ab8153226605b40e7d26b217244720abc0a12295054e0ab845b039e0d348da91a10e12468c0c08153261a488403d823f00da1b941898013059227f20a9c1d302a60a040e9815316f1074e913845b039e46d41ec91a32172054c0b685ab03a6092c64580b910be0cbc45c41d39922375c05c885f116a133c45c41cf88b6054c0e781fd049609646ca922100f6164c8e0808f066e45b470691c503a507f60a981cf08b6376c1268d83244201ec2c991c1011e0cdc8b691c51bae074e38087cc839f07f40a98157244e0f0439181cf0496470405b856519164b9c0f7821d0b3635b20e7c15307824b54913872303fa116c2b081571b06470405b856f1922008c97381ef043a159c6b9803d04ce01744bd871f204225d40e981cf1b9a14044f192dd033e06f420f88cd113515be0fe81570acb0884973445b83fa054c0ab85e90a6226dc2b283c10e4615bc3da888708b607bc10e816d0496322c6b680b90b3700f42cd47b58a62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2416b43a78dd624220abd2b1030a4bec289890880130e9c00481570b8645048c3813a82af002482083a702ad1d3e2d087010b4e1a94342c4010dc112ce1a9827904f601343a041b1802a06c21d3c3a700120d4c003807b0fea00ac3218ad5205221921d3c685096600243a780a1074e41023bdc36314991d9638282f321111d3e84886858d0a12cc2fb46858012495a259c00709661a94355858b001216b43428333158a005405580a106a61b8413e84010ab607aa342c009096616ac92b44b389661a143a744b38966002482044b38e9e029c5028271230e029c502800709660d4c3a781bb033a0024848915112ba43923a7c009000e0d04047813a8cd3121433447418dd607aa391c52f13951c76839874e8dcb110c4be458792fa111c87a42618b0e1a0428c400980121f1c13080090d0b170c8c341b1801e06c233fc7510c9214622a0c6ef03450986342867f0012098434285410cfd1b4e28b82448d0b234c003467f8012170c8c389828c8f23f45738a310baa28ba149c88f052626ba161c2c313d5182630f84648bd3439c4ef45db81ce407c573459181be106222dcc6b0785100632586470a310b6e1858bbe8013002490241898b221b820b6c7f508b50026200805f00c200240b68663037602843ec81dd15fe0dc463a87050142452c0538353000e13d40c4909b095a08ec19f418989422b9c3a09111031105b605087d903b210040ee8aff03860024003831d02da403c16d4401a122260a14ac29505b727cc16d8a0a852b0a54200459ba06623322b7c80304f115962c5851880130f0400445058fb21b6436f805f00c2029c1a9901b018618ec44580df0c4905065048295148900260a080090a0a08942a0c1db1109141688e8353000e086c1b1902908b72194442400981421f640ee80a714fe00240ec814115fe017c030914b0b320d4c003831d09ea030c5ea863b117a12b406f845b06e20cc419984a108c60b8c9728a3111fa432c51a450186360cfa256c353048a407c25644b38616020456244ad8616067222dc9c5052a26ba0a0c141212248120a0d11d044e07640e190a9185e050414a8a09080327ac4238e1287b31a9435586e08713061c0cc80c486d303140cc89e285030a041b48fa70cae3e721b4c6550cb23e82078cb6901e10d764448318839b02a40e64355804614843c1429b811e05ca147c93321b105b60b692b4851b06148ce42819e6a3cc43298f2c84b301ec527424d8ab62bb2125c701014217d20b4c1c30dba187416785850a31054e95a8295050a0b844b8413b849a1402031c1eb027240740ce400780c60a0403d815304b204ec00391fd02d2486c125926b04c312b4821424b8056457436888850363005c928416982a6001c09d8063050201ec05380c3220e345413e86d106e60dbc92b400780c604ec00385f7043e13a2003c13b0056018c00389c50f7e417a09dc25900c60a0403d800702a605a48fe81b104c2170c82185f702de17e45d2828d17761c0491a8567049612cc09d8c9084c30e240a9425980c6001c60441b182a605a48fe8063014e441c08090a9212230bc68a827d0da21b640ac90cd062e1864358800702e62b346e8416980c60a04003815304e205a42fb85f9174a1c040d8824d049632446e880b9114621c40ec821d113a0b746da424b84b2326c6fe80b9053506c60a98c2f00c60a0408080b702d209c42fc87070e021b3c5d2816f0ba2001c0b98c911bb637440d881cf1b960ef425d8dd70d722d7c0c88a2a839f149c3d590a08363018c140807b000e0f1497e886d0b2a0ee4254808d2592238c2a0416982d206c42a9815300c60a0403d9041223a076410e836906d643440c086cd012615ac009850f0a2237945df41b182d2018c003905f0386054c820911d116e076411690b913e60b645228e13020606c424a88ed249105a60a99091185e05a4031800702a6495c0ec821d039e376c6e88db50bc64ad20e7d257043a076412c84011b8e05b614a92e282d3018c0a98c2f2122001c82f81418386495c2008a0b03b20b6c4f9406382a6018c54d856502a6018c0a081690b8617c483391072086276c2c5835517a905a60a0853102a6018c54d91fd039e44740b683d9070d05060318153044e05042e19187220e0a34821414180c6054c54d9040826f06340c2816880c7054c0318141026e14c459f4141809222148a080c3095504de0318049000e054c0508885014e29fc09b8dd908b617a209bc4f50056494402483530186452c5ea8951027e037432190df04360fcc9054063800e054c03185310aa605042f88507077e1ae45dd81371922374409dc86d017222b209bc5f102a6170c1a98553182e242c30f85ab09ea14c41e08007049609848d1813b012206340c2804d04de006c43f8ca9026e2e8a130c1530b8613d400391e319fe11941478505043a1a0a0a0c3ad00c70f0400382610ba2018c6488dcb1ba2376401180b90a4208545f08dcd02824bf2031c15300c609820b9c35d02e623d21aec32b0652241a130c599000e054c050856f192237446ec80b9042a179c45b894b014e452c8549091018a08b41178a451416067c16c82610dfe45241ae456f81420f042cc800702a60efc35c92fd0ade073c6ef8ceb192637ec6f380230a422d142a187330dea21622b7c3bf0d7229fc047914b2152) (ReplayFast.packedGroup 6 0x50445b816d10fa45bc62d823b8e16128c1e085ef0be21ca4006c34d001a242c232416d916e0024003829302da08ec29890ef22022bd4124cb9b20cd08ee47a816d800e050445b80090a620a4c1df834d265e17bc2f8831d0ace0f0462d816d0d722eec124821d0ade419c11d826106620ccc28c87510bc60034323424987820d3418e8b85036e060c0c29135151e2e6c006890b1222191a0b6c8b7244e001c00481410bde0a4c0b681ef077e0d3499785f10ba20b8c1ed88cf113e092444185ab0506178c38a42e3800e0a4c17183630012159c0a088b70a620efc1a685ef08c61d9c0c6819310a2175428c838d001a11fa2eac5a3116d118e27b90bf21ad0b8e0038009028222dc2f7829302da0f042b3834d265e17c4298831d211206dc0c08185077e305c3e18767001a242c23182e3119a1f343388283116622fc2ea88608277050409d48f5828245ba476c3050566145c5df48db84760c1446cc40105ad22de0a09205116e2e9414946099216182246ac64d05e10a4e0a08292836f06dc5c248cf892a227e0a0889e91771934573416d910a05b4025804507c2000245bc0a1104e21f245ac5970a31227e45a82831315223643d822290fb05048e04681881211f2142c51922ce49820acc20703f635e20a0c00702820a143408159014213d4053835301420bcc13e914b059a2452434c1b502be022c47580628f572e9417b47658a6221f2340c14124fa023c0048681050a050400381590e430bcc04680870b560cfc29890ef22022bd480e87aa8d031d944464285801205640a0872082b322340538353028200240038681050a06d4042815f011621a413e910702b121a62a98a7b00c51a060538531142e440413e4285911a0504003828524ad05660ac9306850b1f147384141800e21a40b38031028202840dd834d0012418c44f828506ca17f441d818d032602a4340800702ce4c4406d804101f2418c00484e302a6435c910880108fa120c22c86d70d5e1402340c681104d227e0dd834d014e17f244ec0c101ae18ea434c86910760502434c89f0012001c434828504422272456c5330d46243a44fc141050a0024050821d0fb221a444f822103760d34080840b1d1e2a2c566489f8bbe0022434c08f22da001c142889f067e0024110831d10d21a941df8101097643da44fc009050a08840a081bb0ace02840038365069a227c25088270816278c48888a38e52002244fc00702820ccc0048285044206ec2b385d101420d941a681ef016e21a42f183bf13c61c561e08467119a4b946b38cf11f923f6438a8fbc90d305043b2c0a1104d0a160a082850012198c05087d916ca4242142c009028206ec5c2876509c64884142478b96420cfa142c009043e05041b8800703762e141a68153100245e44349111050a1e2a3b2c08f000e05040dd800904460d34080840b018a21ec046876490f7154c4844505811e2e9a231c90b0c3e118a0a9c531259e454435586a5121d050600481530a6221ec003888d06a6029c53f85af0d561ab4352884f151e050410f850484933a241248df6913b14c42b591510d561a941c4890e9137488458441538012050410f8221107a054a446c87b136d20f6043863b0182030c1a8895d05a220f40ce46f38de6071406f415390f6002405084e30fb248840a9886881ff128c964812901fe0cf214aca7920b5050643d8141215226da0a0c0a110f6001c18e8141136e1f640ec81c30529222e2a892f8910f165c1c6487b811e001c5d3808f0142001c3e285f88fbb1f749464681811e489c39485ab067e1a0418d430d8dae21ea0b6d05902da4bac0e24009910e0c340038009014217ec36a816d805642c482c816c910f001c00480a10bf6461c38088d2819f033c930487f8d5a14dc43ec5850b5d09062c9824090f7165c2004879810e407a43bc88910df407c0ce48418d0e481a004c009108121b638085f490d321a473982491b8d21a612b90e0908f14dc53e85ae8f8f16b42d284008f0304fc0ce80dd0635178e4859216861b1f1c3c085e284830c3412047c78012470404785e30bee178c2d585e30f8e002491380070fdb0cfc0dd8919010e02348c380c5019e497a3e3c007174e178a3e2c7010681179e2fb8389020216ac3df83410bce089c38481bb074d1efe3668b568f6b1fb482845e38f6a178c00485e724f91d9663a86cf0e0a0b4c19f85e9855249822f3c2eb0459178e00387b50bc6002444387bf044e08b41b180332162155c43c92b307820ef43858b171611178e3df83c10f6a06ec04783bd02021c2c06285e722761ed42f182270ec9179e0478007067e1efc1de91530f6a06ec062870b0202023c1e080090bc6089c36187c68bc70024003831d02ae178c3e285e9108d178e584905f0bc6179c1248e9090a3014c1cf484793160a14522484192c60a144e2464788ce12d417186468f9b264c46d85d513211efe3df920483cb29ec0f247c7922e0a1449847bf8f7e002493e47bf8f6a06ec1a68009000e089c116836501421efc04387c70f99200e25188cd1621200625082c08f9b4acc08085eb12120e9c289867b161d1f1e3528101074d1f1646c828512091efe004822725661ed4116800706ca06ec1a6810112120e9c8a887b503760d342058291014217ac003808f067e1a1c4fc83c28f6b00244db47ab8dae)) (q (ReplayFast.packedGroup 6 0x407444b42ef8e1231d406782f2839f1044067802b039e0bbc91c901d01790bbe06782ee839f00ac22d80cf0616179c16f85f90dbe2152087c4e908b6450406792f70ba209442f1862b0ce2154c81b917722be043c5b58015009a070c36e9177001202dc4cd846302020e8c8928869039e06ec0de8801078e2cd472f80ff81fe0ee2338c5d108b6450427485e30c5602dc12880091c2a118c323c03d03ea0bfa315c45b0a41178e1288009016e139c70a8463005242b43d387a90f661f2c1fa83f109da0f1464083a320c211a440044e99612116e06792f72442116c7388701174a033c88384e9185e05cc00483411d95116e06792f72442441c88085350c5639c43808ba509d230bc0b980090ba202dc2f1845b17760f140e783411d75116e06792f724422efc88391010a6a01ec73886cf22da2dac04688e30c8e1284251812908b5191e06792f72442441c7388701174a13a4617817300120d0476245e3819e4bdc910910709d230bc7388701174a0d042f1462b9ce21c045d280cf220e13a4617817300120d0476044638012118a2f3c0cf2282139c01586cf10aa0cc22f1c009191a334c12d8cc086433694760825b1e0107560ea83208bab24e44b089488a7b3a946cd825b1d6d118e2318edc8a4300245a8416d9b3a3b24660820f02d9123e6ce8ec9041e3302202c4a11d890e266d48ccd1e221d14771435580122d1c5ca825115d50cc616f82f506150756194832f064627da0b4c7010d6104ee81881d4819f0d540b485f70276089c0e186dd019e46d405b85d103de0f0408087bf07120c644c08331036a15744f1433180120cc21c4d1b5080a489a198c9f50662093c00489f51962397465685230f050d560f780cf027605a411385f70012174405b8a8902d90cc66468da106aa367a0b6cd9d1d92330475e852300421e0a0b4c1690276033c8da80b70ba207bc0048567043a441c0b683c1244e04041c48863066209244c081b513c60efc2478d6f191a35fc6d08da31b3e00f41e388e0891f00241278e5f1cba32b4658851e866300246ce8e23198225dc75d416d82d2087488385670ad204ec06791b50ba207bc004899b254e4c340418b190fae17e4380920b0816040405b8ec11b3a388c7658cc11d7e00f4010851f1d7a435c00788eb05fe3aec1c187c31d8e05b45718ec482db107c97684491d9a0d9c2708ec282d304ec06791b503de08b411185690ace0cc42f885ef0a0e0404205922710c6148424781690b4605b2247c48f130114861e084ab80120eae1d58d9c866304ec1168223019e46d40f78009133601ec0a885f90e020cc425581df03b21d1c045817289570024198899b00f605442fc8701236a05cc247c10103861b740da8c2f10f50cc67608d9d1982008419883ab95ba3aea198c0b70ba20ef43eb8ebf25fa147c75e41fd9e26096c6d4413b80c2017c06791b50ba207bc00480c1027617dc3df83c10662086c883922713ea0d74178835112260efc3eb81fd130236742478eba866304ec2fb83c10f7e0304061806100be033c8da8009044a070c36e823d06ba0cc448983bf0fae4bf44c08ec11b3a3aec72c8ebf07563af2198c0092282070c36e87bf236a475c34b8701053508f625589a08277088410f883d0276087c88392270442033c0f7823d06620a12282c009168e093c5754331a36a265a142c0091b36093c72b4249801236941278e60847b0f040048ec11b3a388c75d8b070ea61ecc11e8c81077e3af45b38ebe847b1ee45b5413b843e441c11080c10186018406791b50012266c12492a700f64a5411e92651d6221dc57340cf866204ec8a080cf011e179a067c331027615a42b380cf011a023c2d585a3067e0d040dd82850189033e1988569027602340478505067e0d040dd8827019e0312282c701230217e43c3880288c700244d14331863a0cc42fb808f0b560efc19f916d22a643da198c331044218ac282438f9b522b7476b43599b362b747534331844204ec8a084e722da0c2c315838f10010c2e0048b1a85871c042d3800284bf148428e8edc83fb14f42a28543073a389209dc31d0ba20024117813b0b32489c12f910722da07643b6876f0f121e7c0fe830b220e0b640e180a7063a002484880c5033e0d64161430b8c5604ec91385d1220e45b40fe8c2f174d07f691381dd014e01ec2c592a503de0024030821f018622741e084ad25562b9c2508ee31e2236a442d81fd1dad0a4e29685d882db0b4c0b686cf0dbe406209dc13b220e0a4c10e85f6852704ec883862b052639c461787c48527087c2fb413b82764c34413413b827617da141c529191104ee94a8305261a04ec110821d081617e43678b90827704ec2fb42618186227209dc009254e4c3403d929516320c1409d8061043e030c06082490c7621dc1688ae7132e3ac209dd295060a0c2c953822302761b3c3808341081606d4169887a84930184953930d00f64a5406180c1163221dc250413ba61a17e2004c13b001222dc0038293069a054a11dd12303261d9a0b6c40105a505062f8884f21dd04ee45b80090bde17c40a0800702da098427a92eb049204ec11d90ee8493153c2a9824882770a0c09d4249849200da141c007116e0a0c171d189174d0a0e0048007028222dc2f7826109ea4bac1e0835302da17c42518609114622da130c009000e) (ReplayFast.packedGroup 6 0x402c30c849581c2037424a82b28ac724942b189c4922b0bdc756490d8d5a4c2247bc835121506262c6818891eb21ac49883eb125d23ae368911284271ab48594205842608146fd41b1814206c2470cab9255617245be4275806e40f413a483d907a36f2342c3510d09133626684cb120d06c60d8893e919f34942228f02917f1b7c36c862514ad22de2148fe6916b3a9c68d84311d5d228e88b88a31dae110478748a3887610dc76c46c58d8a20ac21f8f1a913f14442d74873971e25a475a86531d711396439895910e62fa4272489d94ae0f8244bd0cd04f9221e1748f3691071e946cc48558df2220a275cad510a9074e95881d2857b002415e43a380120e8a245c5ad09d50416245810491070b9c5fd44878356121a43ec0091349204e004881282af09bc0ab47a5804e1e9210cc623043121de004899a8edf0024884425d80120972310c6210edd19763828a5c8b4f169c2d08518821f070c0874127866a049a243c4870cb90a5e37d829685fb123417e420384062c72003c00713e921a60048d4c90c7112c95441fd801207f476240b5816a0672430c0830785216e6d08da31ade36941988d7e90b345f47d541498c863b440a4886490a3407416948419c0e33ba1bdc70d0f4e0dea372c42d0dca3ec241ec2091eb1209e01284e09037128454384a29007128449982368fdb187c23f47d7890a25b23e6c0e1033901a691c8ed100d212844328bf9259205223e5d2831ca11f2695982268f8b407c23f47c3a1fe22d23dcc0610c76407c06f848282b305646678e2b03ea36aa2c3d0f50b0e44144be473788be037c39b4787a1ae32048b4467f8cfe1b822e5c1c30dba01240808a7a8a37081c6cd8c8f03f635c2103c51b0b96081c1028c9e8edf0c241594527964a2c4c293476d94f607a23a8cb410a31022e042808b003505660ac8ca703e2325a3a3cafd14591c8610a820919291bae1a08aa306751b6e08891b28d630d047524507921623c21adc6f906b5139e36b888685330a641a042ef894219344bf429b82720bba11ed26321e221020b6c1c303ce043e36e86ea819f1f3c8bb823680a301442d5810f236a01440b6823d0536489c90580ce853717c429891070aa6141a067c10f001208f402883c11d763b046ce80cf0ba202dc8a08e590db6330405b917716ee388a11ec05102da043c8da80cf047a4504273829b21de153c3218047017a0b7c17a8284853708f48a084e700a2043c004829b077e07da14dc7b900a107de72c8ec11c463af41988ebe82db01440fb829b244e1ac4883810f00a200242e880b7151205b214dc1f7021e033c00485d1016e45044fa86b11b3a33040b68523004245dc0fc8e2283ef043c8da829b00a208f41e0810f001200ac06785d11d762b540fb471583223b1a0fbc0091b3a07dc4fa423d8186043c0289227047a441a36dc3bf1d7a095475f46b1821e46d49054697862e08e48db468189de3b120fbc1f71c4506465af8191120e130c5214145828a12da338c94d065624e2127cbad1692093c5794649863204fc4fe83148c570d4480e801b033a038416b44e9899e23f222dce2b1dfa399c77883311dc9043e2748051021e16ac22d918721224c3431546338db6492a315c08f0fd9179e48586328bc744e4250455f8c92157a1e3c10d0d01043e27480cf021e116c8c385c31ecd07467538eab1d663a4c75781d11b35043e028916d077e13a448c80cf001202dc22d9187005620642e88643154e43fc02383c7021e160e25184a1080e120a293cda51c4e07cc75644e9811e014422d85f118ea033c39044d79dc63bec7148e6506623bba22dc08f08b512561a7819c821f043c77d445b868216ac028c0510bed03f601880fc87e300248b08d6e83ef00a42a281f710b10b96291802105c907e610181f8878f48e447142ef95920cf2172c20f0f0509561e383f109ae35aa0e7c0091435043e7148ee31dde03fe5b383c704a9014606785d10e92116c8a08051006644bc29a803b011e0ef48b68571220243fc2a7882701fe043c0e78d951afa37b41988df2839f00241728087016e0bbc24a81cf0eea006c0638ef5004226ac03a870d0e3e1f2402e83f103ea0f1c7264495a2e60b7c71e8f4306623d3a177c0211c3e3a1474381f50a3d0b967358cab19c60cc4672410f9fba33b4746891b11a2252411884cf126e230c4a640ff819e1d24028853521fe209c880916d225e2dac1de808f0076116c2e880b701fe40bc27482e5001235bc1d1810f1b450b960048d7e839f257417a40ff84a214a407f8021039e387470c8e1b0af60f1c28f8a0111f60bbc513849505c9073e0fa892481ff32dc6598cb9196a15ec1e388fb05de133c5134051801201446d7845b08c603fc22d80cf220214cc02880090ba235fc6d8857d039d03fe028800901fe36ba198c583021d0bbe40d83f081ff033c028845b0e9200242e88d7f08c615f407f882721fe14cc6d881cf857a149c22086912115043e03a83c725e22d9a07fc0cf08b610440e7840b017a0cc2028c10f08b64504067915f009a014400a917716d6070c36e90370aa60bbc02c92f70012266c080912510d206ec0de8801166a03fc1e1410f85de043c22d80b70012118c5bb8e2e85df116c8a082ef09ce1482177c45b0a42073c00480cf0e92209c22d899b0182030c015923905de))) (q (q (ReplayFast.packedGroup 6 0x1aa4456400d8e120032002c05100090dce06083728c37060430d42638012098a161c2c30bed22de45b89d490b327ac42c4abba6164c3a475c8eb15052ae63679112956b03d4079801a955f0354241495b8b16256c8c6424984923b02554cde10b16256a070c2b50566038486a4aa38e06442a139c27325f527b636789ec93ef0f6c1ee86d1131d233e1a882c90b090e7e3b383dd0b920e7a415c9f713890e961d28ef88d8b1b144158f15088a3c3a310c8cf1df909b6310826d074d284e35c917714252a6e4ff8a570ecd0a7e00f829e8a933f7c7e78f291fb633a42a48df895333c1c69584331e352a5641a82f095234bf435c8a1a951f3c0c77e842b1df12a3676486531d99126606d8498851b13e414684fa9513088403449e7889a279a543c01324050c2616483090dc12a0e4ff83e094ff33e456e8d1e90b321646fb48ab803627fc5d548a5914a22aa2aac555255529e64ff849307b929ce11382f687370e6c9594853843a43e2425c45d119610721cdd133109502be92c80af01660e6a425c85325fa14344254a6b881a0bc2532d0a71985297624b9200931f061427e41fb82c2263a0f8c1fb03e2324a452c8a51151296629889770ad5295635086a7121d232e465846694a30d341758a4d9212089a522ca451385292e8868276948b384c4cc47c985d61f22248c2eb0921290e52889bc945b3b5476f842b1db128a618f842d23cd0e462348390944f0b1496848f791ee18e250dc30120a24aca50cc2cd05e1285e4e389af138635744724a1387ba0f6c0588db2816b29ec16580b4941f11cc8874853a2664bf442991eb04ed282653e88d905e1281e6758da51dfe083c6644a05a5ca3c52188c2c705920c44585819c914b0f941f588a494034034839845e87d30fa450949f393e61b824ffc0ad17e5013602683e093fb295c4fe496f8d9e25ba4fec3930abd27de44783eb138527d6008929c93e7043c2e749ef909e42724f5cfd31fb211047d549e1a1261aca188c19d06220bd248ed01d05ad132e45c8a4907d228aa196c4cb065922de52589d889972d54265844113d5132e5aa88b71f6912fe25f84cb13c10d2e367834a906b4144573432d95b20cb47db84231fd504f609e84b686971b5c36f867e81df0d2c07746498c920acc41a89b28c930c64324818d106a24724f6c6d70dbe1b8c33f4495892a0ad24f5c42b1f590c8e191832f13fd278e284859e93bf005456248fb92060f9c47d4871927225344a4887106be250a4c3c987227d273e910887680a7014c0ce84f7015a006a4e5caef0ead2506009894093730a448f1482388821a4441149b7814217e24c9c9930bf126ae8e987de934b088c0ff8924934743fc2fc49a1865648b24cfcecd1d961a4476340578222015a4cec2e7135d208e411837c933733246d28eff14de3b4a4c9d04715f1015e0588056925724ac50449918cfa0ce24c7c0f302b6014c00d4823a0d2208a4c5c62f0c6214623f6c88b0a320e343f6469d8a6a440228dc5c323fd0fbe29a928086c31a741b04121a192048428d435987de0d641b8873b12e32cac1a0476d821e1db24afc0510ae50e6697e8398923b1f3415a43ef86b22cac1ac873b06b242f448e863300120fbc7648ec50cb23a9248ec91d06b2196c2f884f8923b0d6485e88c5910e0bba44fc9ef129117564b585d48a373ac45a18d28840f023459741ff83fe146c10390ae8dfb213c28c4399a2f20e64581855905a91b968be8c8c8cbb14c488041e383c6006a090c121023e321a321c53521f10ece1d983c28c57002477d453d94f6457a285c4c9118913ae028888e86b30ba41ac87a30e1e2f8c88089ce86b326e418b42e985d2249218bc0091d610c5605392fa85eb1f3415b42ef801214f216fca5707b508e618a831704722b0a100c0cb019a3caa0d8c517113d052693889c6828718ac00c8143033902f635386a10d0901a60358051029201a41a680bc829301a41a8834d0dca49dc03440ff92e23ad205ec1b10c8501a600480bd00d601442b980c30c86011c02580c1016e00ac56a923901fe0fcc1b89089063a25f436786d111c6052425084a300d204a487b41499d623bec7148f110402257a07fc0bd0e1602f407f82f309461284035802b24722b54061864300962194047923d14e21f3c8c8814919761974187819110ee0efc22d40ff80d601442b9891c817b01ac02885730186190c02580b700562b540d8898b06b20f041de82ef09fa1b3c05e84eb05be3ad47108ea91d5a3adc07f8eaa817b00ac4c5835900d6030c028864303622b5402383bd05de13f436780bd05e90bbe94383c10c86011c025802b15aa128c17782f7083e112416f850a86b3262c03580510c8606c42b9888700562b5437e82f506b11bf60358643008e00ac56a80bd0d9e19342f143598dfa0d6207fc5dd01fd262e03580c309f601ac0288643036201ac0288573110e00ac56a82f70dfa26e475843f187e238ba4c3c6a3109d25f60b2815f033925ee1c383d921bd0b461a887cd05a10c3636f830c92ef143488c4975804e446a3e6c0dd0f9925c62ee8eb68dcb0b7c5b845878b0e25f422286e492db1c0c31b49699246374c49749658cfa213a4acc5370b0a1a842d749518f8e1a8405086e082870b5c0a18c44927f270c23689ae9277347c2148d26923b158c3d18f109233) (ReplayFast.packedGroup 6 0x2e749889023051e1a5436b85008b27023c1a082f121e61f5a26fd1810e160d0226bc0a70fb2137c68a44b982e62aa44c04389825212e404784d7044e023c043803103de0e2417591f9058a040418983c1011e12ae4c084aa8713102c08082f101ee1c2c848838889af27e452444b9825200c4043808f097206ec2fe80f7031a064c053883b071306ec05b82270f9229442ad88e300120a3c1c444b9825212e4178808f00622e742058101044e47e4004859309ae09622c9c2f1059a00c404780f701b603e4043845714362bea26bc861053112e60478129006201448c0810101ee0d040b980db227205d436684b9034b00240d2429f848608fc2c98bfe84db164c1214129825209b414f8531043a0144043808d077e0f0455d87d9244e102c02884e3259e2b3c2a886290c1a002426b464780a214c48c0876284b3096443b429f84da04a414f821d00a2138c3a1864703760dbc36887d9139d191e1788775011e1adc323477592ba014427185350eea23623a1c08f011a021c02884a309421adc80f81010e86191c0dd836f20fe2a2c36792610f0e0a3a323c0b702e600247658ebb1c4633043238d9c8eeb014404685351052102c2b584610aa203943ba8b2e8e8714d4224856b078f1544005429f811a06f485c80c5211e040457a82f0847b02a48fe8742825309b414f8129066601442718bbf02a602348c081bb21e60404205907f15161a5493087870a6a20a44bf82c0825309b40288153053e09b4047833f00a2138c047808d037620ec0948101081641fc8488a8b24c24bec3c382c124ea08f2160c3c7058104a641d805109c6023404381bb0946128480f8129020241fc54592610f0e0ee420483c30a6a002a14fc26d00a2054c13688d308160a7c314c485230201444668ae708ce222c29a856a853f09b420588d3011a021c10e829f0c1a1a3c1e187d901062c42306d18109461284232840908e62f5a14fc05109c6460429a86290ad643cc3ec855112fe4884588426d811e183414f826c8ff30f0435b429f844e0404859900905e2437c4c0829e8faf257416b474380f64732306c26d044e04044fc87d70e86241419c82f1201218340ef81d9059a01ec0a8808316fa023400d92fd0ff124163a1840b044e06ec1999091120a04b43e48a4093f3040411386ab0d4a043c482833905e2402430681d9244d241608081bb212229423ebc227020209b43eb82eb058a077c0ec82cd06720a6433e807b02a2020c3708b7d0e06023400d8ab3141e1fe60048afc8faf102c080822704da0bc40dd83652122294454582910f920e9c2ad867b13f246044bf83c284db1f5c13687f903760bac1b7909120fe089c08086cd25a2055c18c47f98ce61f5a136c7d70682089c16281bb212209b23ebc051120a2bfc58181bb05d642e41b7909120fe089c080840b256628dc36787f922a21f5a581caff02e60a7c1784aff920a29241a081bb05d6424483f84ff146e089c20587c902ae29062ad87d78fae2c42482c9051492023457f8a40949301441a0915103760bac8488a36920b24145248aff85d605cc14fc2bb03de002474a8cc11a3a3b3414f8d9c949324140468a4188160bc40dd90b906de424483f86cf0f920a3c9304905920a0bac1a04905867e0d040dd836521220314113810108160e9c05180a902ae1a1c4fc808d24c2039c1e1844922720fe415e48a58d561a9445241a59416241452081a514911d163a28efe95fb102c57d47459b4a33243a28ee095f702dc14788e3071123b6162849481030b1c040819c8ebf125c453441391da0e6a136c36504d908f6148833f07860ee411e841324c51a560dd836505222a2c3af83c286cf1a541b38f208d273c643498f1a8e2300fc3884a4d8a4a147478f475f8ebe27e43574a37820229320f8c1f119451fe697d8a37025905d63fc8174911b22341164af7a5ca3b3257ac87724c2096415492948bab35ec2ea4af3868221da577c3bf26161d9a576c05500351dbe47289af13861dbc4de499193221ada369c50d247d0206040830f0da60bd2575c9ed09052b9661f86e095c7002475248e189262382479c4c310250c964ad838686470c8c483832511e52b869268eb71ee208246e349d18a5643f24acc6d70d9a2562420cae112911e2e3c583388e432744390884082870d440a14ae1928e130c46848a9835606a44544adb9dba2b668be8dae95ab064c07389fe81df06a407742539f263f741298e8a841b3b4c1068efa95a72bec6cf85231db52b2e00c84090f891c7659a871c9593022455a49718e7613fc4b84ac78d4a16942d686850a32236c98a47b781421edc8a74a1583b247f2452c5a50cfd0fae050914f06a61b821f4c8a5142a0fac1f44139803604e40494ac39dae45f46d44ac195823b62372c6e5198520f641e8d9f1a3e2ab474b483da2fa20f46d84ac1a2fa36aa441cef71e36129c7864429888210a4786464b8c9600da41ed17d110633e2106c43d1a49081610682051079083677f8da5041a3ab24b0c8f512c12abe08781ec93d703ec9448aae93cb3c1c2178f1a916f41bc29192c2897f148c2ec43f9916e12fc1fc89e4827304e4073461b831e186a2c7c7030d65121e173848682af06340ab42738b1e09ca2edc0130bb527569138860895b12b4121491386a2244a273c6df09cd1a5e34b8318915b)) (q (ReplayFast.packedGroup 6 0xb8e38582e2895317c427e81870ace14c42f785850a32120c1e0860889070144129823a889b11642518ce701f1094e018902d027b1164226818f0062059c04481fb0a1604f435b85a50b5a094a09ec50b031e05840ad8089156a29ec01881fb02ce46b444a84dd0279094e250901f15d504f6285818f02c2056c0448ab514f600c40fd8167235a22542268253077e06c409e85e308b2113420f84a113ce11a402b82b524d61cf42a4425388ae0f0c285818f02c2056c0448ab514f600c40fd8167235a225422684a100ae407c254926b09061b5c1298b310e79142e0c7816102b6022455a8a7b006207ec0b391ad112a115c226870b22ba46e48c486cd0da22cc4541850b09c6178c587450ba4162edc113892489bb26944f384dba3460bc2267c08901ed131e267850a86cf063c0c2819300ee02c455a89b8869b267c1b38692849f063c0448894832b2b2c36b86df0b2e27b20c7c19509ba063c12792d500122e645c58441098d093e0f780690d8106561a6819508ae128a0cac6d5030e40fc26d88cd09b60654127434d8daa061c27e424f8dc61144430418fa5260d4480692a706a20d340c78997049d063e953818f069a059c14c42a188ae03e20e6c2a108ae440c28684a3036a00b489c86cf0daa127c39581cd13d50a865438b6c826719bc15081328ceb032c0a787ee8c5b221402487208c5714dc1f28a548c3f115493a461d8cce14cc30b90fe8b031b9c36886df0bde1d92282c0a10b623a9419c8eb91d6a148c328864f10e6160420f85050c1b45f4753458185f23a9475c8b6f16e603e468d83cd14d21d4c3ac835b0efa20843cc8c1910163a4c30183050c5a395c21985811d5e19d425288a68a0b3ae420f844908ae3abc4138d1a8913029c1aa443d8912110c21e8f0e891334a421a8d2a80ff01fc37e427387b609cc1ee422984520d621b6c70506d9100e094822c86db06ec1b643118c3a0c420d3c1a7099e1224201434b865a117445742cd8dae1b3c08782cc809b0c04915804c84774cbc1df862b0a0a17c42f785310e52168c30f860d069608ec23d460d8c5617bc2f885050e52242c0f78ae7078200243064747869611ea315c05100d62adc3a48c170aa60efc0288ad7265e18ac1ac90db0fd918ae3a3889f0c551fb69978ae68a0b0d349528009078214145ba81c50b562ea211dc55106c208ec3f649338a7611544144643843a190a482c551075d23de88089a491b300d422b91c891a714b4010820b0381228e3568846879f4bcc28183cf25210ea600083a9232e00b45438a8290df0024751461b843601a2020c041008a003c30d816110c9218623f8ae690bb0b9c4d84247a19a091a24ec2f7093905a60b781689077014441d483d919a217241dd10100d6269224ec88715ce127438747d78cfa40aa08cc5130a1e471c08c47b999ae20f236ec1c30dba1a8c8e389f28eeb224c4b389d3026b275c09a89a88edf46248a74429945a10a44f2476382ce1ada390c22500d11bf690a82730dc11bce0f780690c65191e1a7800913022dd22f3ca9d10e5177e00488728b6b04a417b4231846216d22d0c02d166d12560b9828086230c4424a42fb8a22143417d44d5845a0d621f2c7010a661a842d085ef04ce1bf21c6c5330dc2474c2f341f183e24232078c607019603c20d5c1ab091a18fc1738c54820b01a41ac40f380be01a2074c03101d203cc05180a5014e041493040f383760d34042815b10dd03a60dd803101d249841aa40e98376059c1b786cf217201a4074834d002e035c06a80d901e6029c1798ae7093a0b5c8af8720820b084406d80cf05e503a61c6805112961bec01880e905b2135405180a501524984108894301b60f9408282f3128a029c06744d583760d521c6c83b12910d5603480c48537113494442138426211a147c34d0c6e04a2005c0870182177c028806900c2017c00d864709aa128480f838d043e088449984a309c60d54640800b051e030c36786d70dbe1b8c63a91450fb2067414d824310ed0d562ef805100d2018402f801b0c8e1354250901f071a087c251893323fa134c8e6853306aa0984232464780a2000429a80a909a5135626a84db00a201a4030805f0036138c2ef821f04420304061808f04c21bcc168864704862c440a983f308be1dba26ac05100d2018402f801b0bbe2b9c466901f111615ac299853511950e3602892cf071a24cc445438d89c614c4967838d09a9191e02887c10fb2225c3688c750e35177e04380690c76460432381bd00d2088406085df06e213f436686d50f0221dc047833c8bc7138c56745df837a01a410f87430182006402f85df06a61f6456886df0da21ee42f190328bbf01442ef474380f618ea34ad13b22a60cfa314c30711ed18364518ac28b2701ac1ac455f8dc20b244d941d384de074a280c51912ca2efa026d2b3009a07b226fc4730abd135e0c68ad4859b0b340f341af9466280c51081af115d0e2638185ad13c10b0653d824c84b30b345724129825201441c4840b011e096429883bf078203e4020931111960b0455d8b7d21ae191c02884e309420e3414742c184b20e24028815284b30e2404781290062040410e8b9d0582135c12c42c18712102c080821d0252023c07c8031173a164c0dd8a8b212241fc26f931100a2138c3c392fb058206ec54587870062) (q (ReplayFast.packedGroup 6 0x1e02160c6e3058109c60098aca84cf063c45e42658e0e411a0d6c1ad11510136028804c845700c40498161031e298a10bc5e11411080e2428a94816b0d4405a41fb8f9208b20f1c02b14f1070e01881fa82f31aa44c341598d4e2542086c55106c1035e1d88b7c813317ec00685f880b7014405f80990b5616a402d823b001a128c035892522022ef439e8158817f270c4dd8acd07ce13aa04cc9c300a2223c3d18009013226744d7893f14ee0f9c4dd90470e0247c439e409980a2223c4e18709174a411c2fc89bb0b7a0f9c44d405b938606b4028888f0f460264174892500b6035c3e992370ffa05e43978009017d035e028888f013201ac4e187a307ce26ec2d585c1230e002449289c305ee26bc905821721ba284c1d8873c8133014444789c30f4602641f389bb0b5617044e385ef001226744d7920b142e268486e89bd177a1cf204cc9c3035a014444785d10f461f4c3fd87fd0e7e20e439780d70012043404c8962821b270c37b87a304ca198c4cc8a4505c24b6c55286410ef2080a06bc7a3133a002449f40bd938e223c47285411381019e48e82f2806f02f401b92a50b1616b44f687030d421b8403380d7092e043485c86390142019c30c864712b6103413889970456070a05ec5ad01ae02f491390cd006e18bc24f40bd806e04342d692a50b16019c05e82672172265c178848b0f9608ac49241a38ebe429201bc10d0e1616b42c5803708020bc44cb804d045a21140e140378e06035c08681a30d661c2c952804d0dc20fac01b849f17aa0c149138271081a0bc44cb850b0387158c75a4037809a1c2c38180d7021a068c1f592a50dc21acc92e8185030646e42c58497067200dc1218083002a0e7c61f88f90d86249201bc6b3254a1b8418e8689006e09c456382f1132e085c2828d9a834719f45ea410d868e4a94381810d075a4b3c427867d0add04fe2d6890e821b4a948c6867d109e4b3a06bc73b01ad042e8fc82f681af13ec0c084f90d9a035c1df84ba81af0e1c27c86ed09fe13ec0dc8539009a14dc0d8859901ae479423340d7a23a042c87486c501ae22ba085c32d0696035e5178a35034623f2026c04d01ae0a22026c1e301ae070c005804d0bbd03764cb8316809b01341c381e301ae04fc1a99226809b162c18a80d703c60d54026808f00d2017c0f782db0b5a14e495281c317aa0c141a081bb100e489c03d88bd01be176c3738858809b035c0e181e30a1a14e42c5835505b60434005858b062a4a940dd819d00d207bc0308807044a31d443c801901be035406e810b0bb61b44026838510b10d560f1847507e606ec2c5831506e60d5223ac0d703c60434034837384362f54913807b06e61f620f1d22703c6162c18a907f018a060c37585ad036a0ce423a85d504e2236a23ac0d70b160c5483f81c3254a126a0f1c475216618242c5831503c64a9406b81c3093719a424d83588cd304a417646098b16090c00c831503c6035c23a895b21660ad417887c109a9078e23a80c50302078a2eac0d704fa076417b835883c71f1c2d692a50386489c5ea807b011a4c2c4bd82a903c511d6004808f244e2f541df909122a605cc38a435380d2086c02f80a70dce1f6456880a11df619a4178413fa1660ccc5ea410d933a1e8c38740d788ea04340de9227014e0d4c0e183870a7242a41aa874317aa023409f80df01ae06742328879093d11d68c0810d80120432210c475015d043636485ad244e1b240e1808f06a6029c5ea807b0782043424d90910816040424283bf011a1ae430485f108421b0c2ea46098b1612a45ea867d244e0d4c13892fd07b225ec34b84a120e62baa24dc353038604a4304410d80d2030c444863b04c2067408680df09351b26913858b159e0e1c29c86d51dfa3c5c76c8dab173e00a43d8875d0d923acc37387e9199d1b9e1c2861b23f91b565ea808f03224b2493146c19b4a1a4e8be8ed28c1308b42988325a41e08b211cd0070a32078415a41c38a6e0e1c304800b00ce14dc2c586a70d26146430c823903861da413883248473182429b858b0d26146430c86a100d2017c030806712b6029c11c8d148d2714dc28a86a70d42043c2f892268cdf2474178464780ce14dc17882f723f219cc19246098a6e0e1c0338609244e2f54080932b2199182629b8387254a099c245858b017a019c3ec83250486006415a45f1814e225a2f7c00d230d168e2a8800d21dd165e00592fd0e41156697e822488e311fc23e855907390e160288acc81930e5c2e483db0aa2157411383970b920f6c2a8855d0d8617243b3818507b60e4c06484fb248903261cb85c90ece002404a83db072615442ae8385172e3c446948eef170e36a47148ccd004a00f44a28117022a11c43f3874b00e6032438687530fd10e5e2e483db072e15265be88848a17301411544dda3fa1574915448383de01a2171c0091a6107162a288b6830f1454200925b11860ada09ed17d1b4900360c3823b09461ca42d5813d0bde17c41e08483001a18241a08646827b1ca417185f10bde08ec09e83c1038904f6028813c838b071430444a993da1282171c187094608ea0c3c3bf231217c427e8183030a061c11d82e3093e159c2f780510ece30c4394839d12210b8e2f884fd030e12a436b82e309ba1c2c8c4853102e6168c20082f1132e2b8a26ec62b0b1d) (ReplayFast.packedGroup 6 0x15f638186af22fe15f435b42d594e60b522c2ca99085a1114786457d8cfa46e419c4579929e255449e869f10e908d611a8668856308d4158413f846a04fa1a3c235068d100e11a84028abf08d42da4541846a18aa1f2c23507c9050611a81408a7f08d43a3438d846a0e3229ec2350db514e611a88a4825308d40944501846a1402297c2350abd020611a8080862308d41884525846a18a207ec23501f9148611a888c861308d4184451d846a1d3a285c23513dd070e11a81c28a0f08d44f94505846a192227bc2350a0d05e611a817880a708d402944eb846a1db217ac23505e9137611a87cc897708d4890449b846a2562245c2350b21122611a897c831308d40c44475846a21fa238c2350e6d0f6611a83d8886708d433f4425846a22b20a9c23502a50e9e11a83a6881b08d43a041e5846a0792200c23514f5018e11a806287eb08d451f43f1846a297a1f3c23509ed0f2611a89dc875b08d44e443a3846a16121d0c2350e5504b611a812c870f08d44874291846a0a421bdc23512110dce11a8a8a86af08d442740df846a037a1aac23510c90d4611a86e8868708d42fe4329846a1b820cec235033904c609888f2862b08d4380867b109d0c3611a87df0fd6262a142c6f3011e0efc18688451d4a3ab414292270d7219c48dc84e4861b0d6424285ab134a4624509887085ff287428c42e58e9205da15cc1ff1d8e3aec3918d9c84e711548c5413592ce04d4449426d846a122a12ed0cd229509660c7806884ab1c2404c40ab846a1c242e1904313b602ac37e423f80260aa4428422fa1da1374041421183de01a4361420fa456020c13941ff801234720fdc9af065223920fcc035173904362e0810d15ad075e4b684fc82af181421980cd0571031e06b83b1106d028e77f85431dc101d60288075062a138c03a83150a26029c00480c1014606140c680c71b4a36bc6d685dd0a3a075c52781f90332239c0ab41f9818232346d680a5014602dc6b781f9011a007c1088cf883af028c05380a503ae08bc00480a900a20c740ff825d044e1dac48f899512a5031e00481970146029c06080a500ea075c18a8577010608fc1178b830152014405b80c7150a334c6688cc9198e096c2ee8cc1060a07fc65e8227193a247c4a98545181e16e41e48811102e20543bb88050fa22074307860b07ea167c37886ca832f14a42918f1c818f01d418a85130012030405380a3030a06340cb820f018e00fc01e8ee91c5e06640ff822d03f6402452740c7818e065a107c009018202dc12d820f1d8207fc6ac8e26841f096c01083150a26002405380a3030a063405b85dd03f20b941078a4f1d7a388c0cc83570459083e05180a7014a075c02881ff044e252a0ffc235062a144c05380a304da02a40c280510332055c0ff822c832f08d405180a70182029403a81d7062a144c136823f001202a40c280511e3a096c7648305032e00fc01e8ee71c5a0e840cc815720b607fe20182590d5229f20ebc1ef0ec21b0a0cbc0b71359031e05b820f135901d600480c1014e02dc584852100ea075c43e81ff22ee0e8c01f80c70042083c29182e500ba17942ee871f0e661ecc1a18ef5173e0ef423140c78182148403a80a703fe45dc1d1803f1612075c43e800900a202dc6d78d7f0bba147412a8da3077a02342319261004642844c680c7032e1e9a0ffc0c10a422c240eb887d10ee002405b86c30606151401e81ff1b5e35fc17f85dd0a3a2a4c2be846303f22044019880524c2007c67c906301b636643088da683ff02dc2918d5883af08d403a80c10a422c2400480a9014e06140c680b70a7a0c0c01e81d70f0e0e8c1de885b004207d402e871f0f662d9c72f82511de9075e11a80c10a4201d40538185031a14f4181803d0012029405480b708c6008c04681ff16ee36bc6bf90d7215a0e8c3d392610a964084063870d04662b7c0eb430380120fc20ffc00903fe435c4d3830280eb07bc0608521161221dc00480a7031a02dc046808f061a21f493080c706920e8c01f830308c60ef41aa80210a461c443c185dd1cd601d477a4349845a0d44113430d846a023c04680c10a4221dc05280a90326061405b834908c60ef429a830d044604a49768103162213ec2388ae686ab2c2443b80090152029c0c2818d1b5e35fc6d183550a6a0c343c3885a861b08d405380a3030a063410e887b24c20c3442882a90f150d5643b80b710fa089c11685dd04aa0e8c1a8c1fb06ae0a621a4c1ef00120c0c01f90d707450c0e17f8a1f0a5e36ba150c45107dd08d600482348443088401d4269839a0a8211ad2df25262dc20e3d2bf251d05fe23992ee825f27b43e24103889e08d204ec4470a56071a038c03f06f500e62928607003e0d4482b868d0d161e9c3d487a503421df460c812f16a6181c0658447004e047404e83030afa201401c83550a7e2e4a01cc03900e21c3204ec6410692040c06580270f221e4c3c78789107205fc40f8a7525b6027429f85d30af209a42dd4367801233521b0c6070e690d56363883f25b50d4e8c784a086a3274459e434f847615ca1a5ccbf1d4e3aa475a8b0116890d1e30c8533139218d2196cc830a1a4ab2158c18b0306064c3e682c721aa0ac2130c425179105661a88158831f063c13041998912449203fc19900fd0b8605483668083063c02042db869e))))) (q (q (q (ReplayFast.packedGroup 6 0x57c04780b1044e01dc2ab40b1980e0594047815f00ff0d544424077844e237c14880b480c701fc2d5807f078201dc047816b216a453c03f824919ae018c8278b5d08ca274c5d1813480c701dc047816b216a453c6af80f500c501fe0b5807f23721adc19a815d0162413c82d81ea8163018c03b808f02d642d434780b1229e46e4344814b10560e920aec16b00c61a3c35b80b1066a01fc0ae92d105661f04112415d80ee01fc047816b216a018c34780b1229e1a240a589971d663ae46cd8d1b1d2614b4222866880ef1d8c0b5807f00c601dc355815d02c61a940b68225045a0e9c200810f005a1f1c1d185ad01120bfa0b6c07702da054a03bd30b046201fc031808f04fa01dc131827d877e0f6a131c225045a0154906423182d608c4124d227235d08c6118816b231a023c85a816d00fe018c8dc824904c616841114249a29e49ac12442638b4a1aac0ae81630d4a141c3e383a6846305ac04790b502da453c03181ef083e08c404791b924d508c61e086c082d701fc031816b0da2171c13e8231177e4772118c16b00fe02842e685c3011e42d48dc899724d63ab20b5c06304c608c40b582630b5608c213ec67d12f1098e03f806323be0764879896f066a15ba118c07f011e42d48dc8997001220ac75641e58b8602620e8c18520ea09f2058c9ab10d901fe04790b502da44740f2833504c6413c11881d10d1e05b403f8063011e42d48dc8689029602c4232904f0b0a13c41d240b1a09e00cc1de83a524d61ae405888ab07b6289c141846106fe0bc444284a1055a089c1c984e30a310a0e93a817d044d098e0e8816d00fe018c0f7808f2372052c004882b1b4a3a64692862105062ab2118c1d103ca0cd485a91b909120bc408982cb1a2a07ae94a880083cb1adc0e8c16d00fe018c0f7808f216a46e40f286ab026e07443db82f083cb023c0b690b500fe018c0f791b903ca04dc359867d17aa16f40e8c3c103a1079685a86a503ca0ca43e382f083cb0f04047816d014201fc03181ef2372074666b882b0d8105b62d5806302d726ac2fb40f583de191a03fc07f0ec50256200822680ff018c0b5809501ea01fc85a82f10596077c0b083f482d702542d583c1011e01fc03190b523720bc4020822700ee1f0427989e7166a2ad4425867b07690106020920c812b01fc0188161074101fe1e0808f216a16ac88e85ab011e02542cc90b5237200c40b3816d17aa092493582e1016627fc06d81ad0852192203bc5ab0aa24b3a031c06302ce002403f8063011e46e40b580770b5605b456281b3905609220b6c031228e46bc06c910d244d05ae0998063011e01a41ac803102c2094c1d0407f8ec6018e031807f0e0215ca03fc68b026601fc3578679066a42d45df8141910e0c2a03fc0630d161aac3528357213a018c34586a50281018e345807f0d56018c43e87010ac504ce85a82f680c71a2c0af8165216a0cd403f87010012023c8dc86890296434c94a8bbf23062ecc289851700c6413c17a826f0166084427283a480c7221c03d8165063a04cc13781eb00c6122400980330596044c20e81d08267084417b85e7090a04ca031c26f00c504ce47a896880ff01fc3458335011e42d48dc816502be05ac099816d08021b7c36c8db304ea1bca0b6c68b00fe05b43e383d882db1a2c2fa86af1736158c43e4133801201fc8dc90b5011e1a2c19a82bb063a1a240a58923125e24840d986ff243e1e643c6816d0266079466b86c50782121434785f512c107960048231019607946d582931e3508c61718cf91a5a109c41688330efa1d7481d906e83cb002406581e51e3e12fc6d841e58196181c81c83610efa0094416884904c504ce4378d191b323a742968445079a17643ac813320b905b619a8921063a0a74827907916ba24b20b5c21102da1a3c35785f50cca2e6c13c8923124224c40b5891682db084418e8599124624bc435892103ca06cc2b7851d122e23d48ba893080ff1a2c18e808f216a46e403f86d902da16640b2815f081a08440f2c5b10012248c497886b243e1e843cf8731104a17b414b89270b8224c20b6c68f00ff1a2c19a808f216a46e42fd816d046219ec33c81e5042201fc13c8923125e24844969027122d01fe36b824100fe09f20f2c68b066a023c8dc816502be2efc0f29133096749ac5844231a372023c34583350bf61abc0b6c5990d4a0f640b682110ade24bc4358931124208c448b416d82da156c0f589df09651a2e34590b5110d1a2e35b8009011e42d48dc85ab026e2bbc93589148cff16ac93543a59b4a34941d28f02863f28a449d831e8cd3009407844e98182089a268c0a1230e08ec4db44cd899a291c48184d11461133626684e914690cae195892a8cc7122419e4649931227ec35f8a028c8f052c3dc417f889605fa320c473093d18d606d8031223e056c0b0808b24c204440ce462b88964a5a314c54114b1185629b86a70b4a0f2428c460fa0a218d417889770c2a1c2489185c10651182e018829a8c1300340a045fd80122e0a2fcc691086e109a2f7c5c10131179605080988bb701d406245d58252088a206c4010819174e028800b025215ca2bec57d0e0624cc27c458595321614693842b05c516f6050827b229d16ee95e82248b73263c44e457d878215f22dac7030d5e45fc4c84591911e26bc4e2869f1375) (ReplayFast.packedGroup 6 0x634058808121aa0adc827814d01c20b1405480a5021642cc8c082f70c7213a422f90d71005020630c80f5016242cc178808d0101042e30c80f5016221dc01980750102246207ac5f1014e23b2040c2c7025a17a404040e594ae02a418840b1824e1864072929f0666042c058863905e21c6a058c61901ca0ad400b929f06660c1409386a90d5a1a8c31880f500a2109417880b104ba2aba085c0e5253e186415a8013060a049c35486ad021618e450080f520662b9c1de81948217049c35486ad0c62166c07a40e581ca074416782c9024e04cc02884250161039635680f501ca049c354903315ce1864356810b022218c409d833305ee02844438eb082770adc00c82471001044609d81270d5240cc02886190c72149424e80a9022104ee09386a92066186405390cd24d21274088c1bb06660bd2085c10b01ca049c354903315ce014421282bb0d5a07bc08882c501423b8c7898e291e223bec08cc13b152d044608880610d524c0c072812720662b9c30c80a10232295c318853b107a43c48e4831f10b904661c280a11df504460288425045a014421287f68217039430c86ad0be6295c1e9853b0785039609386a90d5a1a8c30c864d20a22cd40e880e5209e18741e48f230222046420d915307a63f541cc813300a2042c2e74111824e414430c80e51e461aa43518b35079219340e8861d0d5a04445408cbb0c6249a452b8c2707320d2417b41278d52049c099913904861aa4099913900a2049c35186190cce050452b84a1094629c41e48c2706d20e6497e836314e5050631884a282671ab407a4127a53e0ccc18286ad132e0bc4185410f91f6217a07ac0f5021e1aa430c86311345043e07a861911e20b0a07ac063024e25046188333060a043c7fe80f5026614cc0a0913322aa453c453831f02aa2374108892882ab03d4031812712820c140a09133026614cc2868619056a30c416281e9045a124c1e14141826614cc07a8063024e25040878ffd0c320ad419983050d521a8c18e8141058a0b3c36e91dd07d60554234806906b218cc2bc831f141e221c1a5415588320c7c3798578828314cc4a08ffd0c320ad419983050d520c74108814103a209e4184864d229e089420c831f0af1050629989410dbe0c1c52582770056064c16a4133821e47ea07ac0f5021f1864031812712820c14318810f077a15f40198a9b0965043e318861900c6049c4a082b518620ccc35486a3078604cc087814113161a142a6821112490506182858d06120502087c6a90d46043c1678189131504ce24986310c320ad43548133059e07640c482388267109411341278c32018c4a082b681cf043c0f44077890a20d2031c0e700ee018c04790b52372049c19a815505ee04cc0af80690c66221c75684e5061647dc3bf415f88de21b40df814082ab018c03b8179024d04ce42281790495049e85a807705ee039c46240f58a7620a2073c07700d2018c35690b501ea039c443828481eb01dc09940e78d421a9c1f2850a80ef03d403180770d5a039c004808f237206ca07ac5ab00ed039e03180770a6e1a8435390b5244e2f542c591470c32159428081dd0c96224203bd1b9035a2b9c031807701ce074443b807b035a121407a90b504e2049c1778997166a45e40488aec824f03d40d6848501ce09c48a6806300ee074443b81550c5e18c485a82f120a2044c59a8b7b142204dc0939147057e089c445856a824f01ec94a81d91675039e0d6848502ca018c07a862f0c62107c0f790b523721b3c8d587d7045e0924326899705660c2c093816702be4a54869807b020600cc80f847d1522039c6104249a3722b9c0d6422f91760bc20d6c1ad02ca055407a80770492018c3178631011e42d48dc83e90112098c10781c3045e1d9c35c8137066a1dfa131c63110ee2c440e88455076612a2124c06316123bec09a8ec108aa0cd48e14243894219340e840398bfa00e2077c5fd01dd08de2fe8574846317f43a642298bfa203a0f5c5fd101506b60f5816502aa018c07a8077011e42d48dc81ad0c4e2674236926b18aa18f40e8887703fa0bbc22a82f1142a27520f5c063237242d40aa8165011e06b45b180770c4e07ac9358c55026a18f40e88ec083d7018c07a91b9216a059404781ad16c601dc313865f18aa158431e81d110ee07f4177807b089612841788237142a0e5414f88850ce5074635486a30651059685a8155011e44720aac07702a9049e3068d9a81eb022403b8063011e42d4093887702be059435486a309ee0ca403f80f4824f049c03191c70489049e03b8063216a46bc19a87d7024e01ec8e3824303a247a40b6c99705dd05ae0b381fc82c734bc2218f18826b00248dd40f5845a2864113407780ee153403185330db21b4436f80f5061a0e1a07ac0f500ee153403185330da21b7c04481350786062457c83b70a3104d629988288223425c827407780ee03d603180f50a2214ec603811102ce04d2088cc0702ca057c03185c90b8a262c2e690b507ae12244ab80df0916460c0898111092605761788520826b2d7404780630b9a4c348d785c90b8a262c2e080a1180e0c7418f877481eb023c03185cd261a46bc2e485c5131617040508a570c2e2d74603831d02ce1dd4414831e81631c841144077811e1e5404790b5180e057c0b2807700fe260a03bcc0702ca)) (q (ReplayFast.packedGroup 6 0x3b5a007c04507c50036006802b265e003a008c3e103261202006c009001a00ac2b38569002200540f78411002e233435d82650e0e40fc8918099030618742408c7d184e1b9408e8a7e802f003401585670ad2004400a841102de119c1868772802b20a41de932f02de2b9c00a87c30a2e101c8cc80530a7d00560b78829265e2b9c208805104e20c34019807b0f8a238c576801b089e05f4027805700662b9c03d901f00da12241a6880906410046008802b001a15a42b381ef1e2636a469480510ba220a401983bd083e3bbc0b784111e1e15ec18680151e2a113c7898da90a5234a4434806d0296178410085d8802b14a41e686911395004601581ef071d003e007802b001a2b9c0288132801f00ac00680510266024c008800f002a435c0568660801f004400b80db01ea003c06a88cc802f23340088567001a00ac049805308fe1b3c823839d002e003c06ac1c301ed014e0c58183032619841f3401180a60044018901e8023014c00880d5099d014e049802b0ad2003424084e700f6003401584810ad211f406d864500a2024c2738053021a003c6108111095e1c7414f411180a2478a086c0db01eb00c400d409380560034018807d0126104435e409380fa0144018901f0ace0f54115402b805611340a0402b801a024c20880f5001204340f7831f22fa00ac67c40f58282187422580f4805700240158c8d0282046c0888d9a8283024c00681ef00a200240a082bd1b563c6412d8ec7095e335c5604141828204340f78adc82830024006810d005617446468daf1b62008c4118509180104360068093021a002476e410d801207bc00680931db2367c0158cc30042050429485690ace118c12d8ebb038201442578d1f1b3e14a476c85d10ea61d5c3be87d5103a051c2cf868910c6178418f8ed51d2e3c9c55e84c90219051e68f85090aee14645df86190c2e0be474b8f27054d05066cf852900a2174476f869108c6096c75d84af1a3e0f343ac8757104220744f18848827309ac250410d8bb225d46cf40b99f263e647c780471ba1024e05c8093204615a40068829083e112401981ef001201446958dab1e0e14a406685d9153e0af207ac569071a1c0495440b9812600340048f188127408c2b4800d03de03d40a08139028e20a4224810d029a1114313809301723f440238dfc821b15a44148449077a00340b784b50272189c4d58265032215a441484490066408c1de800d245e04e431389ab0219053609c86910ad220a400681470c4e26ac07a84850ac228ac0a68a470dee4b843fe800917ed0536242870b2312125c5068907147a053c3c241478286003409c86271356408c2b48567077a13140048d271a5e12c46914139a4ea03d40a08455077a04e48618db08273112422a814101ea408c00681ef0272024c05c8fe0827300342b3856900a21124262845513560e04811825704a239b40368139245e04320a0d023005615a430f8829083e11241b381410012332a0a0c1ef0012321c6468047804a011a07ac61f001a00ac07a81410012334a0a0c141005603d434883668283003402889ab117103d60a190230ad200342b3814124ea11544d580f5208e11540f78051077a002426281470d2222e20a3c0510ba20b8c7818ef71106007c28f88b320ca3baa09cc0510296462409c40f5801a01440a0927508aa26ac1c08143204615a42b387090e0e0ef400484c501ea1054086813982721a447818883116504e640483a4821b02240158051021a198435c901f0f2e06340c2813713fe04e419d82a902b905060a08143889249d20a0d023126600340f78009012734bc785801f012503d626388c709862322049c5851a5e3c846d78047879a1d6c39c87530faa13841fe84c920a500ae0068411043e014482c8a8701ea00ac44280930a36011c025918912fe275443b413b9e02369412d8c5b1d8104b612989411ff9014e029805123c6006498880538ad21f842b3805302c2056c2008089156a04ea029c15b02c200c4028812d02820a54089805282830e6c0e992b2825b05840ad8401166a04b42e1837a8277003402886bb026705ac8f28b10825b00c459a81ed09ea126400d41278e0e0262088c21d0ace0034208834702de14cc08882f10e1248bc5d283370e16128c22a830d078601f43a88993001a48848c2887682230b5c3e7818306a503960288a891666039400680f50d06416490d9189094245e40b6410b97f2221207ac05100ff00ac82c90b10fea01fa072ca890a6620ea052c07b2435020605890b3010214cc178900905ee038416482c700be018427480c30285020605880a50102186433e8c1d0be20adc00c919510ed020604080c3016242cc07286cf014a02040de818301c203d430c863908960d1c1e384a081eb020405890b301ca038430c86cf014a06f40c183ad11162b9c0fe40e5814a02c435a40e1a01229ca052c081030202c430c86a70d4201340708319058a14bc57490b3018629ca040c0b12166014430c80f501021a9c350804d01ca141415882c9058a233c1948ffb014a06740608a72814b01340c682f502160312040c6190162020448c82f5058e19f40ce830f014a042e1ae8068814b02c460380630102137448c82c7033a4c4430c82f5028e23b408580b121660144188870305ee18e4113890514e2128423840818c32) (q (ReplayFast.packedGroup 6 0x332201ac0351dfe004c77d803b0ca63c0a01dd1cb006a00f401d86c0807b07bc0348a068077004c77d803b1da610d477e403b80263bec8e58f03086e3bf201ac0131df600fc77c8035083e108c01d40359dfa00fc77c8da5002600d4769803d039245f402e81ef1d820d3c09a405d8f4e1f5429980131df601c474c880d00dd00f6009803f006a11744de4035807e3be46d280131df601cc11d91cb1e0600d43028cc90042195c75686431c4e07c401e80971dc211ac25e854b178e215c3de81c7020e1c9c06880ef00b9025e29a81dc80e701cc8e58f0280e736947808529007e3be40098efb0d2201cc418826080e71eec780869100e6014409d4073807e3be46d28013006a33242608ead0a6a3bec3218e27097a01be0ee8ee0806b14d401a800b0751010e014837c807f369401f84531e060a8477e8f0100263bec21b8ed303921eb4410825b0bf209447608e991502398201fcefd1b4a004c77d8531047600fc2298f03086e2a241ba88531da607c48be403f854214c4009823b007e3bec77e8ed3086a04f201fc1ef21f2149a01dc3ef1da500b6299926c802701bc00981ef005a3b4c909813c805b00b4781803b0a76040a016c03b007e112401f801303de01bc6928da5079a1d5438987530f6614b40168cc900760fdc5c080431dc249d477f80a32522140c97986030c02194492a85b302b9010e01f8013007600b45b09275044d00fe0378d251dfa11140e980138076010c20f803f002601cc04b90230c41025e01d8043083e00fc009807301623c0a039c10d05ca294c18a8572802700ec021841f007e004c06d929b242500fe021809b007e18840168cc91dfe369401d87e90eb605fc0098273038100fe04d80431a4a3bfc6d28523005a281c6648ee1007e007c01d83f717021fa43a287530eaa06a407681150f661c4c38683cf012e01cc118409b80861134781809b006a02c676984411df9028e0168cc91dfe36943f487550e261d4c3d98523140e00ec1fb8b811dc2028c3a2850325e620141e7864f0ca216dc2bd857f046d010e021806f1a49026e14d803a80df182c01d4043805a332408d8ead008600ec6d281431da645f40f8806f1e0605940168da522fa07c401d8cc91e0204d401c884d1d3101be2a9844b0c2e05dc84385330546169c4d14043805a332408b803b07ee3bfc6d280431dc21fa43a287530f664a442819255013645c43f14043807611cc016899b0892127a01dc02d008600ec7818455083e266c021803b1e06116422a80b11a4900ee021802d0076369403784571a4a0f340f78a070d3a07c2037c03b1df21814021802d083e266c0378efc83170bec87c406f805a33246d288d31d5a3b4c0108b07180207c40b28f0080773be430280430ea61f54037845700763492037c75b0f5e010c20f802d19923b4c0118b3c80873be40218f030316349403787530faa055a037c18b1a4a36940218f03005a0f340f78a0703e21a74037418b805a33246d2802100863c0c0c58a072576062c77f80431e063be40168cc90ea61d6c3d781cd15423b4a0e6c7d51df2010c0c5802d140e33246d280211e06236474c8efd151e0c9c2708eed0d220eec780418b80863be478190231da610bc4de41658a621f82021c0431df21134692842d1df9010e016804303e2062c50340438086113469240439df2010c77f86d30219010e09e8ed31b4a14ec8fd8e990c2200b466487e90ea61f5401dc3bd1dfa105c776402d8906369401d8693005a484c01dc02d250e188401d8483005a34946d292871e060f343a987b315123bfc30d8e270a8a0594224832d1dc2010c1c8849e82cb120c016928702c900ee01681cd250e073c01d927b03de107c224816582ca3bf20e7c1cd250e3c0c75686551dfd07360168d251da607340e7402d805a113478182691da607ac217829b1df107ae6d2806904d23b4c0f7917c83d33b4c03481ef0279073e1028add1b4902c60e6806f0a663b4c0f58ef880e302c45fe406f9da63be421880cd039a33242428561004e3c0c29581e91b4a07b4287853104023b848be813500e2073c0fa82a51d8201bc12283051d3108067818da51da6073466484850ac208040f781f503e2427c1528e9884033b4c21886c083db3be40e68ed303d73694218917d03de44040f841e99992046c75641dd8aa204420e6c1cd00d23b4c77c843103a707bc36041cd839a03942259228839b120c6d28ed314da3c0a0e0ceff0f5e3b4c5a28cc8837f16b40df83bf05bd06fe91581bf229e083c35680630c5e185c86383bf13ee0fb42518ae713023b120dfc6ad0d4e0dbc0c283bf07b906de2ee8ada836b14c408841b382e61ac20d6c63b018213720cac06d165649aa0c5c553021906262a98535022105e66cd8ea7116a45f20b7c0630c6d05b6289850f022105ae1ab811082cb3be47818da5008e34920afc2c5082505763f2822882ab14c41164133805e2a1c099414d801232fa0a3cabf07b505060e680f8826714d401d8001001a27fc26940d38fba034a088c56b001a15c2086c3af001a44fa07bc65b0a624c1c1ec40ab8156419a07acae70809035616c81b71339022e0da91ad011502b600685f68127175c0f54057809a452a029c70b05ed013e2e085bf008a227c2b88210808b0034113402b84a6119200bc00d0459005621e8d1f0872) (ReplayFast.packedGroup 6 0x54c26a4015887a005476c4117801a18a2065c1170286489c06580cf06a203a4006865d028a00241df81f702e60c8c22d90b90d0e0642065c0090b5615840658168828b00348d182f68287050c2e1800d0e122e9432e89da8287003417b411790ee05b4910800d0f55032e065810d001a14cc3f0816d180e0bdc380806300a20dbc17981831282045a09ec6a302d5032e09e8007019611342d581448197056c76481431d3e0f0476d8f171a5a110c065814f10cd056e1e08edb1e2e1ab490b92990bfe185c20f8f09028a1134696802702b61e9c3ea8417077e3bca0adc3771db5051690b86130c2e001c29b8f11265e183c57341438a6e001c2d585e0800f126c31488a31d92001c30c88470c2a018c04081bf017242e40fd40078782050c4238063000e00c4026806c82873c5c76d8ec91d3e34b45698674827b04342a0897681f72efc58640f39db236ac6678b771c5503a62a881b4819f153c0da40b589420c5a053c10d12ee153c2a681d0813736dc10a82091935025610e866e80e7026c17b816702c201cc8d6815b049e05840ad8073014e025456440a7811e029c031800d00de00c40b3816100e646b40428b2b0112070c9358a83041e160443b40a785ee026e039809b0112070a04dc16702c201cc8d6803111d600f40b391a3010a2cac03bd26b00dd01ce018928900e600c48e480851656056c0b0809b13ea0bdc1788077014e018c06784b7242224740ec83b10169029e4fa825902de04a204dc0a70136023c0428b2b05e601dc03980e88137059c018809a814f059c01889f501e6029c04dc09b0d9a444a079c25900c60a3a053c085165601cc0538ae701d3018c067c3f910563f4a053c16700622ae45304073810a059c01880732512414426d407382c200c41d080fb00e6029c006884302ce468c0428b2b15ce18dc972920b1f41029e0b0816723420bda042c0a7093e0214053c08f04a50216226815b02c200c48e4813d01e618d40428259033a04a405380e9019e08d209ec0312392018c226816702b604f418984a3217205243b78af6827b059c09e90b9094504f601891c914d504ee00b8358826b006c0ed91fe8053109401f4023804600a464641038582040a023c42b008d04be38484d081e7060c07940a3814601a200cc019047d01ce0288072823f357c3dc41178a1a061a08ac31d0971042e52e8466820f1244116410384ea13aa079c1930a7903be2d6853881db012c47040eb8a1a27f2072c58708ca26f206dd2ff1249036601e8c7481a3284c10840cd80f609fa062c33b00c60ce205cd26b002502c610e8129021a0bc44bb808124b5026e59890450fb500060b983410001022e2f5838480eb28f451c8a2306be22c2039c5c30b822202038c595095901964bb810c807b0024009803d009a06ec03a80c50c3608f43858384807f1f04894403d837600f401f85da80831c2c05f403f807a06ec06280a7015200240288013011e0f04046870b0082174c201872d05e600fc51d86c324c245dc40188ca80830144109403f9af6004a01ec0691512186c01e84e90376023c1f8830310fa00240098c5305d607bc028899912c6271447281cb0bba36bc6978e6b004a41bc11980eb0e2d00f60048013007a01a402f81ef03760144451870b011e0e1406083c1077e0fc43f8839f0f46335c5618aab137900f600481bb10ee42e41b783bf0da2004c01dcb7d0709000601d9287007a00040798071005f0e14037400180764a1c01e8001078200bc2fb800910ee0654009403b807e010401d803f00d2017c0458985031d00fe032803f00de00f4144838480cb00fc032803d00020f04017805900e642e42fb817501362c5410d84f920b205f414686cf0d7a282c42a8286813700f4000803f019901ce01e8001078201bc2fb926a807f019401e8001078200ec241854700d211240ff841f0172400c004803e80cb00f4000806500d716ec0354065878200ec03292870d6e112401e8001005e014407983bd011e05141f981750349019601e80010c5a00f400082810a7600ec22783c100a20a24566806500e62b9c7c8407388f6026c29f40658b2e00f601d803d00e601941bf80b0819b2a3476240b1805e0ef452b828b01621184207840713fe0e7a058c3bd05161b7c0178451117e02c406c855503c50196039803d007600bc224837f077a22fc145806900ca028e0618087035901ce01783bd051601ca01ec3c1005e4a1c8e58ab10a760ef401e8397255602c436f80a281631f14043810a814730d43e2812f013746ac53e407396fa0192038c289165101be0048012807b0b7c1ee86170c32135a01dc03b03fe00bc1e5927f00123b2c3fc803c807f07bc0ff8d9d1d92388c01281c4807b3b347638691088a276201dc0f9011e00bc59b403581ca15ca007c04b001d004e00980690079004e01a8d2500263bec01d8071007e3c0c93f806e80e336940f780711dfe00d46928025007e3c0c037844f1df2033477e841f00263bec83787530faa0ef477684a7091a0ffa038c0351a4a004c77d8071023e3ab2038c0131df600d4692806f044200ea037c013007a00d410681e880bb120c8be403f806a34940098efb0076120c01f80351a4a004c77d843f0d8100fe0098efb007a00fc11086531dfd00fe0098efb0cae3ab201ec0351a4a004c77d803b823a)))) (q (q (ReplayFast.packedGroup 6 0x2cc1df8660803b020c048804b047601440018aa704aa01f42ae830125fa013c95c905115220eec906801d119a0372048c23b0055020e034800306b101f6001823b0449013e2ae92fd0b8211e41ec807d0e0e305c2038617009d01f62f792fc80ef46240b98341110e2b8a033cae70169019604781b2808b026c679403f8f66412201bc5350fc100d6080908f0a4100a600580290ba900b600182248057000c1164029844600460038533022225dc39d854d005615442a7801115ce00a400181fc805700ac01a802d00ed00d65448051007a15cc20580b0805b00a4299811112ee1b4c3f08003000e1c0c27f91a9207e0bc40c1925b0afa2262014c0290a66003417b8365027a0192003c02d022e003430f83c300fa001c0b68037077200d42128770806f00b400680070f82241429985b90e0600fa01ac02d001a00fa003c009002604342a7862b005a003448280070a664c1409c926a805b00d4299857311ee00ae05380ca800f001c028800b0059001e0038051000614cc053808d010e00ac8d5803721f2019a01bd0b3012900ae028803e800f02045fe4003878200ac05083bf0006001c00687bf010600dc03185c107b619840398091026e27fc0628b4d02be0abc0228397182d00ae00380370b5200ac8c4806300e6048c3b9804e805702841788007006e46242d480630006003402884a10946028c60b90ff242e078426f802a81470bc425081130946206c20381df042e00aa050c007006e4624001870904aa17942e08085817e004a041d227000e000c00685c3230e00dc02884f5012204d45438982809f002402740538b16020c97d8660806f001c2d5800700a2000c6188973008a014c1758709006d014e0048007077e014c001800d0f7e05cc1a080f51d8e06448ac84cc80a70f04001800703de049c050870b009b05cc1a083aa806f09540f28108800f00dc00380a2806f000c01b8129078200f402681ef011e040442386ad21aa12aa01bc0070006017c06080c3077e01bc1c2839f00f200f41784007800e000c89c86d10d9a06f40479181009a454404383bf07be00dc4238128806f00f410d80c10c76309c16d833d03aa00240fb400780a615f42d2917f006e1ab48dc87030936000c29b81ef0e7649742268181000e47ec24f90df086602844c082b8800f1ab424d800303de107c31782f104da185415d8159000e07ec71181ff1d7a066c75d4053908e00de1e0870b05e2014c05e8113019e038401b8085223a2bda01bc0e1006e033c05e81130006014c2cc8703237216b44f08aa30d6603e40f0925b016e068c2c381ae81c300dc18e8590810b05cc0a481b91182021409b4037800602f407180d100a607bc01b83892416038201bd11d006e4b946d88add1dbd00de089864d237216b42d2925d0d4a03bc19c85190302173415586250636086401b40e38a62178c07487c10e0616e2070d11d017a000c02980d107122bda068c51503c203aa067c0530e762cac4b8817301f2290a05ec053223a26f44d78487137d02ae03980f880a7014c62d8053015606c4385800303de119c23283bf019e13f436680bd0296456c0d1911d023d02f605e833c819f060c0c281b90cc602f64a091530215014e05580bd019e1c2c88e9151036a05cc8fa8052819f021459540bd815606c4385800303de166405e817b02e644741d540bd88ca042c0718171017902ae05580cf063a034401b861b20b248948fe859081a3033c05582f12372054c001925d03020a6416288f924360382067caa30b1e19dc2be91b912821cec129810a815745fc2d5810481470024415801280a7123c1d5400380a601bc1df800280b723bc4f840038146016c067889f04222fc405588190b520bdc384800f05e6000c1658582819f028c05585c1230e0bda055c0a300b649ac47a83bf01a1028e2b980090cba182406580cf05ee02ac12083c1014502de4c0867d02e5016e02d8009007a01a402680510b32040400983c1011e028c05b86d906322604247894b127224dc5e2891b215244cc6bd40b7807a01a400483c1009a028c569808f00b602dc07386c312d633046ce89b51c45039e02b803d00d2002402883c1009a028c04780130202016c8bb85eb01ce454486a91811302123c6bd40e780a200f4034800907820134051808f0026016c0cc81e7037a0b146bd8115091d016e047803d06820f0402d806923021aac35283d901ce04040048069009a014408180a30816004c36183731af5039e1e0800900d201340288185014609ec00982cd0d86050c6bd405b811e01a408086d100a200f419c86df08ea1b64004804d00b60c6a051c57300d2168c009865d0a62039c1df8d7f195a38540a381f50145039e03485a30026197402883bf01b632746628331198d028e56e8ecf1285016e1e083bf016e028c01e8129011e040417683410d2a0b24162918101e603dc1088840809f2334502400f8276003c01e84ff0b52016c4b9812f04761c2401e91270f7e17ec009804f1862041c073405b827604bc27f805b002504ee27f800f020b0024009803d1055003e00785ab121a4c2438286a5027e177a007c14f020a003c2e08254801f041409d814f028a4c3c2d78589001e15220a7c105001204ec27f8013000a2b320a2c5370a62177a0a1c3bf16f904ee0aa813b0e120c9209dc36b0276) (ReplayFast.packedGroup 6 0x1c4c5968ee912663c8401b8449008d00de69781570c823c2a014c00d004a34bc0088f210ae607bc1e687530f66004c0128097006e0102012ceb71a5e006408d8cd2803334bc03480191e2600a478e80250cb23ada012cd2f1b5e009430d8e2f00d2006478980291e3a00ec0298ee903de41bc01f8752807701a40f7803a805307bc0368daf14ce3b7200cc01900da00a200cc06903de34bc78e8daf004a4b346978daf00d207bc009801900a6015c9438f21079a1d4c3d9804900833ba47178b67077a3bd201dcadb02c63b72014c0691b5e07bc013cadd1db9006676e8d2f004e415c79080071e3a097c1bc400d801a01a400c806f00521c2401d80408053003417b4019809a003403c814c802f01cc4c28028801f08b4319800e8017005c013809c800b01bc001808100fe0064041804b000a18dc20f800a803301fc04380050106012c005c99d138a1bd400c89c7137a26bc46b89e9092e0d143ce8799138226fc41c800a810f107c004800325ca267475c4083800a01f4037408186e201fa025c07f0e7601fc27f800316560024025407f800a002401e801280d717740094001800201aa03ec001249d01e600080da80ef00040964075800202e2038c001019901b6000813280cf00040524065800212ba030c00100fd017e00091d880b70004129405780022ca2028c0010c5900f6000882a80730004265403580022502017c001181500ae0008c5a805300048f1401b800201b200cc88f0003014400089c4801719ac31f8093258900060058019037a000c00085da803300bc054800115e20064005803d135d00660058087138602a4004803d00060b6400c83b10ada006c53b8935102604ac8ab8af28037035c2e283b1001600f4001806f09de455406383c313020ce407d84490055006600582d90012270c83e87a10ffe000c00c8901167223f449a8a770322006c2f5869b2626295a00dc9c30016021c04680a9007a000c000801b094202ec2af89330766262a00dc00900360bf447f401b801600f41ca801b11aa09c200cc1311381002e02b80390002002c0dd8b2118ea023c1168029006a172c367820700320cfa02bc3f3001726740008039045a088c0c4800b001200e40f78add1b3500e64af80390de6252403780390de601444a5808f11a200041ac84850df635ec02b9143128e4b2406340578de6023c468831d065e25ac1b6894c80a700040be404f8bba2712007c00f1295013600682e880770014823402d9e3a3c7c3488f168017002475340018012004c01d838501520004034805f00c2002c1398ab1077a021c1ee839f144a1f12005c053001600b403481ef007a0024905808f06820ae201dc00100d20184047803b04e60a2201dc009005a01a40f7800b007a0132005d181005a002c000808100d207bc01e821b00120bc43e784a115ce0e3a005c02d00c600040408009002601a403081ef007a086c00182d90016016493f82731562460420f83d105e2080c15d8f131e2238a474d8f0501a6046438c4001801200b40098003009e0ef400091810d1e00ea000c02d009e023c01e8000808f3c640238f0a80a701a403080c30182023c1a1404f8182030c0348061011e0d0c027802d00060f0c06080c300d2017c23280df0925013e01680c1011e013c06180030012004c03481ef0016014407e8cd7146606dc43e404f8182030c034805f04ce01ec31d80df01c900b60168039a3020dc44ce800900c900b6034803900ce0024009804f070a01840618079005900e601c8b21133900e6034806f0072013e04586d1070a1fc400581ef078a002406c899d00ce3aa475a84690a860e2c3d98811152e0efc75b403980be018403783850152002401c8913009606ec03c830105a203b2025c99d036500e6030806f070a02a4005803903760fcc63a86d116fa30d4390830100e20e6a01cc05f00de0e144ce80670152002425d81b2805b02a4005872125660e6c06186b90b9a015c03d8595095a0bba015c4ed0012128c3408012803b00247644017888e00e2007c0050bed00360568005803a00141df8ad6800b00149978005000608ec037801d00a2166433f8809001e0024439892b005a189c0068b3515ce019c06a8b6300ea069c087400d80a201bc00480050476000c43986270cfe003c016892b10121bbc2cc805b05ba0d6c3cd882f0d3219ac33688b311420efc8a94005800616ac002801700ee01442d5801d077e2b5c002800d090a005c4388069000618ca00bc05100564164028921b231201bc00e83bf15ae02fa002c0030096001400b404b80a201bc00e83bf15ae000c1b8800d00d218cc44f400d801a01a400685a9000623da016c32b1011007600e800d00590076034801d00064bf44d2402d803a000c2ac401d803a014400185c1009e012c034920d03de00b42ae8b6106020f0412a8c1700a6186482d8997001205e2029c01d009e01a40068051005a4ae425183c116c2012c9068464805b013c034800d0059013e027802b801a00aa027c003009e45dc4d2404f803a000c21080af23fa11dc1c9901705a647dc1558c16803b01440018593003a0c0403e401d8006013c1cc823b142a014c00e80d120a2416c14a8623010614642c48661031a464c15b40838006170404c87010476285402987bf0d0614dc24a92310f69013e03e92fd2566)) (q (ReplayFast.packedGroup 5 0xc00c8013001a177443e820f004900064998000801b00344e24025801a01f2011c00d146500860068a5a803f0034269401b801a00f2007c00d009d000600783bd0002000c00c8a4d0036009400f80231b5a3c7c78b8cd1002e0084696844510fa2e6c038915b0296027c0788f091d3e11244534023801a004c000800300450096030801b8002000c1a683bd002600cc00180270d72006c0448073026e473443b401b8006006a007c001000600940074027801a01d42be8026801f000400f8033001e0e0c23083bd000600a4064802b0d1e1d9c90e840913fd007e00080030032007c016402b8002000c00c8013005e0944015402f801a013c6d6402b801a00041de80290026000c00c802b09f600f2015c00d0d72004c0c28767261a0fec7344029801a0004009800300be0214595857d06820d34013c00d0071003e00680010d8a004c1de803300060064287837f146600a46d6825b04a20074734802f244213ec35c807480030004013887300563ad400783c10031003e78f8cd10b32003c08d8d2c80570034319822d1296004c014c3c10bba0062013c00d002636b41e08023809e006200fc00d009e004a007c01f2046016c00c8e7b04b600940ba800e803f006400f82511cb6096c0328eba803f007c22080290031007e006802300b60064519801f004e00a612d82bd00ca3b1a013c04318021a443d685ff0fe643a403b84a50296136200fc0230032007c60082510c0a398c12d80651d85007e00c8f07199e00942ce84c11d65006600c801f19a636bc014806903de009c20f845722fa3b72013cdaf003e334c00c802900d207bc0a0802680533c4c00f8cd300523b740368f1d0056194c790402b9e2600a40158edc8053007c669801900623c84014842325163c2a014c00d00523adc0188f211b5e007c66980370a662b640f98b3f1c5d00de0148daf1e3a2b845e74031887636bc00f805d19a5007e00f8059008a0064018803708ae02ac02c801f045a011401880370032115c03b8e7b00c643443388eca806f009c6d74031803e016400c802509a900ae8e58018803f00a475b801f1dba36bc1058adc80530064012c073006200ac00dc01b10ed007e006801923963c8429a83751e163c641f7841f20463c4c1de8daf1dea008432b8eb700e6214c71781f503f23a8495d92b7064d006600c8cd31a5e0474006801919a600a4012801f1e3a00447908edd1a5e36bc53681f51c5e07bc152818b1d41007e00c85611bba36bc014825f00323b7469789cd0f621d74669801f20dd00a600c8daf005201140cb8f1d1a5e334c00f811d1e2641bc3a9875b0eaa004c3d987d50e4a) (q (ReplayFast.packedGroup 3 0x15f4001800f0022018c07c80090e5a005400386270032004c0eb870b033e26bc17386f90cbe00042ee805900420492008c0090032018c01188e922fe16d40d089af0c4e0b9c035865e801f002400d80128017107c0018063006a4c44005846700e22c42005c009162236a40338071199a04845328a6f00223c42001c08300fe000c92e81850b5a007c02880030c6608b449240018002004c07f800c8003000c00c8013005e000c00c8013001e000401280030032334476d825b003a005c696800300322b7443e81ef042201ec5cd909f00aa15748bb901702a23a7c126903d04de1dec005832909123c7c3548340804b) (ReplayFast.packedGroup 1 0x180010009000e00480190002271c2ce800c8003000400784850e7500060018063001e00040058497001245fc2da89af0c4e06ac4df4001801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32647 : (runProg 6 (evenMask 217) (s32647,get4 s32647 0) p32647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h70 h76 h82 h88 h90 h100 h102 h104 h110 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have u60 := (R (R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100) u124 124)
  have good : Claims4 f s32647 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,(R (R Z5709 u36 36) u100 100),Z979,Z979⟩,⟨(R Z2107 u33 33),Z6567,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u49 Z2914 49),(R Z7278 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4802,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1184 22),Z5968,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2240,Z6708,Z2240,Z2240⟩,⟨(R u127 Z3163 127),Z7441,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,(R (R Z5152 u36 36) u100 100),Z512,Z512⟩,⟨Z1470,(R Z6199 u82 82),Z1470,Z1470⟩,⟨(R u49 Z2509 49),(R Z7044 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),(R (R Z7550 u88 88) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5459,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1756 102),(R (R Z6373 u88 88) u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2718 49),(R Z7190 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3559,Z7697,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1016,(R (R Z5761 u36 36) u100 100),Z1016,Z1016⟩,⟨Z2137,Z6607,Z2137,Z2137⟩,⟨(R u113 Z2956 113),(R Z7308 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4839 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1254,Z6020,Z1254,Z1254⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6768,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3208,(R Z7499 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z5223 u26 26) u90 90),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1504,(R Z6227 u82 82),Z1504,Z1504⟩,⟨(R u49 Z2544 49),(R Z7086 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R Z7566 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5518 u26 26) u90 90),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z1817 u97 97),Z6432,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2781,(R (R Z7206 u82 82) u88 88),Z2781,Z2781⟩,⟨Z3618,Z7726,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3865,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5780 u36 36) u100 100),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2153,(R Z6652 u104 104),Z2153,Z2153⟩,⟨(R u63 (R u60 Z3025 60) 63),Z7345,(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨(R u70 Z380 70),Z4888,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1364,Z6131,Z1364,Z1364⟩,⟨Z2351,(R Z6795 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3235 63),(R (R Z7515 u88 88) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),Z5267,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6288,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2596 49),Z7117,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3437,(R Z7656 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z6488,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u127 Z2840 127),(R Z7233 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3663,Z7796,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z179,Z4761,Z179,Z179⟩,⟨(R u22 (R Z1101 u6 6) 22),Z5846,(R u22 (R Z1101 u6 6) 22),(R u22 (R Z1101 u6 6) 22)⟩,⟨(R Z2185 u110 110),Z6682,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u60 Z3096 60),(R (R Z7404 u88 88) u104 104),(R u60 Z3096 60),(R u60 Z3096 60)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5103 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u60 (R u12 Z1404 12) 60),Z6167,(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6837,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z7532 u88 88) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z5420 u26 26) u90 90),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1631,(R Z6336 u110 110),Z1631,Z1631⟩,⟨Z2647,Z7161,Z2647,Z2647⟩,⟨Z3500,(R Z7674 u110 110),Z3500,Z3500⟩⟩,⟨⟨Z952,(R (R Z5580 u26 26) u90 90),Z952,Z952⟩,⟨(R Z2028 u104 104),Z6535,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2873,(R Z7251 u82 82),Z2873,Z2873⟩,⟨Z3719,(R Z7832 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z983,(R (R Z5713 u36 36) u100 100),Z983,Z983⟩,⟨Z2113,(R Z6576 u104 104),Z2113,Z2113⟩,⟨(R u49 Z2926 49),(R Z7285 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R (R Z4813 u26 26) u90 90),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1191,Z5991,Z1191,Z1191⟩,⟨(R u60 Z2248 60),(R Z6748 u82 82),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3177,(R Z7469 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),Z5167,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1480,(R (R Z6208 u82 82) u104 104),Z1480,Z1480⟩,⟨(R u49 Z2518 49),(R Z7048 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R Z7554 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5466 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1785,(R Z6384 u88 88),Z1785,Z1785⟩,⟨(R u113 Z2732 113),(R Z7194 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,Z7703,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1020 u82 82),(R (R Z5765 u36 36) u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2141,(R Z6615 u110 110),Z2141,Z2141⟩,⟨(R u60 Z2976 60),(R Z7315 u88 88),(R u60 Z2976 60),(R u60 Z2976 60)⟩⟩,⟨⟨(R u79 Z335 79),Z4855,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,(R Z6102 u82 82),Z1273,Z1273⟩,⟨Z2301,Z6776,Z2301,Z2301⟩,⟨Z3216,(R Z7503 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u12 Z591 12),(R (R Z5228 u26 26) u90 90),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u22 Z1514 22),(R Z6240 u88 88),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2548 49),(R Z7090 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,(R (R Z7614 u104 104) u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5525 u26 26) u90 90),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6442,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u102 Z2791 102),(R (R Z7210 u82 82) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3633,Z7732,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1077 22),(R (R Z5787 u36 36) u100 100),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2164,(R Z6660 u110 110),Z2164,Z2164⟩,⟨(R u127 Z3061 127),Z7350,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4900,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1371,Z6146,Z1371,Z1371⟩,⟨Z2358,(R (R Z6799 u88 88) u104 104),Z2358,Z2358⟩,⟨(R u63 Z3244 63),(R Z7519 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z669,(R (R Z5273 u36 36) u100 100),Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6302,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2607 49),Z7127,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3460,Z7661,Z3460,Z3460⟩⟩,⟨⟨Z926,(R (R Z5559 u26 26) u90 90),Z926,Z926⟩,⟨Z1980,Z6496,Z1980,Z1980⟩,⟨(R u127 Z2849 127),(R Z7237 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3689,Z7811,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4769,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1148,Z5854,Z1148,Z1148⟩,⟨Z2189,Z6688,Z2189,Z2189⟩,⟨(R u63 Z3126 63),(R Z7408 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z459,(R (R Z5108 u26 26) u90 90),Z459,Z459⟩,⟨(R u60 (R u12 Z1414 12) 60),(R Z6176 u82 82),(R u60 (R u12 Z1414 12) 60),(R u60 (R u12 Z1414 12) 60)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6865 u104 104) u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3262 127),(R Z7537 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z5425 u26 26) u90 90),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1653 u88 88),Z6342,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2686,(R Z7169 u110 110),Z2686,Z2686⟩,⟨Z3510,Z7680,Z3510,Z3510⟩⟩,⟨⟨(R Z966 u81 81),Z5591,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2040,Z6547,Z2040,Z2040⟩,⟨Z2880,(R Z7260 u82 82),Z2880,Z2880⟩,⟨Z3737,(R Z7838 u110 110),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z987,Z5727,Z987,Z987⟩,⟨Z2121,(R Z6587 u110 110),Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R Z7290 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R (R Z4818 u26 26) u90 90),(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨(R u22 Z1195 22),Z5996,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u12 Z2255 12),(R Z6753 u82 82),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3194,Z7486,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),Z5186,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,(R Z6214 u82 82),Z1492,Z1492⟩,⟨(R u113 Z2527 113),(R Z7054 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,(R Z7558 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z750 79),Z5489,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6390 u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2743 113),(R (R Z7198 u82 82) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3593,(R Z7713 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3848,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u22 Z1025 22),(R (R Z5770 u36 36) u100 100),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2145,Z6622,Z2145,Z2145⟩,⟨Z3008,(R Z7319 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4862 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6110,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2318,Z6783,Z2318,Z2318⟩,⟨Z3225,(R Z7507 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5232 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1529,Z6252,Z1529,Z1529⟩,⟨(R u113 Z2568 113),(R Z7094 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3397,Z7640,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5535 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1899 102),Z6456,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2806,(R (R Z7214 u82 82) u88 88),Z2806,Z2806⟩,⟨Z3641,Z7758,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1083 22),Z5825,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2171,Z6667,Z2171,Z2171⟩,⟨(R u60 Z3082 60),(R Z7381 u104 104),(R u60 Z3082 60),(R u60 Z3082 60)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5063 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1388,(R Z6155 u110 110),Z1388,Z1388⟩,⟨Z2367,(R Z6803 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3250 127),(R Z7523 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z693 u6 6),Z5288,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6316,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),Z7136,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,Z7666,Z3467,Z3467⟩⟩,⟨⟨(R Z939 u17 17),(R (R Z5565 u26 26) u90 90),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2002,(R Z6508 u104 104),Z2002,Z2002⟩,⟨Z2859,(R (R Z7241 u82 82) u104 104),Z2859,Z2859⟩,⟨Z3694,(R Z7821 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4774 u36 36) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1168,Z5890,Z1168,Z1168⟩,⟨Z2214,(R Z6695 u110 110),Z2214,Z2214⟩,⟨(R u63 Z3139 63),Z7429,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z5114 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z6184 u82 82),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2468,Z6877,Z2468,Z2468⟩,⟨(R u63 Z3267 63),(R (R Z7542 u88 88) u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z730 15),Z5432,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1657 u88 88),(R Z6354 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7176 u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3536,Z7685,Z3536,Z3536⟩⟩,⟨⟨Z971,(R (R Z5613 u36 36) u100 100),Z971,Z971⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6554 u110 110),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2896,(R Z7267 u82 82),Z2896,Z2896⟩,⟨Z3745,(R Z7845 u110 110),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z995,Z5737,Z995,Z995⟩,⟨(R Z2133 u97 97),Z6596,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2947 113),Z7298,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4825 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1202,Z6012,Z1202,Z1202⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6761 u82 82),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3199,(R (R Z7494 u88 88) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u12 Z578 12),Z5211,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨Z1497,(R (R Z6220 u82 82) u110 110),Z1497,Z1497⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7082 u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3326,(R (R Z7562 u88 88) u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6398 u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2753,(R (R Z7202 u82 82) u88 88),Z2753,Z2753⟩,⟨Z3614,(R Z7717 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1063,(R (R Z5775 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2149,(R Z6635 u104 104),Z2149,Z2149⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7339 u110 110),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z372,(R (R Z4867 u36 36) u100 100),Z372,Z372⟩,⟨(R Z1287 u81 81),Z6118,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2344 u110 110),(R Z6789 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3229 u110 110),(R Z7511 u88 88),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5258 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6268 u104 104),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2573 113),Z7112,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3418,Z7652,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5541 u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1923 u97 97),Z6472,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u63 Z2826 63),(R Z7229 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3647,Z7774,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,Z4751,Z141,Z141⟩,⟨(R u22 Z1091 22),Z5831,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2178,(R Z6675 u110 110),Z2178,Z2178⟩,⟨(R u60 Z3091 60),(R Z7400 u88 88),(R u60 Z3091 60),(R u60 Z3091 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5092 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z6160,Z1394,Z1394⟩,⟨(R Z2373 u38 38),Z6826,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3254 127),(R (R Z7527 u88 88) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z697 u6 6),Z5307,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1627,Z6331,Z1627,Z1627⟩,⟨(R u113 Z2634 113),(R Z7153 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,(R Z7670 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z948,(R (R Z5571 u26 26) u90 90),Z948,Z948⟩,⟨Z2022,Z6525,Z2022,Z2022⟩,⟨Z2866,(R Z7245 u82 82),Z2866,Z2866⟩,⟨Z3701,(R Z7826 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4780,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1177 u88 88),Z5943,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2229,(R Z6700 u110 110),Z2229,Z2229⟩,⟨(R u127 Z3152 127),Z7436,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5144,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1447,(R Z6192 u82 82),Z1447,Z1447⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z7039 u82 82) u88 88),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u63 (R u60 Z3271 60) 63),(R (R Z7546 u88 88) u104 104),(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩,⟨⟨(R u15 Z735 15),Z5447,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6363 u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u49 Z2701 49),(R (R Z7184 u82 82) u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3545,Z7692,Z3545,Z3545⟩⟩,⟨⟨Z975,(R (R Z5664 u36 36) u100 100),Z975,Z975⟩,⟨Z2084,Z6560,Z2084,Z2084⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7274 u82 82) u104 104) u110 110),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,(R (R Z5710 u36 36) u100 100),Z980,Z980⟩,⟨(R Z2108 u33 33),Z6568,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u49 Z2917 49),(R (R Z7279 u82 82) u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4803 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1185 22),Z5970,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2241,Z6710,Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z7442,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5153 u36 36) u100 100),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1471,(R Z6200 u82 82),Z1471,Z1471⟩,⟨(R u49 Z2511 49),(R Z7045 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),(R (R Z7551 u88 88) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z743 79),Z5460,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z6375 u88 88) u104 104),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u49 Z2719 49),(R Z7191 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3560,(R Z7698 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5762 u36 36) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2138,Z6608,Z2138,Z2138⟩,⟨(R u113 Z2958 113),(R Z7309 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4849 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1257 u17 17) u26 26),Z6022,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6772 u104 104),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3210,(R Z7500 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u12 Z588 12),(R (R Z5224 u26 26) u90 90),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u22 Z1508 22),(R Z6231 u82 82),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2545 49),(R Z7087 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3353,Z7573,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5520 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,(R Z6434 u110 110),Z1871,Z1871⟩,⟨(R u102 Z2782 102),(R (R Z7207 u82 82) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3619,(R Z7728 u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5782 u36 36) u100 100),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2154,Z6656,Z2154,Z2154⟩,⟨(R u63 Z3037 63),(R Z7346 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u70 Z390 70),Z4891,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1366,Z6132,Z1366,Z1366⟩,⟨Z2352,(R Z6796 u88 88),Z2352,Z2352⟩,⟨(R u63 Z3237 63),(R Z7516 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5269 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,Z6291,Z1553,Z1553⟩,⟨(R u49 Z2597 49),Z7118,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,Z7658,Z3452,Z3452⟩⟩,⟨⟨Z917,(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),Z917,Z917⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6491,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u127 Z2841 127),(R (R Z7234 u82 82) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3665,(R Z7798 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4763,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 (R Z1102 u6 6) 22),Z5849,(R u22 (R Z1102 u6 6) 22),(R u22 (R Z1102 u6 6) 22)⟩,⟨Z2186,Z6683,Z2186,Z2186⟩,⟨(R u60 Z3097 60),(R Z7405 u88 88),(R u60 Z3097 60),(R u60 Z3097 60)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5104 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u12 Z1411 12),Z6168,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6854,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7534 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z709,(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),Z709,Z709⟩,⟨Z1644,Z6338,Z1644,Z1644⟩,⟨(R u60 Z2665 60),Z7162,(R u60 Z2665 60),(R u60 Z2665 60)⟩,⟨Z3503,Z7677,Z3503,Z3503⟩⟩,⟨⟨Z960,(R (R Z5581 u26 26) u90 90),Z960,Z960⟩,⟨Z2029,Z6536,Z2029,Z2029⟩,⟨Z2875,(R (R Z7253 u82 82) u110 110),Z2875,Z2875⟩,⟨Z3721,(R Z7833 u110 110),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3771,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z984,(R (R Z5714 u36 36) u100 100),Z984,Z984⟩,⟨Z2115,Z6579,Z2115,Z2115⟩,⟨(R u49 Z2927 49),(R Z7286 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u70 Z284 70),(R (R Z4814 u26 26) u90 90),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1192,Z5992,Z1192,Z1192⟩,⟨(R u12 Z2249 12),(R Z6749 u82 82),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3182,(R (R Z7470 u104 104) u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z550 79),Z5168,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1481,(R Z6210 u82 82),Z1481,Z1481⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z7049 u82 82) u110 110),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3300 127),(R Z7555 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5469 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z6386 u88 88) u110 110),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2733 113),(R (R Z7195 u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,Z7709,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3832,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1021 u88 88),(R (R Z5767 u36 36) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2142,(R Z6616 u110 110),Z2142,Z2142⟩,⟨(R u60 Z2977 60),(R (R Z7316 u88 88) u110 110),(R u60 Z2977 60),(R u60 Z2977 60)⟩⟩,⟨⟨(R u79 Z340 79),Z4856,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1274,(R Z6103 u82 82),Z1274,Z1274⟩,⟨Z2302,Z6777,Z2302,Z2302⟩,⟨Z3218,(R Z7504 u88 88),Z3218,Z3218⟩⟩,⟨⟨Z618,(R (R Z5229 u26 26) u90 90),Z618,Z618⟩,⟨(R u22 Z1515 22),Z6244,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2549 49),(R (R Z7091 u88 88) u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,Z7618,Z3393,Z3393⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5528 u26 26) u90 90),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6447,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u102 Z2793 102),(R (R (R Z7211 u82 82) u88 88) u110 110),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3635,(R Z7749 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1078 22),Z5818,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2165,Z6663,Z2165,Z2165⟩,⟨(R u127 Z3062 127),Z7351,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z5058,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,Z6148,Z1375,Z1375⟩,⟨Z2360,(R Z6800 u88 88),Z2360,Z2360⟩,⟨(R u63 Z3247 63),(R Z7520 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z671,(R (R Z5274 u36 36) u100 100),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6306,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z7131,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,Z7662,Z3463,Z3463⟩⟩,⟨⟨Z934,(R (R Z5561 u26 26) u90 90),Z934,Z934⟩,⟨Z1983,Z6497,Z1983,Z1983⟩,⟨(R u127 Z2850 127),(R Z7238 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3690,Z7817,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4770 u26 26) u90 90),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1153,Z5859,Z1153,Z1153⟩,⟨Z2191,(R Z6690 u110 110),Z2191,Z2191⟩,⟨(R u63 Z3127 63),(R Z7409 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z5110 u26 26) u90 90),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1425,(R (R Z6178 u82 82) u88 88),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6866 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7538 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5427 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1654 u88 88),Z6348,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2694 u100 100) u124 124),Z7172,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3527,Z7681,Z3527,Z3527⟩⟩,⟨⟨(R Z967 u81 81),(R (R Z5598 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2050,Z6548,Z2050,Z2050⟩,⟨Z2881,(R (R Z7261 u82 82) u110 110),Z2881,Z2881⟩,⟨Z3741,(R Z7839 u110 110),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,Z5728,Z988,Z988⟩,⟨Z2122,(R Z6588 u110 110),Z2122,Z2122⟩,⟨(R u113 Z2940 113),(R Z7292 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R (R Z4819 u26 26) u90 90),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨(R u22 Z1196 22),Z5998,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z6757 u82 82) u104 104),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3195,(R Z7489 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z557 79),Z5187,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,(R Z6215 u82 82),Z1494,Z1494⟩,⟨(R u113 Z2530 113),Z7056,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R Z7559 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z751 79),Z5490,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R Z6391 u88 88),Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R Z7199 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3595,(R (R Z7714 u104 104) u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3849,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u22 Z1026 22),(R (R Z5771 u36 36) u100 100),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2146,Z6623,Z2146,Z2146⟩,⟨(R Z3012 u124 124),Z7335,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4863 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6114 u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2339,Z6784,Z2339,Z2339⟩,⟨(R Z3226 u110 110),(R (R Z7508 u88 88) u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5234 u26 26) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1530,Z6256,Z1530,Z1530⟩,⟨(R u113 Z2569 113),Z7109,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,Z7641,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5537 u26 26) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1900 102),Z6460,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2814 63),(R Z7215 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3642,(R Z7759 u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1085 22),Z5827,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2172,Z6668,Z2172,Z2172⟩,⟨(R u60 Z3085 60),(R Z7393 u110 110),(R u60 Z3085 60),(R u60 Z3085 60)⟩⟩,⟨⟨(R u1 Z426 1),Z5070,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,(R Z6156 u110 110),Z1390,Z1390⟩,⟨(R Z2369 u38 38),(R Z6804 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3251 127),(R (R Z7524 u88 88) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z694,Z5289,Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6320,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),Z7140,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,(R Z7667 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z940 u17 17),(R (R Z5567 u26 26) u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2015,Z6514,Z2015,Z2015⟩,⟨Z2860,(R Z7242 u82 82),Z2860,Z2860⟩,⟨Z3696,(R (R Z7823 u104 104) u110 110),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4776,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1171,Z5915,Z1171,Z1171⟩,⟨Z2217,(R Z6696 u110 110),Z2217,Z2217⟩,⟨(R u63 Z3140 63),Z7432,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z492,(R (R Z5128 u36 36) u100 100),Z492,Z492⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z6186 u82 82),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2477,Z6881,Z2477,Z2477⟩,⟨(R u63 Z3268 63),(R Z7543 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5433 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,(R Z6355 u88 88),Z1712,Z1712⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z7177 u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3538,Z7687,Z3538,Z3538⟩⟩,⟨⟨Z972,(R (R Z5614 u36 36) u100 100),Z972,Z972⟩,⟨(R Z2054 u38 38),(R Z6555 u110 110),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2906 u104 104),(R Z7270 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3746,Z7846,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3811,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1004,Z5740,Z1004,Z1004⟩,⟨(R Z2134 u97 97),Z6599,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u113 Z2952 113),Z7299,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4827,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1207,(R Z6015 u110 110),Z1207,Z1207⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6762 u82 82),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3200,(R Z7496 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5212 u36 36) u100 100),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1499,(R Z6223 u82 82),Z1499,Z1499⟩,⟨Z2541,(R Z7083 u88 88),Z2541,Z2541⟩,⟨Z3327,(R (R Z7563 u88 88) u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5514 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6399 u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u22 Z2762 22),(R (R Z7203 u82 82) u88 88),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3615,Z7721,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1064,(R (R Z5776 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2150,(R Z6636 u104 104),Z2150,Z2150⟩,⟨(R (R Z3017 u90 90) u124 124),Z7340,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R Z374 u6 6),Z4880,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1341,Z6122,Z1341,Z1341⟩,⟨(R Z2345 u110 110),Z6791,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3232 63),(R Z7512 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),Z5260,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6272,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2575 113),Z7113,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,(R Z7653 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1956 102),Z6474,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2829,(R Z7230 u82 82),Z2829,Z2829⟩,⟨Z3649,Z7789,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4753,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u22 Z1094 22),Z5836,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2182,(R Z6676 u110 110),Z2182,Z2182⟩,⟨(R u60 Z3093 60),(R Z7401 u88 88),(R u60 Z3093 60),(R u60 Z3093 60)⟩⟩,⟨⟨(R u65 Z441 65),Z5095,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1400 12),Z6162,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2401,Z6829,Z2401,Z2401⟩,⟨(R u127 Z3255 127),(R Z7528 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u70 Z702 70),Z5311,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1628,Z6332,Z1628,Z1628⟩,⟨(R u113 Z2635 113),(R Z7156 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R Z7671 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z949,(R (R Z5572 u26 26) u90 90),Z949,Z949⟩,⟨(R Z2024 u104 104),Z6526,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2869,(R Z7246 u82 82),Z2869,Z2869⟩,⟨Z3703,(R (R Z7827 u104 104) u110 110),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4781,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1179 u88 88),Z5959,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2236,Z6703,Z2236,Z2236⟩,⟨(R u127 Z3153 127),(R Z7437 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5149 u36 36) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1452,(R Z6194 u82 82),Z1452,Z1452⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z7041 u82 82),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u63 Z3272 63),(R (R Z7547 u88 88) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5454 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6368 u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2706 49),(R Z7185 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3551,Z7694,Z3551,Z3551⟩⟩,⟨⟨Z976,(R (R Z5665 u36 36) u100 100),Z976,Z976⟩,⟨Z2095,Z6562,Z2095,Z2095⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7275 u82 82) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z981,(R (R Z5711 u36 36) u100 100),Z981,Z981⟩,⟨Z2110,Z6571,Z2110,Z2110⟩,⟨(R u49 Z2920 49),(R Z7282 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u70 Z275 70),Z4807,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u22 Z1186 22),(R Z5973 u88 88),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2242,Z6711,Z2242,Z2242⟩,⟨(R u127 Z3165 127),Z7459,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5154 u36 36) u100 100),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1478,(R Z6203 u82 82),Z1478,Z1478⟩,⟨(R u49 Z2514 49),(R (R Z7046 u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),(R Z7552 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z744 79),Z5461,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R (R Z6376 u88 88) u104 104),Z1765,Z1765⟩,⟨(R u113 Z2727 113),(R Z7192 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3561,(R Z7701 u110 110),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5763 u36 36) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2139,Z6611,Z2139,Z2139⟩,⟨Z2961,(R Z7311 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),Z4851,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6023,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2295,Z6774,Z2295,Z2295⟩,⟨Z3212,(R Z7501 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u12 Z589 12),(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u22 Z1509 22),(R Z6232 u82 82),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2546 49),(R (R Z7088 u88 88) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,Z7586,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5521 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1885,(R Z6436 u110 110),Z1885,Z1885⟩,⟨(R u102 Z2787 102),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3620,Z7730,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5783 u36 36) u100 100),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2155,(R Z6658 u110 110),Z2155,Z2155⟩,⟨(R u127 Z3056 127),Z7347,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4894,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1369,Z6136,Z1369,Z1369⟩,⟨Z2354,(R Z6797 u88 88),Z2354,Z2354⟩,⟨(R u63 Z3239 63),(R Z7517 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5271 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6292,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z7123,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,Z7659,Z3456,Z3456⟩⟩,⟨⟨Z922,(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),Z922,Z922⟩,⟨Z1977,Z6492,Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R Z7235 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3666,Z7806,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4764,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1129,Z5851,Z1129,Z1129⟩,⟨(R Z2187 u110 110),Z6684,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3124,(R Z7406 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1412 60),(R Z6172 u82 82),(R u60 Z1412 60),(R u60 Z1412 60)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6861,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7535 u88 88) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z5423 u26 26) u90 90),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1645,Z6339,Z1645,Z1645⟩,⟨(R Z2670 u36 36),Z7165,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3505,(R Z7678 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R Z964 u81 81),(R (R Z5583 u26 26) u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2038,Z6539,Z2038,Z2038⟩,⟨Z2876,(R Z7255 u82 82),Z2876,Z2876⟩,⟨Z3722,Z7835,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3773,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z985,(R (R Z5716 u36 36) u100 100),Z985,Z985⟩,⟨Z2116,Z6580,Z2116,Z2116⟩,⟨(R u49 Z2929 49),(R (R Z7288 u82 82) u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R (R Z4815 u26 26) u90 90),(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u22 Z1193 22),Z5994,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z6750 u82 82) u88 88),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3188,(R Z7472 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z551 79),Z5177,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1482,(R Z6211 u82 82),Z1482,Z1482⟩,⟨(R u113 Z2525 113),(R Z7051 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R Z7556 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5470 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z6387 u88 88) u110 110),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2738 113),(R Z7196 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,Z7710,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5768 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2143,Z6619,Z2143,Z2143⟩,⟨(R Z2990 u26 26),(R Z7317 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4860 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1277,(R Z6104 u82 82),Z1277,Z1277⟩,⟨Z2303,(R Z6779 u88 88),Z2303,Z2303⟩,⟨Z3221,(R (R Z7505 u88 88) u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5230 u26 26) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1516,Z6246,Z1516,Z1516⟩,⟨(R u49 Z2550 49),(R Z7092 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,Z7638,Z3394,Z3394⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5529 u26 26) u90 90),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6450,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u102 Z2796 102),(R (R Z7212 u82 82) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3637,Z7754,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1080 22),Z5822,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2166,Z6664,Z2166,Z2166⟩,⟨(R u127 Z3063 127),Z7368,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5059 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,Z6152,Z1376,Z1376⟩,⟨Z2361,(R Z6801 u88 88),Z2361,Z2361⟩,⟨(R u127 Z3248 127),(R Z7521 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z678,(R (R Z5276 u36 36) u100 100),Z678,Z678⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6308,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),Z7132,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,(R Z7663 u110 110),Z3464,Z3464⟩⟩,⟨⟨Z935,(R (R Z5562 u26 26) u90 90),Z935,Z935⟩,⟨Z1984,Z6500,Z1984,Z1984⟩,⟨(R u127 Z2852 127),(R Z7239 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3691,(R Z7818 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4772,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1155,Z5863,Z1155,Z1155⟩,⟨Z2203,(R Z6691 u110 110),Z2203,Z2203⟩,⟨(R u63 Z3128 63),(R Z7410 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z5111 u26 26) u90 90),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z6179 u82 82) u88 88),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2454,(R Z6867 u104 104),Z2454,Z2454⟩,⟨Z3264,(R (R Z7539 u88 88) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5428 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1655,(R Z6350 u88 88),Z1655,Z1655⟩,⟨(R Z2695 u124 124),(R Z7173 u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3530,(R Z7683 u110 110),Z3530,Z3530⟩⟩,⟨⟨(R Z969 u81 81),Z5600,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6551,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2883,(R Z7263 u82 82),Z2883,Z2883⟩,⟨Z3742,Z7842,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z5729,Z989,Z989⟩,⟨(R Z2130 u97 97),Z6592,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2943 113),(R Z7293 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,(R (R Z4821 u26 26) u90 90),Z300,Z300⟩,⟨(R u22 Z1197 22),Z5999,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6759 u82 82),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3196,(R Z7490 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u12 Z567 12),Z5189,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1495,(R Z6216 u82 82),Z1495,Z1495⟩,⟨(R u113 Z2531 113),Z7077,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R Z7560 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z752 79),Z5496,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,(R Z6394 u88 88),Z1809,Z1809⟩,⟨(R u113 Z2745 113),(R Z7200 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3596,(R Z7715 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1031 22),(R (R Z5773 u36 36) u100 100),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2147,Z6627,Z2147,Z2147⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7336 u104 104),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z349,(R (R Z4864 u36 36) u100 100),Z349,Z349⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6115 u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2342 u110 110),Z6785,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3227 u110 110),(R Z7509 u88 88),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5237 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1536,Z6260,Z1536,Z1536⟩,⟨(R u113 Z2570 113),Z7110,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3412,Z7642,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5538 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1906 102),Z6461,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2815 63),(R Z7227 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3644,Z7762,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1087 22),Z5828,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2176,Z6670,Z2176,Z2176⟩,⟨(R u60 Z3086 60),Z7395,(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩,⟨⟨(R u65 Z434 65),Z5072,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z6158,Z1392,Z1392⟩,⟨(R Z2370 u38 38),(R Z6805 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3252 127),(R Z7525 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z695 u6 6),Z5295,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1606,Z6328,Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z7143,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,(R Z7668 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z941 u17 17),(R (R Z5568 u26 26) u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2016,(R Z6518 u110 110),Z2016,Z2016⟩,⟨Z2862,(R Z7243 u82 82),Z2862,Z2862⟩,⟨Z3697,(R Z7824 u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4777,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1174,Z5918,Z1174,Z1174⟩,⟨Z2223,(R Z6698 u110 110),Z2223,Z2223⟩,⟨Z3149,Z7434,Z3149,Z3149⟩⟩,⟨⟨Z503,(R (R Z5138 u36 36) u100 100),Z503,Z503⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z6188 u82 82),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2478,(R Z7037 u82 82),Z2478,Z2478⟩,⟨(R u63 (R u60 Z3269 60) 63),(R Z7544 u88 88),(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩,⟨⟨(R u15 Z732 15),Z5436,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z6358 u88 88),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z7181 u82 82) u104 104),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3542,Z7688,Z3542,Z3542⟩⟩,⟨⟨Z973,(R (R Z5653 u36 36) u100 100),Z973,Z973⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6556 u110 110),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2907 u88 88),(R Z7271 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3756,Z7848,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨Z1005,Z5747,Z1005,Z1005⟩,⟨(R Z2135 u97 97),Z6600,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2953 113),(R Z7300 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4828 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1235,(R Z6016 u110 110),Z1235,Z1235⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6765 u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3201,(R (R Z7497 u88 88) u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u12 Z580 12),Z5214,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1500,(R Z6224 u82 82),Z1500,Z1500⟩,⟨(R u49 Z2542 49),(R Z7084 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R Z7564 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5516 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6410,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u22 Z2768 22),(R (R Z7204 u82 82) u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3616,Z7724,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1069,(R (R Z5778 u36 36) u100 100),Z1069,Z1069⟩,⟨Z2151,(R (R Z6640 u104 104) u110 110),Z2151,Z2151⟩,⟨Z3018,Z7341,Z3018,Z3018⟩⟩,⟨⟨(R Z377 u6 6),Z4884,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1343,Z6126,Z1343,Z1343⟩,⟨Z2347,(R Z6793 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3233 63),(R Z7513 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z648 79),Z5261,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1550 u86 86),Z6276,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2594,(R Z7114 u110 110),Z2594,Z2594⟩,⟨Z3432,Z7654,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6476,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u127 Z2834 127),(R (R Z7231 u82 82) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3651,Z7790,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4754 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u22 (R Z1097 u6 6) 22),Z5843,(R u22 (R Z1097 u6 6) 22),(R u22 (R Z1097 u6 6) 22)⟩,⟨(R Z2183 u110 110),Z6679,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u60 Z3094 60),(R Z7402 u88 88),(R u60 Z3094 60),(R u60 Z3094 60)⟩⟩,⟨⟨(R u65 Z446 65),Z5099,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1401 60),Z6164,(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6830,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7529 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z703,(R (R Z5418 u26 26) u90 90),Z703,Z703⟩,⟨Z1629,(R Z6334 u110 110),Z1629,Z1629⟩,⟨(R u113 Z2636 113),Z7158,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,(R Z7672 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z950,(R (R Z5577 u26 26) u90 90),Z950,Z950⟩,⟨(R Z2025 u104 104),Z6527,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2871,(R Z7247 u82 82),Z2871,Z2871⟩,⟨Z3704,(R (R Z7828 u104 104) u110 110),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4783,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1180 u88 88),(R Z5962 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2237,Z6704,Z2237,Z2237⟩,⟨(R u127 Z3154 127),Z7439,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5150 u36 36) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1465,(R Z6195 u82 82),Z1465,Z1465⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z7042 u82 82),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3273 63),(R (R (R Z7548 u88 88) u104 104) u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z739 15),Z5457,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6371 u88 88),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u49 Z2707 49),(R Z7186 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,Z7695,Z3553,Z3553⟩⟩,⟨⟨Z977,(R (R Z5668 u36 36) u100 100),Z977,Z977⟩,⟨(R Z2104 u33 33),Z6563,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7276 u82 82) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z982,(R (R Z5712 u36 36) u100 100),Z982,Z982⟩,⟨Z2112,Z6572,Z2112,Z2112⟩,⟨(R u49 Z2921 49),(R Z7284 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z4810,(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1190,(R Z5974 u88 88),Z1190,Z1190⟩,⟨(R u60 Z2245 60),(R Z6734 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u127 Z3166 127),Z7466,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5156 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1479,(R Z6204 u82 82),Z1479,Z1479⟩,⟨(R u49 Z2515 49),(R Z7047 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3298 127),(R (R Z7553 u88 88) u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5465 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1782,(R Z6381 u88 88),Z1782,Z1782⟩,⟨(R u113 Z2731 113),(R Z7193 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3572,Z7702,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5764 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2140,Z6612,Z2140,Z2140⟩,⟨Z2965,(R (R Z7313 u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),Z4853,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6027,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2300,(R Z6775 u110 110),Z2300,Z2300⟩,⟨Z3214,(R Z7502 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u12 Z590 12),(R (R Z5227 u26 26) u90 90),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1510,Z6236,Z1510,Z1510⟩,⟨(R u49 Z2547 49),(R Z7089 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,Z7591,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6440,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2790,(R (R Z7209 u82 82) u88 88),Z2790,Z2790⟩,⟨Z3632,Z7731,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1075 u81 81),(R (R Z5785 u36 36) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2156,(R Z6659 u110 110),Z2156,Z2156⟩,⟨(R u127 Z3057 127),(R Z7349 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,Z4897,Z406,Z406⟩,⟨Z1370,(R Z6144 u104 104),Z1370,Z1370⟩,⟨Z2355,(R Z6798 u88 88),Z2355,Z2355⟩,⟨(R u63 Z3242 63),(R (R Z7518 u88 88) u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5272 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6294 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2606 49),Z7126,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3458,(R Z7660 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z925,(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),Z925,Z925⟩,⟨Z1978,Z6494,Z1978,Z1978⟩,⟨(R u127 Z2847 127),(R Z7236 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3684,Z7810,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4767,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1130,Z5853,Z1130,Z1130⟩,⟨(R Z2188 u110 110),Z6687,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u63 Z3125 63),(R (R Z7407 u88 88) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z455,(R (R Z5107 u26 26) u90 90),Z455,Z455⟩,⟨(R u60 (R u12 Z1413 12) 60),(R Z6174 u82 82),(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6864 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7536 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z5424 u26 26) u90 90),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1648,Z6340,Z1648,Z1648⟩,⟨Z2680,Z7166,Z2680,Z2680⟩,⟨Z3506,Z7679,Z3506,Z3506⟩⟩,⟨⟨(R Z965 u81 81),(R (R Z5585 u26 26) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2039,(R Z6544 u104 104),Z2039,Z2039⟩,⟨Z2878,(R (R Z7258 u82 82) u104 104),Z2878,Z2878⟩,⟨Z3724,Z7836,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,Z5726,Z986,Z986⟩,⟨Z2119,Z6584,Z2119,Z2119⟩,⟨(R u49 Z2930 49),(R (R Z7289 u82 82) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100),(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u22 Z1194 22),Z5995,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u60 Z2254 60),(R Z6752 u82 82),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3191,Z7481,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z555 79),Z5183,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,(R Z6212 u82 82),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R Z7052 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R (R Z7557 u88 88) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5472 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z6388 u88 88) u110 110),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2739 113),(R Z7197 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,(R Z7712 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5769 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2144,Z6620,Z2144,Z2144⟩,⟨Z2997,(R Z7318 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4861 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1280,Z6108,Z1280,Z1280⟩,⟨Z2304,Z6782,Z2304,Z2304⟩,⟨(R Z3224 u110 110),(R Z7506 u88 88),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5231 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1520 22),Z6248,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2551 49),(R Z7093 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R Z7639 u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1897 u33 33),Z6454,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2801 u86 86),(R (R Z7213 u82 82) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3639,(R Z7755 u110 110),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1081 22),Z5823,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2170,Z6666,Z2170,Z2170⟩,⟨(R u60 Z3073 60),Z7375,(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨(R u1 Z423 1),Z5062,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1382,(R Z6154 u110 110),Z1382,Z1382⟩,⟨Z2364,(R (R Z6802 u88 88) u110 110),Z2364,Z2364⟩,⟨(R u127 Z3249 127),(R Z7522 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,Z5285,Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6310,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),(R Z7133 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,Z7665,Z3465,Z3465⟩⟩,⟨⟨(R Z938 u17 17),(R (R Z5563 u26 26) u90 90),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2001,Z6504,Z2001,Z2001⟩,⟨Z2855,(R Z7240 u82 82),Z2855,Z2855⟩,⟨Z3692,(R (R Z7819 u104 104) u110 110),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z194,Z4773,Z194,Z194⟩,⟨Z1167,Z5865,Z1167,Z1167⟩,⟨Z2212,(R Z6692 u110 110),Z2212,Z2212⟩,⟨(R u63 Z3137 63),Z7423,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5112 u26 26) u90 90),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z6180 u82 82) u88 88),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2465,Z6875,Z2465,Z2465⟩,⟨(R u63 (R u60 Z3265 60) 63),(R Z7541 u88 88),(R u63 (R u60 Z3265 60) 63),(R u63 (R u60 Z3265 60) 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5430 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1656 u88 88),(R Z6353 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2696 u100 100),(R (R Z7174 u82 82) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3531,(R Z7684 u110 110),Z3531,Z3531⟩⟩,⟨⟨Z970,(R (R Z5609 u36 36) u100 100),Z970,Z970⟩,⟨(R (R Z2052 u36 36) u38 38),Z6552,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2886,(R Z7264 u82 82),Z2886,Z2886⟩,⟨Z3743,(R Z7844 u110 110),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,Z5734,Z990,Z990⟩,⟨(R Z2131 u97 97),Z6595,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u113 Z2946 113),Z7296,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4822 u26 26) u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u22 Z1198 22),(R Z6002 u104 104),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2269,(R (R Z6760 u82 82) u110 110),Z2269,Z2269⟩,⟨Z3197,(R Z7491 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u12 Z576 12),(R (R Z5208 u26 26) u90 90),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1496,(R (R Z6219 u82 82) u110 110),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z7080,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R (R Z7561 u88 88) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5510 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1810,(R Z6395 u88 88),Z1810,Z1810⟩,⟨Z2750,(R Z7201 u82 82),Z2750,Z2750⟩,⟨Z3613,(R Z7716 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R u22 Z1032 22),(R (R Z5774 u36 36) u100 100),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2148,(R Z6632 u104 104),Z2148,Z2148⟩,⟨(R (R Z3014 u90 90) u124 124),Z7338,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z353,(R (R Z4865 u36 36) u100 100),Z353,Z353⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6116 u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2343 u110 110),(R Z6786 u104 104),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3228 u110 110),(R Z7510 u88 88),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5248 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1542,Z6264,Z1542,Z1542⟩,⟨(R u113 Z2572 113),(R Z7111 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3417,Z7647,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5539 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1911,(R Z6468 u104 104),Z1911,Z1911⟩,⟨(R u63 Z2820 63),(R Z7228 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3645,(R Z7765 u110 110),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨(R u22 Z1089 22),Z5829,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2177,Z6671,Z2177,Z2177⟩,⟨(R u60 Z3087 60),(R Z7399 u88 88),(R u60 Z3087 60),(R u60 Z3087 60)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5088 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z6159,Z1393,Z1393⟩,⟨(R Z2372 u38 38),Z6824,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3253 127),(R Z7526 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z696 u6 6),Z5304,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1617,Z6330,Z1617,Z1617⟩,⟨(R u113 Z2633 113),Z7150,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R (R Z7669 u104 104) u110 110),Z3491,Z3491⟩⟩,⟨⟨(R Z943 u17 17),(R (R Z5569 u26 26) u90 90),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2019,(R Z6520 u110 110),Z2019,Z2019⟩,⟨Z2865,(R (R Z7244 u82 82) u110 110),Z2865,Z2865⟩,⟨Z3699,(R Z7825 u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4779,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1176 u88 88),Z5942,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2224,(R Z6699 u110 110),Z2224,Z2224⟩,⟨(R u127 Z3151 127),Z7435,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5141,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z6190 u82 82),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2479,(R Z7038 u82 82),Z2479,Z2479⟩,⟨(R u63 (R u60 Z3270 60) 63),(R Z7545 u88 88),(R u63 (R u60 Z3270 60) 63),(R u63 (R u60 Z3270 60) 63)⟩⟩,⟨⟨(R u15 Z734 15),Z5443,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6362 u88 88),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨Z2700,(R Z7183 u82 82),Z2700,Z2700⟩,⟨Z3543,(R Z7690 u104 104),Z3543,Z3543⟩⟩,⟨⟨Z974,Z5662,Z974,Z974⟩,⟨Z2083,Z6559,Z2083,Z2083⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7273 u82 82) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3758,(R Z7851 u110 110),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,Z5751,Z1006,Z1006⟩,⟨Z2136,(R Z6604 u104 104),Z2136,Z2136⟩,⟨(R u113 Z2955 113),Z7305,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4835,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1248,Z6019,Z1248,Z1248⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6767,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3203,(R Z7498 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u12 Z581 12),Z5219,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u22 Z1502 22),(R Z6226 u82 82),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2543 49),(R Z7085 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R Z7565 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z758,(R (R Z5517 u26 26) u90 90),Z758,Z758⟩,⟨(R (R Z1815 u97 97) u100 100),Z6416,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2774 u38 38),(R (R Z7205 u82 82) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3617,Z7725,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5779 u36 36) u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2152,(R Z6644 u104 104),Z2152,Z2152⟩,⟨(R u63 (R u60 Z3024 60) 63),Z7343,(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨Z378,Z4885,Z378,Z378⟩,⟨Z1356,Z6130,Z1356,Z1356⟩,⟨Z2349,(R Z6794 u88 88),Z2349,Z2349⟩,⟨(R u63 Z3234 63),(R Z7514 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),Z5265,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6280 u110 110),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2595 49),Z7116,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3434,Z7655,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 (R u70 Z1960 70) 102),(R Z6478 u110 110),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u127 Z2837 127),(R Z7232 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3661,(R Z7792 u110 110),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4758 u36 36) u100 100),Z173,Z173⟩,⟨(R u22 (R Z1100 u6 6) 22),Z5844,(R u22 (R Z1100 u6 6) 22),(R u22 (R Z1100 u6 6) 22)⟩,⟨(R Z2184 u110 110),Z6680,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u60 Z3095 60),(R Z7403 u88 88),(R u60 Z3095 60),(R u60 Z3095 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5102 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1402 12),Z6166,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6836,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7530 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z5419 u26 26) u90 90),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1630,(R Z6335 u110 110),Z1630,Z1630⟩,⟨Z2645,(R Z7159 u110 110),Z2645,Z2645⟩,⟨Z3498,Z7673,Z3498,Z3498⟩⟩,⟨⟨Z951,(R (R Z5578 u26 26) u90 90),Z951,Z951⟩,⟨(R Z2027 u104 104),Z6532,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2872,(R (R Z7250 u82 82) u104 104),Z2872,Z2872⟩,⟨Z3716,(R (R Z7829 u104 104) u110 110),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4799 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1183 22),(R Z5963 u82 82),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2238,Z6707,Z2238,Z2238⟩,⟨(R u127 Z3162 127),(R Z7440 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5151 u36 36) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1468,(R Z6196 u82 82),Z1468,Z1468⟩,⟨(R Z2505 u104 104),(R Z7043 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3274 63),(R (R Z7549 u88 88) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z741 15),Z5458,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1755 102),(R Z6372 u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2717 49),(R (R Z7188 u82 82) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3555,Z7696,Z3555,Z3555⟩⟩,⟨⟨Z978,(R (R Z5671 u36 36) u100 100),Z978,Z978⟩,⟨(R Z2105 u33 33),Z6566,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2912,(R (R Z7277 u82 82) u104 104),Z2912,Z2912⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32647 ok32647)
